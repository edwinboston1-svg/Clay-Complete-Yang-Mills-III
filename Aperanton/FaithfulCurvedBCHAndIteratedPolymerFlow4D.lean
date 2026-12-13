/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.CutSlabHeatBathCrossover4D
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Faithful Curved BCH, Multiplicative Saddle Completion, and Iterated Polymer Flow (`FCBM1`–`FCBM4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 36
(staked at `cc552368d7` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`FCBM1` (`faithfulOnto`, `faithfulHomeomorph`, `faithfulMatrixPlaq`,
   `faithfulRange_haar_and_swapDefect_eq`,
   `not_injective_subspaceIrred_of_central_kleinFour`):**
   Imports `faithfulRange`, `isClosed_faithfulRange`, and
   `faithfulGaugeCarrier_lieAlg_eq_lieTangent`
   from `Aperanton.QuotientCoverAndUVEquiv4D` (zero duplicate definitions), constructs
   `faithfulOnto F : G →* faithfulRange F` and `faithfulHomeomorph F : G ≃ₜ faithfulRange F`, and
   transfers `probHaar`, `linkHaar4D`, `SimplyConnectedSpace`, `swapDefect4D`, `stapledLinkKer`,
   and triviality of continuous `Circle` homomorphisms to `faithfulRange F`. Pairs this with
   Schur's lemma over `ℂ` proving that no complex-irreducible `CompactNonAbelianGaugeCarrier` on a
   group with distinct non-trivial central involutions `z₁, z₂ ∈ Z(G)` (`Spin(4k)`) is injective.
2. **`FCBM2` (`expElemFaithful`, `expLinkFaithful`, `faithfulPlaq_bch_curv_bound`,
   `faithful_stapledLinkKer_bch_quadratic_wire_weld`,
   `faithful_peierls_deficit_floor_outside_expBall`):**
   Transfers quantitative `O(|a|^5)` non-abelian plaquette BCH, `192`-path dispersion-cancelling
   `O(|a| M₀^3)` `stapledLinkKer` wire log-ratio bounds, and global exterior `expBall` Peierls
   action floors to arbitrary `F : FaithfulGaugeCarrier G d` without `IsSubspaceIrreducible`.
3. **`FCBM3` (`lieSchurSaddle`, `matrixQuadForm`,
   `lieSchurSaddle_frobNorm_and_square_completion`,
   `multiplicative_saddle_action_cubic_sandwich`):**
   Defines basis-freely on `F.lieAlg` the matrix Schur saddle `lieSchurSaddle F Nc a B`
   (`frobNorm ≤ sharpSchurSaddleSupConst a * r_c`, zero dimension factor `d` or `dim G`), proves
   exact square completion into `matrixQuadForm (nonTreeHessMat Nc a) φ +
   matrixQuadForm (schurCoarseMat Nc a) B`, and proves the multiplicative non-tree fluctuation
   `U_e = exp(X_sad,e) * exp(Y_e)` curved action sandwich up to
   `(15360 + 120000 * a) * |Site4D Nc| * M_tot ^ 3` (`M_tot ≤ 1 / 80`).
4. **`FCBM4` (`dyadicTorusSeq`, `iterated_reblock_banach_le_two_sup`,
   `faithful_multiscale_polymer_and_l1_flow_bound`):**
   Proves `m`-step downward Banach contraction `≤ 2 * δ_max` at `sharpReblockPatchRadius = 417`
   and `m`-uniform geometric `linkHaar4D` `L¹` remainder accumulation along `dyadicTorusSeq N₀`.

## Attribution & Candor (`W = 0` on classical tools)

Schur's lemma, Baker–Campbell–Hausdorff expansions, Gaussian Schur complements, and Bałaban
multiscale Banach contraction are classical (`W = 0`).

## What this file does not prove

* `FCBM3` proves the pointwise curved action sandwich on the small-field domain `M_tot ≤ 1 / 80`;
  it does not evaluate the nonlinear cluster expansion of the `O(M_tot^3)` + Haar-Jacobian weight.
* `FCBM4` takes the per-step polymer residual ceiling `δ_max` and `linkHaar4D` `L¹` increment bound
  `C_lf * exp(-γ_lf * (s + β_floor))` as explicit hypotheses and proves no crossover Poincaré gap.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D

noncomputable section

/-! ## Section 1 (`FCBM1`): `G ≃ₜ* faithfulRange F` Transfer & Schur-Lemma `Spin(4k)` Foil -/

/-- Canonical surjective-onto-range group homomorphism `G →* faithfulRange F`. -/
def faithfulOnto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : G →* faithfulRange F :=
  (repToUnitaryHom F.rep).rangeRestrict

lemma continuous_faithfulOnto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous (faithfulOnto F) :=
  (continuous_repToUnitaryHom F.rep).subtype_mk _

lemma bijective_faithfulOnto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Function.Bijective (faithfulOnto F) :=
  ⟨fun _ _ h ↦ F.faithful
      (congrArg (fun u : faithfulRange F ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) h),
   (repToUnitaryHom F.rep).rangeRestrict_surjective⟩

/-- Topological homeomorphism `G ≃ₜ faithfulRange F` for any compact group `G` and
    `F : FaithfulGaugeCarrier G d`. -/
def faithfulHomeomorph {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : G ≃ₜ faithfulRange F := by
  let e : G ≃* faithfulRange F := MulEquiv.ofBijective (faithfulOnto F) (bijective_faithfulOnto F)
  have hcont : Continuous e := continuous_faithfulOnto F
  have hsymm_cont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : (e.symm : faithfulRange F → G) ⁻¹' C = e '' C := by
      ext u
      constructor
      · intro hu
        exact ⟨e.symm u, hu, e.apply_symm_apply u⟩
      · rintro ⟨g, hg, rfl⟩
        change e.symm (e g) ∈ C
        rw [MulEquiv.symm_apply_apply]
        exact hg
    rw [heq]
    exact (hC.isCompact.image hcont).isClosed
  exact
    { toEquiv := e.toEquiv
      continuous_toFun := hcont
      continuous_invFun := hsymm_cont }

/-- Concrete matrix trace-real plaquette character on `faithfulRange F ≤ U(d)`. -/
def faithfulMatrixPlaq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (u : faithfulRange F) : ℝ :=
  (Matrix.trace (u.1.1 : Matrix (Fin d) (Fin d) ℂ)).re

lemma faithfulMatrixPlaq_comp_onto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    faithfulMatrixPlaq F (faithfulOnto F g) = F.wilsonPlaq g := rfl

lemma continuous_faithfulMatrixPlaq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous (faithfulMatrixPlaq F) := by
  unfold faithfulMatrixPlaq
  have hmat : Continuous (fun u : faithfulRange F ↦ (u.1.1 : Matrix (Fin d) (Fin d) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have htr : Continuous (fun u : faithfulRange F ↦
      Matrix.trace (u.1.1 : Matrix (Fin d) (Fin d) ℂ)) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).comp ((continuous_apply i).comp hmat)
  exact Complex.continuous_re.comp htr

private lemma plaquetteHolonomy4D_faithfulOnto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (fun e ↦ faithfulOnto F (U e)) p =
      faithfulOnto F (plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  simp only [map_mul, map_inv]

private lemma condStepHol_faithfulOnto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepHol (faithfulOnto F ∘ U) y ν b = faithfulOnto F (condStepHol U y ν b) := by
  cases b <;> simp [condStepHol, Function.comp_apply]

private lemma stapledPathHolonomy_faithfulOnto {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → G)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (faithfulOnto F ∘ U) ℓ η σ =
      faithfulOnto F (stapledPathHolonomy U ℓ η σ) := by
  unfold stapledPathHolonomy fwdTransPath longTwoStep
  dsimp only [Function.comp_apply]
  simp only [condStepHol_faithfulOnto, map_mul, map_inv]

/-- **`FCBM1a` (`faithfulRange_haar_and_swapDefect_eq`):**
    Transfers `probHaar`, `linkHaar4D`, `SimplyConnectedSpace`, `swapDefect4D`, `stapledLinkKer`,
    and triviality of continuous `Circle` homomorphisms from `(G, F)` to `faithfulRange F`. -/
theorem faithfulRange_haar_and_swapDefect_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    Measure.map (faithfulOnto F) (probHaar G) = probHaar (faithfulRange F) ∧
    (∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Measure.map (fun (U : Link4D N → G) (e : Link4D N) ↦ faithfulOnto F (U e))
        (linkHaar4D G N) = linkHaar4D (faithfulRange F) N) ∧
    (SimplyConnectedSpace G → SimplyConnectedSpace (faithfulRange F)) ∧
    (∀ (β : ℝ) (M : ℕ),
      swapDefect4D G F.wilsonPlaq β M =
        swapDefect4D (faithfulRange F) (faithfulMatrixPlaq F) β M) ∧
    (∀ {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G),
      stapledLinkKer G F.wilsonPlaq a U ℓ v =
        stapledLinkKer (faithfulRange F) (faithfulMatrixPlaq F) a
          (faithfulOnto F ∘ U) ℓ (faithfulOnto F v)) ∧
    (∀ (_L : IsCompactConnectedSimpleLieGroup G) (φ : faithfulRange F →* Circle),
      Continuous φ → ∀ u : faithfulRange F, φ u = 1) := by
  have hcont := continuous_faithfulOnto F
  have hbij := bijective_faithfulOnto F
  have hhaar : Measure.map (faithfulOnto F) (probHaar G) = probHaar (faithfulRange F) :=
    probHaar_map_of_continuous_surjective (faithfulOnto F) hcont hbij.2
  have hlink : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Measure.map (fun (U : Link4D N → G) (e : Link4D N) ↦ faithfulOnto F (U e))
        (linkHaar4D G N) = linkHaar4D (faithfulRange F) N := by
    intro N _
    unfold linkHaar4D
    have hmp : ∀ _e : Link4D N, MeasurePreserving (faithfulOnto F) (probHaar G)
        (probHaar (faithfulRange F)) :=
      fun _ ↦ ⟨hcont.measurable, hhaar⟩
    exact (MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
      (fun _ : Link4D N ↦ probHaar (faithfulRange F)) hmp).map_eq
  have hpart : ∀ (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      wilsonPartition4D G F.wilsonPlaq β N =
        wilsonPartition4D (faithfulRange F) (faithfulMatrixPlaq F) β N := by
    intro β N _
    unfold wilsonPartition4D
    rw [← hlink N]
    have hm : Measurable (fun (U : Link4D N → G) (e : Link4D N) ↦ faithfulOnto F (U e)) :=
      (continuous_pi fun e ↦ hcont.comp (continuous_apply e)).measurable
    have hc : Continuous
        (wilsonBoltzmann4D (faithfulMatrixPlaq F) β : (Link4D N → faithfulRange F) → ℝ) :=
      continuous_wilsonBoltzmann4D (faithfulRange F) (continuous_faithfulMatrixPlaq F) β
    rw [MeasureTheory.integral_map hm.aemeasurable
      (by rw [hlink N]; exact hc.aestronglyMeasurable)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_faithfulOnto F U p, faithfulMatrixPlaq_comp_onto]
  refine ⟨hhaar, hlink, ?_, ?_, ?_, ?_⟩
  · intro hsc
    let _ : SimplyConnectedSpace G := hsc
    exact (faithfulHomeomorph F).symm.toHomotopyEquiv.simplyConnectedSpace
  · intro β M
    unfold swapDefect4D
    split_ifs with hM
    · have : NeZero M := ⟨hM.ne'⟩
      rw [hpart (max β 0) (boxHalf4D M), hpart (max β 0) (boxFull4D M)]
    · rfl
  · intro Nf Nc a U ℓ v
    have hact : ∀ w : G,
        stapledLinkAct (faithfulMatrixPlaq F) a (faithfulOnto F ∘ U) ℓ (faithfulOnto F w) =
          stapledLinkAct F.wilsonPlaq a U ℓ w := by
      intro w
      rw [stapledLinkAct_def, stapledLinkAct_def]
      congr 1
      refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_faithfulOnto, ← map_inv, ← map_mul, faithfulMatrixPlaq_comp_onto]
    have hnorm : stapledLinkNorm G F.wilsonPlaq a U ℓ =
        stapledLinkNorm (faithfulRange F) (faithfulMatrixPlaq F) a (faithfulOnto F ∘ U) ℓ := by
      unfold stapledLinkNorm
      rw [← hhaar]
      have hc_int : Continuous (fun u : faithfulRange F ↦
          Real.exp (stapledLinkAct (faithfulMatrixPlaq F) a (faithfulOnto F ∘ U) ℓ u)) := by
        have h1 : Continuous (fun u : faithfulRange F ↦
            (a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              faithfulMatrixPlaq F
                ((stapledPathHolonomy (faithfulOnto F ∘ U) ℓ η σ)⁻¹ * u)) :=
          continuous_const.mul (continuous_finsetSum _ fun η _ ↦
            continuous_finsetSum _ fun σ _ ↦
              (continuous_faithfulMatrixPlaq F).comp (continuous_const.mul continuous_id))
        have heq : (fun u : faithfulRange F ↦
            Real.exp (stapledLinkAct (faithfulMatrixPlaq F) a (faithfulOnto F ∘ U) ℓ u)) =
            fun u ↦ Real.exp ((a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2,
              ∑ σ : Equiv.Perm (Fin 4),
                faithfulMatrixPlaq F
                  ((stapledPathHolonomy (faithfulOnto F ∘ U) ℓ η σ)⁻¹ * u)) := by
          funext u; rw [stapledLinkAct_def]
        rw [heq]
        exact Real.continuous_exp.comp h1
      rw [MeasureTheory.integral_map hcont.measurable.aemeasurable
        (by rw [hhaar]; exact hc_int.aestronglyMeasurable)]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [hact w])
    unfold stapledLinkKer
    rw [hnorm, hact v]
  · intro L φ hφ u
    obtain ⟨g, rfl⟩ := hbij.2 u
    have hcomp := (simpleLie_continuous_circleHom_eq_one L (φ.comp (faithfulOnto F))
      (hφ.comp hcont)).2
    exact DFunLike.congr_fun hcomp g

/-- **`FCBM1b` (`not_injective_subspaceIrred_of_central_kleinFour`):**
    Schur's lemma foil explaining `Spin(4k)`: for any group `G` and `C :
    CompactNonAbelianGaugeCarrier G d` (`IsSubspaceIrreducible C.rep`), if `G` contains two
    distinct non-identity central involutions `z₁, z₂ ∈ Subgroup.center G` (`z₁^2 = 1 = z₂^2`),
    then `¬ Function.Injective C.rep.ρ`. -/
theorem not_injective_subspaceIrred_of_central_kleinFour
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {z₁ z₂ : G} (hz₁_cent : z₁ ∈ Subgroup.center G) (hz₂_cent : z₂ ∈ Subgroup.center G)
    (hz₁_sq : z₁ ^ 2 = 1) (hz₂_sq : z₂ ^ 2 = 1)
    (hz₁_ne : z₁ ≠ 1) (hz₂_ne : z₂ ≠ 1) (h12_ne : z₁ ≠ z₂) :
    ¬ Function.Injective C.rep.ρ := by
  have hscalar : ∀ {z : G}, z ∈ Subgroup.center G → z ^ 2 = 1 →
      C.rep.ρ z = 1 ∨ C.rep.ρ z = -1 := by
    intro z hz hsq
    let M : Matrix (Fin d) (Fin d) ℂ := C.rep.ρ z
    have hMM : M * M = 1 := by
      change C.rep.ρ z * C.rep.ρ z = 1
      rw [← C.rep.ρ_mul, ← sq, hsq, C.rep.ρ_one]
    let Wplus : Submodule ℂ (Fin d → ℂ) :=
      { carrier := { v : Fin d → ℂ | M *ᵥ v = v }
        add_mem' := fun {u v} hu hv ↦ by
          change M *ᵥ (u + v) = u + v
          rw [Matrix.mulVec_add, hu, hv]
        zero_mem' := Matrix.mulVec_zero M
        smul_mem' := fun c {v} hv ↦ by
          change M *ᵥ (c • v) = c • v
          rw [Matrix.mulVec_smul, hv] }
    have hinv : ∀ (g : G) (v : Fin d → ℂ), v ∈ Wplus → C.rep.ρ g *ᵥ v ∈ Wplus := by
      intro g v hv
      have hcomm : M * C.rep.ρ g = C.rep.ρ g * M := by
        change C.rep.ρ z * C.rep.ρ g = C.rep.ρ g * C.rep.ρ z
        rw [← C.rep.ρ_mul, ← C.rep.ρ_mul, Subgroup.mem_center_iff.mp hz g]
      change M *ᵥ (C.rep.ρ g *ᵥ v) = C.rep.ρ g *ᵥ v
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv]
    have hcol : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d),
        (A *ᵥ Pi.single j (1 : ℂ)) i = A i j := fun A i j ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rcases C.subspace_irred.2 Wplus hinv with hbot | htop
    · right
      have hall : ∀ v : Fin d → ℂ, M *ᵥ v = -v := by
        intro v
        have hmem : M *ᵥ v + v ∈ Wplus := by
          change M *ᵥ (M *ᵥ v + v) = M *ᵥ v + v
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, add_comm]
        rw [hbot, Submodule.mem_bot] at hmem
        exact eq_neg_of_add_eq_zero_left hmem
      ext i j
      have hj := congrFun (hall (Pi.single j 1)) i
      have hone := hcol (1 : Matrix (Fin d) (Fin d) ℂ) i j
      rw [Matrix.one_mulVec] at hone
      change M i j = -(1 : Matrix (Fin d) (Fin d) ℂ) i j
      rw [hcol M i j, Pi.neg_apply, hone] at hj
      exact hj
    · left
      ext i j
      have hmem : (Pi.single j 1 : Fin d → ℂ) ∈ Wplus := by rw [htop]; trivial
      have hj : (M *ᵥ Pi.single j 1) i = (Pi.single j 1 : Fin d → ℂ) i := congrFun hmem i
      have hone := hcol (1 : Matrix (Fin d) (Fin d) ℂ) i j
      rw [Matrix.one_mulVec] at hone
      rw [hcol M i j, hone] at hj
      exact hj
  intro hinj
  have h1_not_one : C.rep.ρ z₁ ≠ 1 := fun h ↦ hz₁_ne (hinj (h.trans C.rep.ρ_one.symm))
  have h2_not_one : C.rep.ρ z₂ ≠ 1 := fun h ↦ hz₂_ne (hinj (h.trans C.rep.ρ_one.symm))
  have hm1 : C.rep.ρ z₁ = -1 := (hscalar hz₁_cent hz₁_sq).resolve_left h1_not_one
  have hm2 : C.rep.ρ z₂ = -1 := (hscalar hz₂_cent hz₂_sq).resolve_left h2_not_one
  exact h12_ne (hinj (hm1.trans hm2.symm))

/-! ## Section 2 (`FCBM2`): `FaithfulGaugeCarrier` Plaquette BCH, Wire Weld, & Peierls Floor -/

/-- Unique element `g : G` satisfying `F.rep.ρ g = NormedSpace.exp X` for `X ∈ F.lieAlg`. -/
def expElemFaithful {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (X : Matrix (Fin d) (Fin d) ℂ) (hX : X ∈ F.lieAlg) : G :=
  (faithfulHomeomorph F).symm ⟨expUnitary X (F.hLie_skew X hX), by
    have ht : X ∈ lieTangent (faithfulRange F) (isClosed_faithfulRange F) := by
      rwa [← faithfulGaugeCarrier_lieAlg_eq_lieTangent F]
    exact lieTangent_exp_one_mem ht⟩

@[simp]
lemma rep_expElemFaithful {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (X : Matrix (Fin d) (Fin d) ℂ) (hX : X ∈ F.lieAlg) :
    F.rep.ρ (expElemFaithful F X hX) = NormedSpace.exp X := by
  unfold expElemFaithful
  have h := (faithfulHomeomorph F).apply_symm_apply ⟨expUnitary X (F.hLie_skew X hX), by
    have ht : X ∈ lieTangent (faithfulRange F) (isClosed_faithfulRange F) := by
      rwa [← faithfulGaugeCarrier_lieAlg_eq_lieTangent F]
    exact lieTangent_exp_one_mem ht⟩
  exact congrArg (fun u : faithfulRange F ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) h

/-- Lattice link configuration `e ↦ expElemFaithful F (a • X e)` directly in `G`. -/
def expLinkFaithful {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} (a : ℝ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, X e ∈ F.lieAlg) : Link4D N → G :=
  fun e ↦ expElemFaithful F (a • X e) (F.lieAlg.smul_mem a (hX e))

private lemma faithful_plaq_defect_eq_half_twoStep_diff_sq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G) (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pq)) =
      (1 / 2 : ℝ) *
        frobNorm
          ((F.rep.ρ (U (x, pq.1.1)) * F.rep.ρ (U (shiftSite4D x pq.1.1, pq.1.2))) -
            (F.rep.ρ (U (x, pq.1.2)) * F.rep.ρ (U (shiftSite4D x pq.1.2, pq.1.1)))) ^ 2 := by
  let u1 : Matrix.unitaryGroup (Fin d) ℂ := repToUnitaryHom F.rep (U (x, pq.1.1))
  let u2 : Matrix.unitaryGroup (Fin d) ℂ :=
    repToUnitaryHom F.rep (U (shiftSite4D x pq.1.1, pq.1.2))
  let u3 : Matrix.unitaryGroup (Fin d) ℂ :=
    repToUnitaryHom F.rep (U (shiftSite4D x pq.1.2, pq.1.1))
  let u4 : Matrix.unitaryGroup (Fin d) ℂ := repToUnitaryHom F.rep (U (x, pq.1.2))
  have hhol : repToUnitaryHom F.rep (plaquetteHolonomy4D U (x, pq)) =
      u1 * u2 * u3⁻¹ * u4⁻¹ := by
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv, u1, u2, u3, u4]
  have hud : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pq)) =
      unitaryDefect (u1 * u2 * u3⁻¹ * u4⁻¹) := by
    change (d : ℝ) - (Matrix.trace ((repToUnitaryHom F.rep
      (plaquetteHolonomy4D U (x, pq))).1)).re = _
    rw [hhol]
    rfl
  rw [hud, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
  have hunit := (frobNorm_unitary_mul_right
    (((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) - 1)
    (u4 * u3)).symm
  have hmul : (u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3) = u1 * u2 := by group
  have hval := congrArg (Subtype.val : Matrix.unitaryGroup (Fin d) ℂ →
    Matrix (Fin d) (Fin d) ℂ) hmul
  have hmat :
      ((((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) - 1) *
        ((u4 * u3 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) =
        u1.1 * u2.1 - u4.1 * u3.1 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    change ((u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3)).1 - (u4 * u3).1 = u1.1 * u2.1 - u4.1 * u3.1
    rw [hval]
    rfl
  rw [hunit, hmat]
  rfl

private lemma twoExpQuad_sub_eq_curv_fcbm {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν)) -
        twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ)) =
      a • latCurv4D a X x μ ν +
        (a ^ 2 / 2 : ℝ) •
          (linCurv4D X x μ ν *
            (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))) := by
  set A₁ := X (x, μ)
  set A₂ := X (shiftSite4D x μ, ν)
  set A₃ := X (shiftSite4D x ν, μ)
  set A₄ := X (x, ν)
  have hring :
      (A₁ ^ 2 + A₁ * A₂ + A₁ * A₂ + A₂ ^ 2) - (A₄ ^ 2 + A₄ * A₃ + A₄ * A₃ + A₃ ^ 2) =
        (lieBrack A₁ A₂ + lieBrack A₃ A₄ - lieBrack (A₁ + A₂) (A₃ + A₄)) +
          (A₁ + A₂ - A₃ - A₄) * (A₁ + A₂ + A₃ + A₄) := by
    unfold lieBrack
    noncomm_ring
  have h2A : ∀ P Q : Matrix (Fin d) (Fin d) ℂ, (2 : ℝ) • (P * Q) = P * Q + P * Q :=
    fun P Q ↦ two_smul ℝ (P * Q)
  unfold twoExpQuad latCurv4D bchCurvComm4D linCurv4D
  rw [h2A A₁ A₂, h2A A₄ A₃]
  have hsub :
      (1 + a • (A₁ + A₂) + (a ^ 2 / 2 : ℝ) • (A₁ ^ 2 + (A₁ * A₂ + A₁ * A₂) + A₂ ^ 2)) -
        (1 + a • (A₄ + A₃) + (a ^ 2 / 2 : ℝ) • (A₄ ^ 2 + (A₄ * A₃ + A₄ * A₃) + A₃ ^ 2)) =
      a • (A₁ + A₂ - A₃ - A₄) +
        (a ^ 2 / 2 : ℝ) •
          ((A₁ ^ 2 + A₁ * A₂ + A₁ * A₂ + A₂ ^ 2) - (A₄ ^ 2 + A₄ * A₃ + A₄ * A₃ + A₃ ^ 2)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [hsub, hring]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  dsimp only [A₁, A₂, A₃, A₄]
  push_cast
  ring

private lemma exp_mul_exp_sub_twoExpQuad_le_fcbm {d : ℕ} (a : ℝ)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hAn : frobNorm A ≤ M₀) (hBn : frobNorm B ≤ M₀) (haM : |a| * M₀ ≤ 1) :
    frobNorm (NormedSpace.exp (a • A) * NormedSpace.exp (a • B) - twoExpQuad a A B) ≤
      4 * M₀ ^ 3 * |a| ^ 3 := by
  set t : ℝ := |a| * M₀
  have haA : frobNorm (a • A) ≤ t := by
    rw [frobNorm_smul]; exact mul_le_mul_of_nonneg_left hAn (abs_nonneg a)
  have haB : frobNorm (a • B) ≤ t := by
    rw [frobNorm_smul]; exact mul_le_mul_of_nonneg_left hBn (abs_nonneg a)
  have hexp_le4 : ∀ u : ℝ, u ≤ 1 → Real.exp u ≤ 4 := fun u hu ↦
    (Real.exp_le_exp.mpr hu).trans (by linarith [Real.exp_one_lt_d9])
  set RA := NormedSpace.exp (a • A) - expTaylorPoly 3 (a • A)
  set RB := NormedSpace.exp (a • B) - expTaylorPoly 3 (a • B)
  have hRA : frobNorm RA ≤ (2 / 3 : ℝ) * t ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) (a • A)
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hexp4 : Real.exp (frobNorm (a • A)) ≤ 4 := hexp_le4 _ (haA.trans haM)
    have hp3 : frobNorm (a • A) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) haA 3
    calc frobNorm RA
        ≤ (1 / 6 : ℝ) * frobNorm (a • A) ^ 3 * Real.exp (frobNorm (a • A)) := h
      _ ≤ (1 / 6 : ℝ) * t ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * t ^ 3 := by ring
  have hRB : frobNorm RB ≤ (2 / 3 : ℝ) * t ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) (a • B)
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hexp4 : Real.exp (frobNorm (a • B)) ≤ 4 := hexp_le4 _ (haB.trans haM)
    have hp3 : frobNorm (a • B) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) haB 3
    calc frobNorm RB
        ≤ (1 / 6 : ℝ) * frobNorm (a • B) ^ 3 * Real.exp (frobNorm (a • B)) := h
      _ ≤ (1 / 6 : ℝ) * t ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * t ^ 3 := by ring
  set PA := expTaylorPoly 3 (a • A)
  set PB := expTaylorPoly 3 (a • B)
  have hEA : NormedSpace.exp (a • A) = PA + RA := by dsimp [RA, PA]; abel
  have hEB : NormedSpace.exp (a • B) = PB + RB := by dsimp [RB, PB]; abel
  have hPA_eq : PA = 1 + a • A + (a ^ 2 / 2 : ℝ) • A ^ 2 := by
    dsimp [PA]; rw [expTaylorPoly_three, smul_pow, smul_smul]
    have hc : (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 := by ring
    rw [hc]
  have hPB_eq : PB = 1 + a • B + (a ^ 2 / 2 : ℝ) • B ^ 2 := by
    dsimp [PB]; rw [expTaylorPoly_three, smul_pow, smul_smul]
    have hc : (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 := by ring
    rw [hc]
  have hB2 : frobNorm (B ^ 2) ≤ M₀ ^ 2 := by
    rw [sq]; exact (frobNorm_mul_le B B).trans
      (by simpa [sq] using mul_le_mul hBn hBn (frobNorm_nonneg B) hM₀)
  have hA2 : frobNorm (A ^ 2) ≤ M₀ ^ 2 := by
    rw [sq]; exact (frobNorm_mul_le A A).trans
      (by simpa [sq] using mul_le_mul hAn hAn (frobNorm_nonneg A) hM₀)
  have hPB_sub_1 : frobNorm (PB - 1) ≤ (3 / 2 : ℝ) * t := by
    have heq : PB - 1 = a • B + (a ^ 2 / 2 : ℝ) • B ^ 2 := by rw [hPB_eq]; abel
    rw [heq]
    have h1 := frobNorm_add_le (a • B) ((a ^ 2 / 2 : ℝ) • B ^ 2)
    have h2 : frobNorm ((a ^ 2 / 2 : ℝ) • B ^ 2) ≤ (1 / 2 : ℝ) * t ^ 2 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
      calc (a ^ 2 / 2 : ℝ) * frobNorm (B ^ 2)
          ≤ (a ^ 2 / 2 : ℝ) * M₀ ^ 2 := mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = (1 / 2 : ℝ) * t ^ 2 := by dsimp [t]; rw [mul_pow, sq_abs]; ring
    have ht_nn : 0 ≤ t := mul_nonneg (abs_nonneg a) hM₀
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    linarith
  have hpoly : PA * PB - twoExpQuad a A B =
      (a ^ 3 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2) + (a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2) := by
    rw [hPA_eq, hPB_eq]
    unfold twoExpQuad
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add, two_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hpoly_le : frobNorm (PA * PB - twoExpQuad a A B) ≤ (5 / 4 : ℝ) * t ^ 3 := by
    rw [hpoly]
    have h1 := frobNorm_add_le ((a ^ 3 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2))
      ((a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2))
    have hA2B : frobNorm (A ^ 2 * B) ≤ M₀ ^ 3 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm (A ^ 2) * frobNorm B ≤ M₀ ^ 2 * M₀ :=
              mul_le_mul hA2 hBn (frobNorm_nonneg _) (by positivity)
          _ = M₀ ^ 3 := by ring)
    have hAB2 : frobNorm (A * B ^ 2) ≤ M₀ ^ 3 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm A * frobNorm (B ^ 2) ≤ M₀ * M₀ ^ 2 :=
              mul_le_mul hAn hB2 (frobNorm_nonneg _) hM₀
          _ = M₀ ^ 3 := by ring)
    have hA2B2 : frobNorm (A ^ 2 * B ^ 2) ≤ M₀ ^ 4 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm (A ^ 2) * frobNorm (B ^ 2) ≤ M₀ ^ 2 * M₀ ^ 2 :=
              mul_le_mul hA2 hB2 (frobNorm_nonneg _) (by positivity)
          _ = M₀ ^ 4 := by ring)
    have hc3 : frobNorm ((a ^ 3 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2)) ≤ t ^ 3 := by
      rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum := frobNorm_add_le (A ^ 2 * B) (A * B ^ 2)
      calc (|a| ^ 3 / 2) * frobNorm (A ^ 2 * B + A * B ^ 2)
          ≤ (|a| ^ 3 / 2) * (2 * M₀ ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = t ^ 3 := by dsimp [t]; rw [mul_pow]; ring
    have hc4 : frobNorm ((a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2)) ≤ (1 / 4 : ℝ) * t ^ 4 := by
      rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc (|a| ^ 4 / 4) * frobNorm (A ^ 2 * B ^ 2)
          ≤ (|a| ^ 4 / 4) * M₀ ^ 4 := mul_le_mul_of_nonneg_left hA2B2 (by positivity)
        _ = (1 / 4 : ℝ) * t ^ 4 := by dsimp [t]; rw [mul_pow]; ring
    have ht4_le : t ^ 4 ≤ t ^ 3 := by
      calc t ^ 4 = t ^ 3 * t := by ring
        _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left haM (by positivity)
        _ = t ^ 3 := mul_one _
    linarith
  have hsplit : NormedSpace.exp (a • A) * NormedSpace.exp (a • B) - twoExpQuad a A B =
      (PA * PB - twoExpQuad a A B) + NormedSpace.exp (a • A) * RB +
        (RA + RA * (PB - 1)) := by
    have h1 : NormedSpace.exp (a • A) * NormedSpace.exp (a • B) =
        NormedSpace.exp (a • A) * PB + NormedSpace.exp (a • A) * RB := by
      rw [hEB, Matrix.mul_add]
    have h2 : NormedSpace.exp (a • A) * PB = PA * PB + RA * PB := by
      rw [hEA, Matrix.add_mul]
    have h3 : RA + RA * (PB - 1) = RA * PB := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, h2, h3]; abel
  rw [hsplit]
  have huRB : frobNorm (NormedSpace.exp (a • A) * RB) = frobNorm RB :=
    frobNorm_unitary_mul_left (expUnitary (a • A) (skew_real_smul a hA)) RB
  have hRAPB : frobNorm (RA + RA * (PB - 1)) ≤ (5 / 3 : ℝ) * t ^ 3 := by
    have h1 := frobNorm_add_le RA (RA * (PB - 1))
    have h2 := frobNorm_mul_le RA (PB - 1)
    have hpb1 : 1 + frobNorm (PB - 1) ≤ 5 / 2 := by linarith [hPB_sub_1, haM]
    calc frobNorm (RA + RA * (PB - 1))
        ≤ frobNorm RA * (1 + frobNorm (PB - 1)) := by linarith
      _ ≤ ((2 / 3 : ℝ) * t ^ 3) * (5 / 2 : ℝ) :=
          mul_le_mul hRA hpb1 (by linarith [frobNorm_nonneg (PB - 1)]) (by positivity)
      _ = (5 / 3 : ℝ) * t ^ 3 := by ring
  have hs1 := frobNorm_add_le
    ((PA * PB - twoExpQuad a A B) + NormedSpace.exp (a • A) * RB) (RA + RA * (PB - 1))
  have hs2 := frobNorm_add_le (PA * PB - twoExpQuad a A B) (NormedSpace.exp (a • A) * RB)
  rw [huRB] at hs2
  have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg (mul_nonneg (abs_nonneg a) hM₀) 3
  have ht3_eq : M₀ ^ 3 * |a| ^ 3 = t ^ 3 := by dsimp [t]; ring
  rw [show 4 * M₀ ^ 3 * |a| ^ 3 = 4 * (M₀ ^ 3 * |a| ^ 3) by ring, ht3_eq]
  linarith

private lemma abs_frobNorm_sub_le_fcbm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  have h1 : frobNorm A ≤ frobNorm (A - B) + frobNorm B := by
    simpa [sub_add_cancel] using frobNorm_add_le (A - B) B
  have h2 : frobNorm B ≤ frobNorm (A - B) + frobNorm A := by
    have h := frobNorm_add_le (B - A) A
    simpa [sub_add_cancel, frobNorm_sub_rev] using h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma half_frobNorm_sq_sub_le_fcbm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 2 : ℝ) * frobNorm B ^ 2| ≤
      frobNorm B * frobNorm (A - B) + (1 / 2 : ℝ) * frobNorm (A - B) ^ 2 := by
  have h1 : |frobNorm A - frobNorm B| ≤ frobNorm (A - B) :=
    abs_frobNorm_sub_le_fcbm A B
  have h2 : frobNorm A ≤ frobNorm B + frobNorm (A - B) := by
    have h := frobNorm_add_le B (A - B)
    simpa [add_sub_cancel] using h
  have hrew : (1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 2 : ℝ) * frobNorm B ^ 2 =
      (1 / 2 : ℝ) * ((frobNorm A - frobNorm B) * (frobNorm A + frobNorm B)) := by ring
  rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
  have hm := mul_le_mul h1
    (by linarith : frobNorm A + frobNorm B ≤ 2 * frobNorm B + frobNorm (A - B))
    (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
    (frobNorm_nonneg (A - B))
  have hexp : frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) =
      2 * (frobNorm B * frobNorm (A - B)) + frobNorm (A - B) ^ 2 := by ring
  rw [hexp] at hm
  linarith

/-- **`FCBM2a` (`faithfulPlaq_bch_curv_bound`):**
    Quantitative `O(|a|^5)` non-abelian plaquette BCH bound on any `F : FaithfulGaugeCarrier G d`
    without requiring `IsSubspaceIrreducible`. -/
theorem faithfulPlaq_bch_curv_bound
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} (a : ℝ)
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ e, X e ∈ F.lieAlg)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (hlin_bdd : frobNorm (linCurv4D X x pq.1.1 pq.1.2) ≤ |a| * M₁)
    (haM : |a| * M₀ ≤ 1) :
    |(d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (expLinkFaithful F a X hX) (x, pq)) -
        (a ^ 2 / 2 : ℝ) * frobNorm (latCurv4D a X x pq.1.1 pq.1.2) ^ 2| ≤
      100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5 := by
  set μ := pq.1.1
  set ν := pq.1.2
  rw [faithful_plaq_defect_eq_half_twoStep_diff_sq]
  simp only [expLinkFaithful, rep_expElemFaithful]
  set F_curv := latCurv4D a X x μ ν
  set D_actual :=
    (NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν))) -
      (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)))
  set E := D_actual - a • F_curv
  have h12 := exp_mul_exp_sub_twoExpQuad_le_fcbm a (F.hLie_skew _ (hX (x, μ))) hM₀
    (hX_bdd (x, μ)) (hX_bdd (shiftSite4D x μ, ν)) haM
  have h43 := exp_mul_exp_sub_twoExpQuad_le_fcbm a (F.hLie_skew _ (hX (x, ν))) hM₀
    (hX_bdd (x, ν)) (hX_bdd (shiftSite4D x ν, μ)) haM
  have hE_eq : E =
      (NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν)) -
          twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν))) -
        (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)) -
          twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ))) +
        (a ^ 2 / 2 : ℝ) •
          (linCurv4D X x μ ν *
            (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))) := by
    have hq := twoExpQuad_sub_eq_curv_fcbm a X x μ ν
    have hF_eq := eq_sub_of_add_eq hq.symm
    dsimp [E, D_actual, F_curv]; rw [hF_eq]; abel
  have hsum4 : frobNorm (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν)) ≤
      4 * M₀ := by
    have s1 := frobNorm_add_le
      (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ)) (X (x, ν))
    have s2 := frobNorm_add_le (X (x, μ) + X (shiftSite4D x μ, ν)) (X (shiftSite4D x ν, μ))
    have s3 := frobNorm_add_le (X (x, μ)) (X (shiftSite4D x μ, ν))
    linarith [hX_bdd (x, μ), hX_bdd (shiftSite4D x μ, ν),
      hX_bdd (shiftSite4D x ν, μ), hX_bdd (x, ν)]
  have hmid_le : frobNorm ((a ^ 2 / 2 : ℝ) •
      (linCurv4D X x μ ν *
        (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν)))) ≤
      2 * M₀ * M₁ * |a| ^ 3 := by
    rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have hm := (frobNorm_mul_le _ _).trans
      (mul_le_mul hlin_bdd hsum4 (frobNorm_nonneg _) (mul_nonneg (abs_nonneg a) hM₁))
    calc (a ^ 2 / 2 : ℝ) *
          frobNorm (linCurv4D X x μ ν *
            (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν)))
        ≤ (a ^ 2 / 2 : ℝ) * ((|a| * M₁) * (4 * M₀)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2 * M₀ * M₁ * |a| ^ 3 := by rw [← sq_abs a]; ring
  have hE_le : frobNorm E ≤ (8 * M₀ ^ 3 + 2 * M₀ * M₁) * |a| ^ 3 := by
    rw [hE_eq]
    have t1 := frobNorm_add_le
      ((NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν)) -
          twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν))) -
        (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)) -
          twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ))))
      ((a ^ 2 / 2 : ℝ) •
        (linCurv4D X x μ ν *
          (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))))
    have t2 := frobNorm_sub_le
      (NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν)) -
        twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν)))
      (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)) -
        twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ)))
    linarith
  have hbch_le : frobNorm (bchCurvComm4D X x μ ν) ≤ 2 * M₀ ^ 2 + 2 * M₀ * (|a| * M₁) := by
    have hcomm_eq : bchCurvComm4D X x μ ν =
        (1 / 2 : ℝ) • (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)) +
          lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)) -
          lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν))) := by
      unfold bchCurvComm4D
      congr 1
      unfold linCurv4D lieBrack
      noncomm_ring
    rw [hcomm_eq, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hbr_le : ∀ P Q : Matrix (Fin d) (Fin d) ℂ,
        frobNorm (lieBrack P Q) ≤ 2 * (frobNorm P * frobNorm Q) := fun P Q ↦ by
      unfold lieBrack
      have h1 := frobNorm_sub_le (P * Q) (Q * P)
      have h2 := frobNorm_mul_le P Q
      have h3 := frobNorm_mul_le Q P
      linarith
    have c1 : frobNorm (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν))) ≤ 2 * M₀ ^ 2 :=
      (hbr_le _ _).trans (by
        have hm := mul_le_mul (hX_bdd (x, μ)) (hX_bdd (shiftSite4D x μ, ν))
          (frobNorm_nonneg _) hM₀
        linarith [show M₀ * M₀ = M₀ ^ 2 from (sq M₀).symm])
    have c2 : frobNorm (lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν))) ≤ 2 * M₀ ^ 2 :=
      (hbr_le _ _).trans (by
        have hm := mul_le_mul (hX_bdd (shiftSite4D x ν, μ)) (hX_bdd (x, ν))
          (frobNorm_nonneg _) hM₀
        linarith [show M₀ * M₀ = M₀ ^ 2 from (sq M₀).symm])
    have c3 : frobNorm (lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν))) ≤
        4 * M₀ * (|a| * M₁) := by
      have hs := (frobNorm_add_le (X (shiftSite4D x ν, μ)) (X (x, ν))).trans
        (by linarith [hX_bdd (shiftSite4D x ν, μ), hX_bdd (x, ν)] :
          frobNorm (X (shiftSite4D x ν, μ)) + frobNorm (X (x, ν)) ≤ 2 * M₀)
      exact (hbr_le _ _).trans (by
        have hm := mul_le_mul hlin_bdd hs (frobNorm_nonneg _) (by positivity)
        nlinarith)
    have s1 := frobNorm_sub_le
      (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)) + lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)))
      (lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν)))
    have s2 := frobNorm_add_le (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)))
      (lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)))
    linarith
  have hF_le : frobNorm F_curv ≤ |a| * (3 * M₁ + 2 * M₀ ^ 2) := by
    dsimp [F_curv]; unfold latCurv4D
    have h1 := frobNorm_add_le (linCurv4D X x μ ν) (a • bchCurvComm4D X x μ ν)
    rw [frobNorm_smul] at h1
    have h2 : |a| * frobNorm (bchCurvComm4D X x μ ν) ≤ |a| * (2 * M₀ ^ 2 + 2 * M₁) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      nlinarith [hbch_le, mul_le_mul_of_nonneg_right haM hM₁]
    linarith
  have hdiff_sq :
      |(1 / 2 : ℝ) * frobNorm D_actual ^ 2 - (a ^ 2 / 2 : ℝ) * frobNorm F_curv ^ 2| ≤
        |a| * frobNorm F_curv * frobNorm E + (1 / 2 : ℝ) * frobNorm E ^ 2 := by
    have h := half_frobNorm_sq_sub_le_fcbm D_actual (a • F_curv)
    have hfa : frobNorm (a • F_curv) = |a| * frobNorm F_curv := frobNorm_smul a F_curv
    have hsqa : (1 / 2 : ℝ) * frobNorm (a • F_curv) ^ 2 =
        (a ^ 2 / 2 : ℝ) * frobNorm F_curv ^ 2 := by
      rw [hfa, mul_pow, sq_abs]; ring
    dsimp [E]
    rw [← hsqa]
    simpa [hfa, mul_assoc] using h
  set K : ℝ := M₀ + M₁ + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hM0_K : M₀ ≤ K := by dsimp [K]; linarith
  have hM1_K : M₁ ≤ K := by dsimp [K]; linarith
  have hF_K : frobNorm F_curv ≤ 5 * K ^ 2 * |a| := by
    have h3 : 3 * M₁ + 2 * M₀ ^ 2 ≤ 5 * K ^ 2 := by
      have hm02 : M₀ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hM₀ hM0_K 2
      nlinarith
    exact hF_le.trans (by
      calc |a| * (3 * M₁ + 2 * M₀ ^ 2) ≤ |a| * (5 * K ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg a)
        _ = 5 * K ^ 2 * |a| := by ring)
  have hE_K : frobNorm E ≤ 10 * K ^ 3 * |a| ^ 3 := by
    have h8 : 8 * M₀ ^ 3 + 2 * M₀ * M₁ ≤ 10 * K ^ 3 := by
      have hm03 : M₀ ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hM₀ hM0_K 3
      have hm01 : M₀ * M₁ ≤ K ^ 2 := by
        rw [sq]; exact mul_le_mul hM0_K hM1_K hM₁ (by linarith)
      nlinarith
    exact hE_le.trans (mul_le_mul_of_nonneg_right h8 (by positivity))
  have hk56 : K ^ 5 ≤ K ^ 6 := pow_le_pow_right₀ hK1 (by decide)
  have hFE : |a| * frobNorm F_curv * frobNorm E ≤ 50 * K ^ 6 * |a| ^ 5 := by
    have hp := mul_le_mul hF_K hE_K (frobNorm_nonneg E) (by positivity)
    calc |a| * frobNorm F_curv * frobNorm E
        = |a| * (frobNorm F_curv * frobNorm E) := mul_assoc _ _ _
      _ ≤ |a| * ((5 * K ^ 2 * |a|) * (10 * K ^ 3 * |a| ^ 3)) :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg a)
      _ = 50 * K ^ 5 * |a| ^ 5 := by ring
      _ ≤ 50 * K ^ 6 * |a| ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hE2 : (1 / 2 : ℝ) * frobNorm E ^ 2 ≤ 50 * K ^ 6 * |a| ^ 5 := by
    have hE_alt : frobNorm E ≤ (8 * M₀ ^ 2 + 2 * M₁) * (|a| * M₀) * |a| ^ 2 := by
      calc frobNorm E ≤ (8 * M₀ ^ 3 + 2 * M₀ * M₁) * |a| ^ 3 := hE_le
        _ = (8 * M₀ ^ 2 + 2 * M₁) * (|a| * M₀) * |a| ^ 2 := by ring
    have h1 : 8 * M₀ ^ 2 + 2 * M₁ ≤ 10 * K ^ 2 := by
      have hm02 : M₀ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hM₀ hM0_K 2
      nlinarith
    have hE_sq1 : frobNorm E ≤ 10 * K ^ 2 * |a| ^ 2 := by
      calc frobNorm E ≤ (8 * M₀ ^ 2 + 2 * M₁) * (|a| * M₀) * |a| ^ 2 := hE_alt
        _ ≤ (8 * M₀ ^ 2 + 2 * M₁) * 1 * |a| ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left haM (by positivity)) (by positivity)
        _ ≤ (10 * K ^ 2) * 1 * |a| ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 zero_le_one) (by positivity)
        _ = 10 * K ^ 2 * |a| ^ 2 := by ring
    have hprod : frobNorm E ^ 2 ≤ (10 * K ^ 2 * |a| ^ 2) * (10 * K ^ 3 * |a| ^ 3) := by
      rw [sq]
      exact mul_le_mul hE_sq1 hE_K (frobNorm_nonneg E) (by positivity)
    calc (1 / 2 : ℝ) * frobNorm E ^ 2
        ≤ (1 / 2 : ℝ) * ((10 * K ^ 2 * |a| ^ 2) * (10 * K ^ 3 * |a| ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 50 * K ^ 5 * |a| ^ 5 := by ring
      _ ≤ 50 * K ^ 6 * |a| ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private lemma single_exp_linear_approx_fcbm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8) (hA : frobNorm A ≤ M₀) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 ∧
      frobNorm (NormedSpace.exp A - 1) ≤ 2 * M₀ := by
  have hle1 : frobNorm A ≤ 1 := hA.trans (by linarith)
  have hexp4 : Real.exp (frobNorm A) ≤ 4 :=
    (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
  have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) A
  rw [expTaylorPoly_two] at hrem
  have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
  rw [hf2] at hrem
  have hsub : NormedSpace.exp A - (1 + A) = NormedSpace.exp A - 1 - A := by abel
  rw [hsub] at hrem
  have hp2 : frobNorm A ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg A) hA 2
  have herr : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 := by
    calc frobNorm (NormedSpace.exp A - 1 - A)
        ≤ (1 / 2 : ℝ) * frobNorm A ^ 2 * Real.exp (frobNorm A) := hrem
      _ ≤ (1 / 2 : ℝ) * M₀ ^ 2 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = 2 * M₀ ^ 2 := by ring
  refine ⟨herr, ?_⟩
  have h1 : NormedSpace.exp A - 1 = A + (NormedSpace.exp A - 1 - A) := by abel
  rw [h1]
  have htri := frobNorm_add_le A (NormedSpace.exp A - 1 - A)
  nlinarith

private lemma unitary_mul_lin_fcbm {d : ℕ}
    (u₁ u₂ : Matrix.unitaryGroup (Fin d) ℂ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ)
    {E₁ E₂ R₁ R₂ D₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (he₁ : frobNorm (u₁.1 - 1 - A₁) ≤ E₁)
    (he₂ : frobNorm (u₂.1 - 1 - A₂) ≤ E₂)
    (hr₁ : frobNorm (u₁.1 - 1) ≤ R₁)
    (hd₂ : frobNorm (u₂.1 - 1) ≤ D₂)
    (ha₂ : frobNorm A₂ ≤ R₂) :
    frobNorm ((u₁ * u₂).1 - 1 - (A₁ + A₂)) ≤ E₁ + E₂ + R₁ * R₂ ∧
      frobNorm ((u₁ * u₂).1 - 1) ≤ R₁ + D₂ := by
  have hid1 : (u₁ * u₂).1 - 1 - (A₁ + A₂) =
      (u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂) + (u₁.1 - 1) * A₂ := by
    change u₁.1 * u₂.1 - 1 - (A₁ + A₂) = _; noncomm_ring
  have hid2 : (u₁ * u₂).1 - 1 = (u₁.1 - 1) + u₁.1 * (u₂.1 - 1) := by
    change u₁.1 * u₂.1 - 1 = _; noncomm_ring
  have hu_iso1 : frobNorm (u₁.1 * (u₂.1 - 1 - A₂)) = frobNorm (u₂.1 - 1 - A₂) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1 - A₂)
  have hu_iso2 : frobNorm (u₁.1 * (u₂.1 - 1)) = frobNorm (u₂.1 - 1) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1)
  have hmul_le : frobNorm ((u₁.1 - 1) * A₂) ≤ R₁ * R₂ :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hr₁ ha₂ (frobNorm_nonneg _) hR₁)
  refine ⟨?_, ?_⟩
  · rw [hid1]
    have ht1 := frobNorm_add_le
      ((u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂)) ((u₁.1 - 1) * A₂)
    have ht2 := frobNorm_add_le (u₁.1 - 1 - A₁) (u₁.1 * (u₂.1 - 1 - A₂))
    rw [hu_iso1] at ht2
    linarith
  · rw [hid2]
    have ht := frobNorm_add_le (u₁.1 - 1) (u₁.1 * (u₂.1 - 1))
    rw [hu_iso2] at ht
    linarith

private lemma unitary_inv_lin_fcbm {d : ℕ}
    (u : Matrix.unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    {E R A_b : ℝ} (hAb : 0 ≤ A_b)
    (he : frobNorm (u.1 - 1 - B) ≤ E)
    (hr : frobNorm (u.1 - 1) ≤ R)
    (hb : frobNorm B ≤ A_b) :
    frobNorm ((u⁻¹).1 - 1 - (-B)) ≤ E + A_b * R ∧
      frobNorm ((u⁻¹).1 - 1) ≤ R := by
  have hinv : (u⁻¹).1 * u.1 = 1 := by
    change (u⁻¹ * u).1 = 1; rw [inv_mul_cancel]; rfl
  have hmul_u : ((u⁻¹).1 - 1 - (-B)) * u.1 = -(u.1 - 1 - B) + B * (u.1 - 1) := by
    calc ((u⁻¹).1 - 1 - (-B)) * u.1
        = (u⁻¹).1 * u.1 - u.1 + B * u.1 := by noncomm_ring
      _ = 1 - u.1 + B * u.1 := by rw [hinv]
      _ = -(u.1 - 1 - B) + B * (u.1 - 1) := by noncomm_ring
  have hiso1 : frobNorm ((u⁻¹).1 - 1 - (-B)) = frobNorm (((u⁻¹).1 - 1 - (-B)) * u.1) :=
    (frobNorm_unitary_mul_right _ u).symm
  have hmul_dev : ((u⁻¹).1 - 1) * u.1 = -(u.1 - 1) := by
    calc ((u⁻¹).1 - 1) * u.1 = (u⁻¹).1 * u.1 - u.1 := by noncomm_ring
      _ = 1 - u.1 := by rw [hinv]
      _ = -(u.1 - 1) := by abel
  have hiso2 : frobNorm ((u⁻¹).1 - 1) = frobNorm (((u⁻¹).1 - 1) * u.1) :=
    (frobNorm_unitary_mul_right _ u).symm
  refine ⟨?_, ?_⟩
  · rw [hiso1, hmul_u]
    have ht := frobNorm_add_le (-(u.1 - 1 - B)) (B * (u.1 - 1))
    rw [frobNorm_neg] at ht
    have hm : frobNorm (B * (u.1 - 1)) ≤ A_b * R :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hb hr (frobNorm_nonneg _) hAb)
    linarith
  · rw [hiso2, hmul_dev, frobNorm_neg]; exact hr

private lemma stapledPath_gen_lin_fcbm
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (Z : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {M₀ c₂ : ℝ} (hM₀ : 0 ≤ M₀) (hc₂ : 0 ≤ c₂)
    (heU : ∀ e, frobNorm (F.rep.ρ (U e) - 1 - Z e) ≤ c₂ * M₀ ^ 2)
    (hrU : ∀ e, frobNorm (F.rep.ρ (U e) - 1) ≤ 2 * M₀)
    (hZ : ∀ e, frobNorm (Z e) ≤ M₀)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    let uHol := repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ)
    frobNorm (uHol.1 - 1 - linStapledPath Z ℓ η σ) ≤ (10 * c₂ + 122) * M₀ ^ 2 ∧
      frobNorm (uHol.1 - 1) ≤ 20 * M₀ ∧
      frobNorm (linStapledPath Z ℓ η σ) ≤ 10 * M₀ := by
  have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      frobNorm ((repToUnitaryHom F.rep (condStepHol U y ν b)).1 - 1 - linCondStep Z y ν b) ≤
        c₂ * M₀ ^ 2 ∧
      frobNorm ((repToUnitaryHom F.rep (condStepHol U y ν b)).1 - 1) ≤ 2 * M₀ ∧
      frobNorm (linCondStep Z y ν b) ≤ M₀ := by
    intro y ν b
    cases b
    · simp only [condStepHol, linCondStep, Bool.cond_false, map_one, sub_zero]
      have hz : ((1 : Matrix.unitaryGroup (Fin d) ℂ).1 - 1) = 0 := sub_self 1
      rw [hz, frobNorm_zero]
      exact ⟨by positivity, by positivity, hM₀⟩
    · simp only [condStepHol, linCondStep, Bool.cond_true]
      exact ⟨heU (y, ν), hrU (y, ν), hZ (y, ν)⟩
  have hfwd : ∀ (y0 : Site4D Nf),
      let uF := repToUnitaryHom F.rep (fwdTransPath U y0 η σ)
      frobNorm (uF.1 - 1 - linFwdTrans Z y0 η σ) ≤ (4 * c₂ + 12) * M₀ ^ 2 ∧
        frobNorm (uF.1 - 1) ≤ 8 * M₀ ∧
        frobNorm (linFwdTrans Z y0 η σ) ≤ 4 * M₀ := by
    intro y0
    let y1 := condStepSite y0 (σ 0) (η (σ 0))
    let y2 := condStepSite y1 (σ 1) (η (σ 1))
    let y3 := condStepSite y2 (σ 2) (η (σ 2))
    obtain ⟨he0, hr0, ha0⟩ := hcond y0 (σ 0) (η (σ 0))
    obtain ⟨he1, hr1, ha1⟩ := hcond y1 (σ 1) (η (σ 1))
    obtain ⟨he2, hr2, ha2⟩ := hcond y2 (σ 2) (η (σ 2))
    obtain ⟨he3, hr3, ha3⟩ := hcond y3 (σ 3) (η (σ 3))
    obtain ⟨he01, hr01⟩ := unitary_mul_lin_fcbm
      (repToUnitaryHom F.rep (condStepHol U y0 (σ 0) (η (σ 0))))
      (repToUnitaryHom F.rep (condStepHol U y1 (σ 1) (η (σ 1))))
      _ _ (by positivity) he0 he1 hr0 hr1 ha1
    obtain ⟨he012, hr012⟩ := unitary_mul_lin_fcbm _ _ _ _
      (by positivity) he01 he2 hr01 hr2 ha2
    obtain ⟨he0123, hr0123⟩ := unitary_mul_lin_fcbm _ _ _ _
      (by positivity) he012 he3 hr012 hr3 ha3
    have hhom : repToUnitaryHom F.rep (fwdTransPath U y0 η σ) =
        repToUnitaryHom F.rep (condStepHol U y0 (σ 0) (η (σ 0))) *
          repToUnitaryHom F.rep (condStepHol U y1 (σ 1) (η (σ 1))) *
          repToUnitaryHom F.rep (condStepHol U y2 (σ 2) (η (σ 2))) *
          repToUnitaryHom F.rep (condStepHol U y3 (σ 3) (η (σ 3))) := by
      unfold fwdTransPath; dsimp only [y1, y2, y3]; simp only [map_mul]
    have hlin : linFwdTrans Z y0 η σ =
        linCondStep Z y0 (σ 0) (η (σ 0)) + linCondStep Z y1 (σ 1) (η (σ 1)) +
          linCondStep Z y2 (σ 2) (η (σ 2)) + linCondStep Z y3 (σ 3) (η (σ 3)) := rfl
    have ha_sum : frobNorm (linFwdTrans Z y0 η σ) ≤ 4 * M₀ := by
      rw [hlin]
      have t1 := frobNorm_add_le
        (linCondStep Z y0 (σ 0) (η (σ 0)) + linCondStep Z y1 (σ 1) (η (σ 1)) +
          linCondStep Z y2 (σ 2) (η (σ 2)))
        (linCondStep Z y3 (σ 3) (η (σ 3)))
      have t2 := frobNorm_add_le
        (linCondStep Z y0 (σ 0) (η (σ 0)) + linCondStep Z y1 (σ 1) (η (σ 1)))
        (linCondStep Z y2 (σ 2) (η (σ 2)))
      have t3 := frobNorm_add_le (linCondStep Z y0 (σ 0) (η (σ 0)))
        (linCondStep Z y1 (σ 1) (η (σ 1)))
      linarith
    refine ⟨?_, ?_, ha_sum⟩
    · rw [hhom, hlin]; nlinarith
    · rw [hhom]; linarith
  let z_w := blockSite4D (Nf := Nf) ℓ.1 η
  obtain ⟨he_f, hr_f, ha_f⟩ := hfwd (dblSite4D ℓ.1)
  obtain ⟨he_b, hr_b, ha_b⟩ := hfwd (dblSite4D (shiftSite4D ℓ.1 ℓ.2))
  obtain ⟨he_long, hr_long⟩ := unitary_mul_lin_fcbm
    (repToUnitaryHom F.rep (U (z_w, ℓ.2)))
    (repToUnitaryHom F.rep (U (shiftSite4D z_w ℓ.2, ℓ.2)))
    (Z (z_w, ℓ.2)) (Z (shiftSite4D z_w ℓ.2, ℓ.2))
    (by positivity) (heU _) (heU _) (hrU _) (hrU _) (hZ _)
  have ha_long : frobNorm (linLongTwoStep Z z_w ℓ.2) ≤ 2 * M₀ := by
    unfold linLongTwoStep
    linarith [frobNorm_add_le (Z (z_w, ℓ.2)) (Z (shiftSite4D z_w ℓ.2, ℓ.2)),
      hZ (z_w, ℓ.2), hZ (shiftSite4D z_w ℓ.2, ℓ.2)]
  have hlong_hom : repToUnitaryHom F.rep (longTwoStep U z_w ℓ.2) =
      repToUnitaryHom F.rep (U (z_w, ℓ.2)) *
        repToUnitaryHom F.rep (U (shiftSite4D z_w ℓ.2, ℓ.2)) := by
    unfold longTwoStep; simp only [map_mul]
  rw [← hlong_hom] at he_long hr_long
  obtain ⟨he_fl, hr_fl⟩ := unitary_mul_lin_fcbm
    (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D ℓ.1) η σ))
    (repToUnitaryHom F.rep (longTwoStep U z_w ℓ.2))
    (linFwdTrans Z (dblSite4D ℓ.1) η σ) (linLongTwoStep Z z_w ℓ.2)
    (by positivity) he_f he_long hr_f hr_long ha_long
  obtain ⟨he_inv, hr_inv⟩ := unitary_inv_lin_fcbm
    (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))
    (linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    (by positivity) he_b hr_b ha_b
  have ha_neg_b : frobNorm (-linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ) ≤ 4 * M₀ := by
    rw [frobNorm_neg]; exact ha_b
  obtain ⟨he_all, hr_all⟩ := unitary_mul_lin_fcbm _ _ _ _
    (by positivity) he_fl he_inv hr_fl hr_inv ha_neg_b
  have hhom_sp : repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ) =
      (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D ℓ.1) η σ) *
        repToUnitaryHom F.rep (longTwoStep U z_w ℓ.2)) *
        (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))⁻¹ := by
    unfold stapledPathHolonomy; dsimp only [z_w]; simp only [map_mul, map_inv]
  have hlin_eq : linFwdTrans Z (dblSite4D ℓ.1) η σ + linLongTwoStep Z z_w ℓ.2 +
      (-linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ) = linStapledPath Z ℓ η σ := by
    unfold linStapledPath; abel
  have ha_tot : frobNorm (linStapledPath Z ℓ η σ) ≤ 10 * M₀ := by
    rw [← hlin_eq]
    have ht1 := frobNorm_add_le
      (linFwdTrans Z (dblSite4D ℓ.1) η σ + linLongTwoStep Z z_w ℓ.2)
      (-linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    have ht2 := frobNorm_add_le (linFwdTrans Z (dblSite4D ℓ.1) η σ) (linLongTwoStep Z z_w ℓ.2)
    linarith
  refine ⟨?_, ?_, ha_tot⟩
  · rw [hhom_sp, ← hlin_eq]; nlinarith
  · rw [hhom_sp]; linarith

private lemma stapledLinkKer_gen_wire_weld_fcbm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (a : ℝ) (U : Link4D Nf → G) (Z : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ}
    (hY₁ : Y₁ ∈ F.lieAlg) (hY₂ : Y₂ ∈ F.lieAlg)
    {M₀ c₂ K_y E_path C_out : ℝ} (hM₀ : 0 ≤ M₀) (hc₂ : 0 ≤ c₂) (hKy : 0 ≤ K_y)
    (heU : ∀ e, frobNorm (F.rep.ρ (U e) - 1 - Z e) ≤ c₂ * M₀ ^ 2)
    (hrU : ∀ e, frobNorm (F.rep.ρ (U e) - 1) ≤ 2 * M₀)
    (hZ : ∀ e, frobNorm (Z e) ≤ M₀)
    (hKM : K_y * M₀ ≤ 1 / 8)
    (hY₁_bdd : frobNorm Y₁ ≤ K_y * M₀) (hY₂_bdd : frobNorm Y₂ ≤ K_y * M₀)
    (hEp : 2 * K_y ^ 2 + (10 * c₂ + 122) ≤ E_path)
    (hCout : (E_path ^ 2 * M₀ / 2 + (K_y + 10) * E_path) * 2 ≤ C_out)
    (ℓ : Link4D Nc) :
    let v₁ : G := expElemFaithful F Y₁ hY₁
    let v₂ : G := expElemFaithful F Y₂ hY₂
    |Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ v₁ /
          stapledLinkKer G F.wilsonPlaq a U ℓ v₂) -
        (a / 2) * (frobNorm (Y₂ - linStapledAvg Z ℓ) ^ 2 -
          frobNorm (Y₁ - linStapledAvg Z ℓ) ^ 2)| ≤ C_out * |a| * M₀ ^ 3 := by
  intro v₁ v₂
  have hnorm_pos : 0 < stapledLinkNorm G F.wilsonPlaq a U ℓ :=
    stapledLinkNorm_pos G F.continuous_wilsonPlaq a U ℓ
  have hker_ratio :
      stapledLinkKer G F.wilsonPlaq a U ℓ v₁ / stapledLinkKer G F.wilsonPlaq a U ℓ v₂ =
        Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₁ - stapledLinkAct F.wilsonPlaq a U ℓ v₂) := by
    unfold stapledLinkKer
    rw [div_div_div_cancel_right₀ hnorm_pos.ne', ← Real.exp_sub]
  rw [hker_ratio, Real.log_exp, stapledLinkAct_def, stapledLinkAct_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have hinner_sub : ∀ η ∈ faceOffsets4D ℓ.2,
      (∑ σ : Equiv.Perm (Fin 4), F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁)) -
        (∑ σ : Equiv.Perm (Fin 4), F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) =
      ∑ σ : Equiv.Perm (Fin 4),
        (((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
          ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁))) := by
    intro η _; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hinner_sub]
  set S_diff := ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    (((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
      ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁)))
  set Q_diff := ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    ((1 / 2 : ℝ) * frobNorm (Y₂ - linStapledPath Z ℓ η σ) ^ 2 -
      (1 / 2 : ℝ) * frobNorm (Y₁ - linStapledPath Z ℓ η σ) ^ 2)
  have hQ_var : (a / 192) * Q_diff =
      (a / 2) * (frobNorm (Y₂ - linStapledAvg Z ℓ) ^ 2 -
        frobNorm (Y₁ - linStapledAvg Z ℓ) ^ 2) := by
    dsimp [Q_diff]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hv1 := stapled_path_frob_variance_identity Z ℓ Y₁
    have hv2 := stapled_path_frob_variance_identity Z ℓ Y₂
    linear_combination (a / 2) * hv2 - (a / 2) * hv1
  rw [← hQ_var, ← mul_sub, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  have hsingle : ∀ {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ F.lieAlg)
      (hYb : frobNorm Y ≤ K_y * M₀) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      |(d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * expElemFaithful F Y hY) -
          (1 / 2 : ℝ) * frobNorm (Y - linStapledPath Z ℓ η σ) ^ 2| ≤
        (E_path ^ 2 * M₀ / 2 + (K_y + 10) * E_path) * M₀ ^ 3 := by
    intro Y hY hYb η σ
    let W_u := repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ)
    let v_u := repToUnitaryHom F.rep (expElemFaithful F Y hY)
    let P := linStapledPath Z ℓ η σ
    obtain ⟨heW, _, haP⟩ := stapledPath_gen_lin_fcbm F U Z hM₀ hc₂ heU hrU hZ ℓ η σ
    obtain ⟨heV, _⟩ := single_exp_linear_approx_fcbm (mul_nonneg hKy hM₀) hKM hYb
    have hv_val : v_u.1 = NormedSpace.exp Y := rep_expElemFaithful F Y hY
    have hud : (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * expElemFaithful F Y hY) =
        (1 / 2 : ℝ) * frobNorm (v_u.1 - W_u.1) ^ 2 := by
      have h1 : (d : ℝ) - F.wilsonPlaq
          ((stapledPathHolonomy U ℓ η σ)⁻¹ * expElemFaithful F Y hY) =
          unitaryDefect (W_u⁻¹ * v_u) := by
        change (d : ℝ) - (Matrix.trace ((repToUnitaryHom F.rep _).1)).re = _
        simp only [map_mul, map_inv, W_u, v_u]; rfl
      rw [h1, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
      have hiso := (frobNorm_unitary_mul_left W_u ((W_u⁻¹ * v_u).1 - 1)).symm
      have hmul : W_u.1 * ((W_u⁻¹ * v_u).1 - 1) = v_u.1 - W_u.1 := by
        have hw : W_u.1 * (W_u⁻¹ * v_u).1 = v_u.1 := by
          change (W_u * (W_u⁻¹ * v_u)).1 = v_u.1; rw [mul_inv_cancel_left]
        rw [Matrix.mul_sub, Matrix.mul_one, hw]
      rw [hiso, hmul]
    rw [hud]
    set Err := (v_u.1 - 1 - Y) - (W_u.1 - 1 - P)
    have hErr_le : frobNorm Err ≤ E_path * M₀ ^ 2 := by
      have ht : frobNorm Err ≤ frobNorm (NormedSpace.exp Y - 1 - Y) +
          frobNorm (W_u.1 - 1 - P) := by
        dsimp [Err]
        rw [hv_val]
        exact frobNorm_sub_le _ _
      have hkm2 : 2 * (K_y * M₀) ^ 2 = 2 * K_y ^ 2 * M₀ ^ 2 := by ring
      rw [hkm2] at heV
      have hsum_e : frobNorm Err ≤ (2 * K_y ^ 2 + (10 * c₂ + 122)) * M₀ ^ 2 := by
        linarith [ht, heV, heW]
      exact hsum_e.trans (mul_le_mul_of_nonneg_right hEp (sq_nonneg M₀))
    have hYP_le : frobNorm (Y - P) ≤ (K_y + 10) * M₀ := by
      have ht := frobNorm_sub_le Y P
      linarith
    have hsplit : v_u.1 - W_u.1 = (Y - P) + Err := by dsimp [Err]; abel
    have hdiff_le :
        |(1 / 2 : ℝ) * frobNorm ((Y - P) + Err) ^ 2 - (1 / 2 : ℝ) * frobNorm (Y - P) ^ 2| ≤
          (1 / 2 : ℝ) * frobNorm Err ^ 2 + frobNorm (Y - P) * frobNorm Err := by
      have h := half_frobNorm_sq_sub_le_fcbm ((Y - P) + Err) (Y - P)
      have hsub_e : ((Y - P) + Err) - (Y - P) = Err := by abel
      rw [hsub_e] at h
      linarith
    rw [hsplit]
    have hEp_nn : 0 ≤ E_path := by nlinarith [sq_nonneg K_y]
    have hsq_err : frobNorm Err ^ 2 ≤ E_path ^ 2 * M₀ ^ 4 := by
      calc frobNorm Err ^ 2 ≤ (E_path * M₀ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) hErr_le 2
        _ = E_path ^ 2 * M₀ ^ 4 := by ring
    have hprod_yp : frobNorm (Y - P) * frobNorm Err ≤ (K_y + 10) * E_path * M₀ ^ 3 := by
      calc frobNorm (Y - P) * frobNorm Err
          ≤ ((K_y + 10) * M₀) * (E_path * M₀ ^ 2) :=
            mul_le_mul hYP_le hErr_le (frobNorm_nonneg _) (by positivity)
        _ = (K_y + 10) * E_path * M₀ ^ 3 := by ring
    calc |(1 / 2 : ℝ) * frobNorm ((Y - P) + Err) ^ 2 - (1 / 2 : ℝ) * frobNorm (Y - P) ^ 2|
        ≤ (1 / 2 : ℝ) * (E_path ^ 2 * M₀ ^ 4) + (K_y + 10) * E_path * M₀ ^ 3 := by linarith
      _ = (E_path ^ 2 * M₀ / 2 + (K_y + 10) * E_path) * M₀ ^ 3 := by ring
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hSQ_le : |S_diff - Q_diff| ≤ 192 * (C_out * M₀ ^ 3) := by
    dsimp [S_diff, Q_diff]
    simp only [← Finset.sum_sub_distrib]
    calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
              ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁))) -
            ((1 / 2 : ℝ) * frobNorm (Y₂ - linStapledPath Z ℓ η σ) ^ 2 -
              (1 / 2 : ℝ) * frobNorm (Y₁ - linStapledPath Z ℓ η σ) ^ 2))|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            |(((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₂)) -
                (1 / 2 : ℝ) * frobNorm (Y₂ - linStapledPath Z ℓ η σ) ^ 2) -
              (((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₁)) -
                (1 / 2 : ℝ) * frobNorm (Y₁ - linStapledPath Z ℓ η σ) ^ 2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
          exact le_of_eq (congrArg abs (by ring))
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (C_out * M₀ ^ 3) := by
          refine Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ ?_
          have hb1 := hsingle hY₁ hY₁_bdd η σ
          have hb2 := hsingle hY₂ hY₂_bdd η σ
          have h3_nn : 0 ≤ M₀ ^ 3 := pow_nonneg hM₀ 3
          have hsum_b := (abs_sub _ _).trans (add_le_add hb2 hb1)
          exact hsum_b.trans (by nlinarith)
      _ = 192 * (C_out * M₀ ^ 3) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          ring
  calc (|a| / 192) * |S_diff - Q_diff|
      ≤ (|a| / 192) * (192 * (C_out * M₀ ^ 3)) :=
        mul_le_mul_of_nonneg_left hSQ_le (by positivity)
    _ = C_out * |a| * M₀ ^ 3 := by ring

/-- **`FCBM2b` (`faithful_stapledLinkKer_bch_quadratic_wire_weld`):**
    In `stapledLinkKer G F.wilsonPlaq a (expLinkFaithful F 1 X hX) ℓ v₁ / stapledLinkKer ... v₂`,
    both `stapledLinkNorm` and the `192`-path internal dispersion cancel identically, yielding
    `(a / 2) * (‖Y₂ - linStapledAvg X ℓ‖_F² - ‖Y₁ - linStapledAvg X ℓ‖_F²)` up to
    `6000 * |a| * M₀ ^ 3` (`0 ≤ M₀ ≤ 1 / 8`) without `IsSubspaceIrreducible`. -/
theorem faithful_stapledLinkKer_bch_quadratic_wire_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (a : ℝ)
    {X : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ e, X e ∈ F.lieAlg)
    {Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ}
    (hY₁ : Y₁ ∈ F.lieAlg) (hY₂ : Y₂ ∈ F.lieAlg)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (hY₁_bdd : frobNorm Y₁ ≤ M₀) (hY₂_bdd : frobNorm Y₂ ≤ M₀)
    (ℓ : Link4D Nc) :
    let U := expLinkFaithful F 1 X hX
    let v₁ : G := expElemFaithful F Y₁ hY₁
    let v₂ : G := expElemFaithful F Y₂ hY₂
    |Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ v₁ /
          stapledLinkKer G F.wilsonPlaq a U ℓ v₂) -
        (a / 2) * (frobNorm (Y₂ - linStapledAvg X ℓ) ^ 2 -
          frobNorm (Y₁ - linStapledAvg X ℓ) ^ 2)| ≤ 6000 * |a| * M₀ ^ 3 := by
  refine stapledLinkKer_gen_wire_weld_fcbm F a (expLinkFaithful F 1 X hX) X hY₁ hY₂
    hM₀ (c₂ := 2) (K_y := 1) (E_path := 144) (C_out := 6000)
    (by norm_num) (by norm_num) ?_ ?_ hX_bdd (by linarith)
    (by linarith) (by linarith) (by norm_num) (by linarith) ℓ
  · intro e
    simp only [expLinkFaithful, one_smul, rep_expElemFaithful]
    exact (single_exp_linear_approx_fcbm hM₀ hM₀_le (hX_bdd e)).1
  · intro e
    simp only [expLinkFaithful, one_smul, rep_expElemFaithful]
    exact (single_exp_linear_approx_fcbm hM₀ hM₀_le (hX_bdd e)).2

/-- **`FCBM2c` (`faithful_peierls_deficit_floor_outside_expBall`):**
    For every compact group `G`, faithful carrier `F : FaithfulGaugeCarrier G d`, and radius
    `0 < r ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)`, `(d : ℝ) - F.wilsonPlaq`
    is bounded below by a strictly positive constant `δ_p > 0` outside `expBall ... r`, contrasted
    two-sidedly with non-injective representations having non-identity elements of zero deficit. -/
theorem faithful_peierls_deficit_floor_outside_expBall
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)) :
    (∃ δ_p : ℝ, 0 < δ_p ∧
      ∀ g : G, faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F) r →
        δ_p ≤ (d : ℝ) - F.wilsonPlaq g) ∧
    (∀ {d' : ℕ} (R : ContUnitaryRep G d'),
      ¬ Function.Injective R.ρ → ∃ g : G, g ≠ 1 ∧ (d' : ℝ) - charPlaq G R g = 0) := by
  refine ⟨?_, ?_⟩
  · let H := faithfulRange F
    have hCl := isClosed_faithfulRange F
    let S_ext : Set G := { g : G | faithfulOnto F g ∉ expBall H hCl r }
    by_cases hne : S_ext.Nonempty
    · have hisOpen : IsOpen (expBall H hCl r) := isOpen_expBall H hCl hr
      have hisClosed_ext : IsClosed S_ext :=
        hisOpen.isClosed_compl.preimage (continuous_faithfulOnto F)
      have hcont_def : Continuous (fun g : G ↦ (d : ℝ) - F.wilsonPlaq g) :=
        continuous_const.sub F.continuous_wilsonPlaq
      obtain ⟨g₀, hg₀_mem, hg₀_min⟩ :=
        hisClosed_ext.isCompact.exists_isMinOn hne hcont_def.continuousOn
      have hpos : 0 < (d : ℝ) - F.wilsonPlaq g₀ := by
        have hud : (d : ℝ) - F.wilsonPlaq g₀ =
            (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - F.rep.ρ g₀) ^ 2 :=
          unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom F.rep g₀)
        rw [hud]
        have hne_mat : (1 : Matrix (Fin d) (Fin d) ℂ) - F.rep.ρ g₀ ≠ 0 := by
          intro h0
          have hρ1 : F.rep.ρ g₀ = F.rep.ρ 1 := by
            rw [F.rep.ρ_one]; exact (sub_eq_zero.mp h0).symm
          have hg1 : g₀ = 1 := F.faithful hρ1
          have hone_mem : faithfulOnto F g₀ ∈ expBall H hCl r := by
            rw [hg1, map_one]
            exact ⟨0, by simp [lieBall, frobNorm_zero, hr0], expLie_zero H hCl⟩
          exact hg₀_mem hone_mem
        have hfn_pos : 0 < frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - F.rep.ρ g₀) :=
          frobNorm_pos_iff.mpr hne_mat
        positivity
      exact ⟨(d : ℝ) - F.wilsonPlaq g₀, hpos, fun g hg ↦ isMinOn_iff.mp hg₀_min g hg⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun g hg ↦ ?_⟩
      have hmem : g ∈ S_ext := hg
      rw [hne] at hmem
      exact hmem.elim
  · intro d' R hnot_inj
    obtain ⟨g₁, g₂, hρ_eq, hne12⟩ := Function.not_injective_iff.mp hnot_inj
    refine ⟨g₁ * g₂⁻¹, fun h1 ↦ hne12 (mul_inv_eq_one.mp h1), ?_⟩
    have hρ_one : R.ρ (g₁ * g₂⁻¹) = 1 := by
      have h2_unit : R.ρ g₂ * R.ρ g₂⁻¹ = 1 := by
        rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
      rw [R.ρ_mul, hρ_eq, h2_unit]
    unfold charPlaq ContUnitaryRep.char
    rw [hρ_one, Matrix.trace_one]
    simp

/-! ## Section 3 (`FCBM3`): Basis-Free `F.lieAlg` Schur Saddle & Multiplicative Action Sandwich -/

/-- Tree-gauge Lie-algebra embedding (`0` on intra-block spanning-tree links, `Φ` on the `49 |Nc|`
    non-tree links via `nonTreeCellEquiv hNf`). -/
def treeZeroLieEmbed {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Φ : Site4D Nc × CellNonTreeIdx → F.lieAlg) : Link4D Nf → F.lieAlg :=
  extendTreeZero (Φ ∘ (nonTreeCellEquiv hNf).symm)

/-- Basis-free `F.lieAlg`-valued Schur saddle minimizing the combined intra-block plaquette + wire
    quadratic form at coarse Lie-algebra configuration `B : Link4D Nc → F.lieAlg`. -/
def lieSchurSaddle {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (B : Link4D Nc → F.lieAlg) : Site4D Nc × CellNonTreeIdx → F.lieAlg :=
  fun i ↦ ∑ j : Site4D Nc × CellNonTreeIdx,
    ((nonTreeHessMat Nc a)⁻¹ i j * a) •
      ∑ ℓ : Link4D Nc, (stapledAvgMat Nc ℓ j) • B ℓ

/-- Basis-free Frobenius quadratic form summing `quadFormMat M` over all real and imaginary matrix
    entries of `Φ : ι → F.lieAlg`. -/
def matrixQuadForm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {F : FaithfulGaugeCarrier G d} {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (Φ : ι → F.lieAlg) : ℝ :=
  ∑ r : Fin d, ∑ s : Fin d,
    (quadFormMat M (fun i ↦ ((Φ i).1 r s).re) +
      quadFormMat M (fun i ↦ ((Φ i).1 r s).im))

private lemma frobNorm_sq_eq_sum_re_im_fcbm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A ^ 2 = ∑ r : Fin d, ∑ s : Fin d, (((A r s).re) ^ 2 + ((A r s).im) ^ 2) := by
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma shiftSite4D_blockSite4D_cell_fcbm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) (shiftCellSite x ξ ν) (shiftCellParity ξ ν) := by
  funext ρ
  by_cases hρ : ρ = ν
  · subst hρ
    cases hξ : ξ ρ
    · simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, blockSite4D, dblSite4D,
        fineOffset, boolStep]
    · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
          blockSite4D (Nf := Nf) y η ρ =
            ((2 * (y ρ).val + boolStep (η ρ) : ℕ) : ZMod (Nf ρ)) := by
        intro y η
        simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
      simp only [shiftCellSite, shiftCellParity, hξ, Bool.cond_true, Bool.not_true,
        shiftSite4D, Function.update_self]
      rw [hL, hL]
      simp only [Function.update_self, hξ, boolStep, Bool.cond_true, Bool.cond_false]
      let s : ℕ := (x ρ).val + 1
      have hval_add : (x ρ + 1).val = s % Nc ρ := by
        rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
        · have hx10 : (x ρ + 1).val = 0 := by
            have := ZMod.val_lt (x ρ + 1); omega
          rw [hx10, h1, Nat.mod_one]
        · have hgt1 : 1 < Nc ρ := by
            have := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ)); omega
          have : Fact (1 < Nc ρ) := ⟨hgt1⟩
          rw [ZMod.val_add, ZMod.val_one]
      rw [hval_add]
      have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
      have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (x ρ).val + 2 := by
        rw [hNf ρ]
        have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
            2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
        rw [h2, hdiv]; dsimp [s]; ring
      have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
      push_cast at hcast ⊢
      rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
  · cases hξ : ξ ν <;>
      simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, hρ, blockSite4D, dblSite4D,
        fineOffset]

private lemma extendTreeZero_blockSite4D_eq_cellVal_fcbm
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (w : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm) (blockSite4D (Nf := Nf) x ξ, ρ) =
      cellVal w x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · have hnot : (blockSite4D (Nf := Nf) x ξ, ρ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      intro hm
      have ht := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mp hm
      exact Bool.false_ne_true (h.symm.trans ht)
    rw [dite_eq_left h]
    unfold extendTreeZero
    rw [dite_eq_left hnot]
    change w ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, ⟨(ξ, ρ), h⟩))) = _
    rw [Equiv.symm_apply_apply]
  · have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
    have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mpr ht
    rw [dite_eq_right h, extendTreeZero_mem_tree _ hmem]

private lemma condStepSite_blockSite4D_false_fcbm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) (b : Bool) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν b) := by
  cases b
  · simp only [condStepSite, Bool.cond_false]
    have hu : Function.update ζ ν false = ζ := by
      funext ρ; by_cases h : ρ = ν <;> simp [h, hζ]
    rw [hu]
  · simp only [condStepSite, Bool.cond_true]
    rw [shiftSite4D_blockSite4D_cell_fcbm hNf x ζ ν]
    simp [shiftCellSite, shiftCellParity, hζ]

private lemma linFwdTrans_eq_cellFwdTrans_fcbm
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (w : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm))
        (dblSite4D (Nf := Nf) x) η σ =
      cellFwdTrans w x η σ := by
  have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hf1 : fwdMask1 η σ (σ 1) = false := by simp [fwdMask1, hne10]
  have hf2 : fwdMask2 η σ (σ 2) = false := by simp [fwdMask2, fwdMask1, hne21, hne20]
  have hy0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x (fun _ ↦ false) :=
    (blockSite4D_zeroParity x).symm
  have hy1 : condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) x (fwdMask1 η σ) := by
    rw [hy0]; exact condStepSite_blockSite4D_false_fcbm hNf x rfl (η (σ 0))
  have hy2 : condStepSite (blockSite4D (Nf := Nf) x (fwdMask1 η σ)) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) x (fwdMask2 η σ) :=
    condStepSite_blockSite4D_false_fcbm hNf x hf1 (η (σ 1))
  have hy3 : condStepSite (blockSite4D (Nf := Nf) x (fwdMask2 η σ)) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) x (fwdMask3 η σ) :=
    condStepSite_blockSite4D_false_fcbm hNf x hf2 (η (σ 2))
  unfold linFwdTrans cellFwdTrans
  dsimp only
  rw [hy1, hy2, hy3, hy0]
  have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      linCondStep (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm))
          (blockSite4D (Nf := Nf) x ζ) ν b =
        (bif b then cellVal w x ζ ν else 0) := by
    intro ζ ν b
    cases b <;> simp [linCondStep, extendTreeZero_blockSite4D_eq_cellVal_fcbm hNf w]
  rw [hc, hc, hc, hc]

private lemma linStapledAvg_eq_cellStapledAvg_fcbm
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (w : Site4D Nc × CellNonTreeIdx → ℝ) (ℓ : Link4D Nc) :
    linStapledAvg (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm)) ℓ =
      cellStapledAvg w ℓ := by
  unfold linStapledAvg cellStapledAvg
  rw [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hηf : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  unfold linStapledPath cellStapledPath linLongTwoStep
  rw [linFwdTrans_eq_cellFwdTrans_fcbm hNf w ℓ.1 η σ,
    linFwdTrans_eq_cellFwdTrans_fcbm hNf w (shiftSite4D ℓ.1 ℓ.2) η σ,
    shiftSite4D_blockSite4D_cell_fcbm hNf ℓ.1 η ℓ.2]
  simp only [shiftCellSite, shiftCellParity, hηf, Bool.cond_false, Bool.not_false,
    extendTreeZero_blockSite4D_eq_cellVal_fcbm hNf w]

private lemma scalar_fine_jointQuad_eq_fcbm
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    (w : Site4D Nc × CellNonTreeIdx → ℝ) (b : Link4D Nc → ℝ) :
    (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm)) p‖ ^ 2) +
        a * (∑ ℓ : Link4D Nc,
          (b ℓ - linStapledAvg (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm)) ℓ) ^ 2) =
      jointIntraBlockQuad Nc a w b := by
  have hP : (∑ p : Plaquette4D Nf,
        ‖linPlaqCurl (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm)) p‖ ^ 2) =
      ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl w x ξ pq.1.1 pq.1.2) ^ 2 := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv hNf), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦
      Finset.sum_congr rfl fun pq _ ↦ ?_
    change ‖linPlaqCurl (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm))
        (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2 = _
    unfold linPlaqCurl cellPlaqCurl
    dsimp only
    rw [shiftSite4D_blockSite4D_cell_fcbm hNf x ξ pq.1.1,
      shiftSite4D_blockSite4D_cell_fcbm hNf x ξ pq.1.2,
      extendTreeZero_blockSite4D_eq_cellVal_fcbm hNf w,
      extendTreeZero_blockSite4D_eq_cellVal_fcbm hNf w,
      extendTreeZero_blockSite4D_eq_cellVal_fcbm hNf w,
      extendTreeZero_blockSite4D_eq_cellVal_fcbm hNf w,
      Real.norm_eq_abs, sq_abs]
  have hW : (∑ ℓ : Link4D Nc,
        (b ℓ - linStapledAvg (extendTreeZero (w ∘ (nonTreeCellEquiv hNf).symm)) ℓ) ^ 2) =
      ∑ ℓ : Link4D Nc, (b ℓ - cellStapledAvg w ℓ) ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [linStapledAvg_eq_cellStapledAvg_fcbm hNf w ℓ]
  unfold jointIntraBlockQuad
  rw [hP, hW]

private lemma coe_lieAlg_sum_fcbm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ι : Type*} (s : Finset ι) (f : ι → F.lieAlg) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 :=
  map_sum F.lieAlg.subtype f s

private lemma lieSchurSaddle_re_im_eq_fcbm
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (B : Link4D Nc → F.lieAlg) (i : Site4D Nc × CellNonTreeIdx) (r s : Fin d) :
    ((lieSchurSaddle F Nc a B i).1 r s).re =
        schurSaddle Nc a (fun ℓ ↦ ((B ℓ).1 r s).re) i ∧
      ((lieSchurSaddle F Nc a B i).1 r s).im =
        schurSaddle Nc a (fun ℓ ↦ ((B ℓ).1 r s).im) i := by
  unfold lieSchurSaddle schurSaddle
  generalize (nonTreeHessMat Nc a)⁻¹ = H_inv
  have hL : (∑ j : Site4D Nc × CellNonTreeIdx,
      (H_inv i j * a) • ∑ ℓ : Link4D Nc, (stapledAvgMat Nc ℓ j) • B ℓ).1 =
      ∑ j : Site4D Nc × CellNonTreeIdx,
        (H_inv i j * a) • ∑ ℓ : Link4D Nc, (stapledAvgMat Nc ℓ j) • (B ℓ).1 := by
    rw [coe_lieAlg_sum_fcbm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (H_inv i j * a) • (∑ ℓ, stapledAvgMat Nc ℓ j • B ℓ).1 = _
    rw [coe_lieAlg_sum_fcbm]
    rfl
  rw [hL]
  have hR_re : (a • H_inv.mulVec ((stapledAvgMat Nc)ᵀ.mulVec fun ℓ ↦ ((B ℓ).1 r s).re)) i =
      a * ∑ j, H_inv i j * ∑ ℓ, stapledAvgMat Nc ℓ j * ((B ℓ).1 r s).re := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hR_im : (a • H_inv.mulVec ((stapledAvgMat Nc)ᵀ.mulVec fun ℓ ↦ ((B ℓ).1 r s).im)) i =
      a * ∑ j, H_inv i j * ∑ ℓ, stapledAvgMat Nc ℓ j * ((B ℓ).1 r s).im := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hR_re, hR_im]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum,
    Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring,
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring⟩

/-- **`FCBM3a` (`lieSchurSaddle_frobNorm_and_square_completion`):**
    Proves `frobNorm (lieSchurSaddle F Nc a B i).1 ≤ sharpSchurSaddleSupConst a * r_c` (with zero
    dimension factor `d` or `dim G`), exact basis-free square completion on `Link4D Nf`, and sharp
    `[sharpNonTreeCoercivityConst a, sharpNonTreeUpperConst a]` coercivity/upper bounds on
    `matrixQuadForm`. -/
theorem lieSchurSaddle_frobNorm_and_square_completion
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a r_c : ℝ} (ha : 0 < a) (hrc : 0 ≤ r_c)
    {B : Link4D Nc → F.lieAlg} (hB : ∀ ℓ : Link4D Nc, frobNorm (B ℓ).1 ≤ r_c) :
    (∀ i : Site4D Nc × CellNonTreeIdx,
      frobNorm (lieSchurSaddle F Nc a B i).1 ≤ sharpSchurSaddleSupConst a * r_c) ∧
    (∀ φ : Site4D Nc × CellNonTreeIdx → F.lieAlg,
      let Z := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a B + φ)
      (∑ p : Plaquette4D Nf, frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2) +
          a * (∑ ℓ : Link4D Nc, frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2) =
        matrixQuadForm (nonTreeHessMat Nc a) φ + matrixQuadForm (schurCoarseMat Nc a) B) ∧
    (∀ φ : Site4D Nc × CellNonTreeIdx → F.lieAlg,
      sharpNonTreeCoercivityConst a * (∑ i, frobNorm (φ i).1 ^ 2) ≤
          matrixQuadForm (nonTreeHessMat Nc a) φ ∧
        matrixQuadForm (nonTreeHessMat Nc a) φ ≤
          sharpNonTreeUpperConst a * (∑ i, frobNorm (φ i).1 ^ 2)) ∧
    (0 ≤ matrixQuadForm (schurCoarseMat Nc a) B ∧
      matrixQuadForm (schurCoarseMat Nc a) B ≤ a * (∑ ℓ, frobNorm (B ℓ).1 ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    let K_op : Link4D Nc → ℝ := fun ℓ ↦
      a * ∑ j : Site4D Nc × CellNonTreeIdx, (nonTreeHessMat Nc a)⁻¹ i j * stapledAvgMat Nc ℓ j
    have hexpr : (lieSchurSaddle F Nc a B i).1 =
        ∑ ℓ : Link4D Nc, (K_op ℓ) • (B ℓ).1 := by
      unfold lieSchurSaddle
      dsimp only [K_op]
      generalize (nonTreeHessMat Nc a)⁻¹ = H_inv
      rw [coe_lieAlg_sum_fcbm]
      have h1 : ∀ j : Site4D Nc × CellNonTreeIdx,
          ((H_inv i j * a) • ∑ ℓ : Link4D Nc, stapledAvgMat Nc ℓ j • B ℓ).1 =
            (H_inv i j * a) • ∑ ℓ : Link4D Nc, stapledAvgMat Nc ℓ j • (B ℓ).1 := fun j ↦ by
        change (H_inv i j * a) • (∑ ℓ, stapledAvgMat Nc ℓ j • B ℓ).1 = _
        rw [coe_lieAlg_sum_fcbm]; rfl
      simp_rw [h1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    let B_sgn : Link4D Nc → ℝ := fun ℓ ↦ if 0 ≤ K_op ℓ then 1 else -1
    have hBsgn_bd : ∀ ℓ : Link4D Nc, |B_sgn ℓ| ≤ 1 := fun ℓ ↦ by
      dsimp [B_sgn]; split_ifs <;> norm_num
    have hsgn_eq : schurSaddle Nc a B_sgn i = ∑ ℓ : Link4D Nc, |K_op ℓ| := by
      unfold schurSaddle
      rw [Pi.smul_apply, smul_eq_mul]
      change a * (∑ j, (nonTreeHessMat Nc a)⁻¹ i j *
        ∑ ℓ, stapledAvgMat Nc ℓ j * B_sgn ℓ) = _
      have hswap : a * (∑ j, (nonTreeHessMat Nc a)⁻¹ i j *
          ∑ ℓ, stapledAvgMat Nc ℓ j * B_sgn ℓ) =
          ∑ ℓ : Link4D Nc, K_op ℓ * B_sgn ℓ := by
        dsimp [K_op]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp [B_sgn]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
    have hsum_K : (∑ ℓ : Link4D Nc, |K_op ℓ|) ≤ sharpSchurSaddleSupConst a := by
      have h1 := schurSaddle_sharp_sup_le (Nc := Nc) ha zero_le_one hBsgn_bd i
      rw [hsgn_eq, mul_one,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
      exact h1
    rw [hexpr]
    calc frobNorm (∑ ℓ : Link4D Nc, (K_op ℓ) • (B ℓ).1)
        ≤ ∑ ℓ : Link4D Nc, frobNorm ((K_op ℓ) • (B ℓ).1) := frobNorm_sum_le _ _
      _ = ∑ ℓ : Link4D Nc, |K_op ℓ| * frobNorm (B ℓ).1 :=
          Finset.sum_congr rfl fun ℓ _ ↦ frobNorm_smul _ _
      _ ≤ ∑ ℓ : Link4D Nc, |K_op ℓ| * r_c :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hB ℓ) (abs_nonneg _)
      _ = (∑ ℓ : Link4D Nc, |K_op ℓ|) * r_c := (Finset.sum_mul _ _ _).symm
      _ ≤ sharpSchurSaddleSupConst a * r_c := mul_le_mul_of_nonneg_right hsum_K hrc
  · intro φ Z
    have htz_entry : ∀ (e : Link4D Nf) (r s : Fin d),
        ((Z e).1 r s).re =
          extendTreeZero (((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re)) ∘
            (nonTreeCellEquiv hNf).symm) e ∧
        ((Z e).1 r s).im =
          extendTreeZero (((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im)) ∘
            (nonTreeCellEquiv hNf).symm) e := by
      intro e r s
      dsimp [Z, treeZeroLieEmbed]
      unfold extendTreeZero
      split_ifs <;> simp
    have hcurv_entry : ∀ (p : Plaquette4D Nf) (r s : Fin d),
        let w_re := fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re
        let w_im := fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im
        (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2 r s).re =
          linPlaqCurl (extendTreeZero (w_re ∘ (nonTreeCellEquiv hNf).symm)) p ∧
        (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2 r s).im =
          linPlaqCurl (extendTreeZero (w_im ∘ (nonTreeCellEquiv hNf).symm)) p := by
      intro p r s
      unfold linCurv4D linPlaqCurl
      simp only [Matrix.sub_apply, Matrix.add_apply, Complex.sub_re, Complex.add_re,
        Complex.sub_im, Complex.add_im, (htz_entry _ r s).1, (htz_entry _ r s).2]
      exact ⟨trivial, trivial⟩
    have havg_entry : ∀ (ℓ : Link4D Nc) (r s : Fin d),
        let w_re := fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re
        let w_im := fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im
        (linStapledAvg (fun e ↦ (Z e).1) ℓ r s).re =
          linStapledAvg (extendTreeZero (w_re ∘ (nonTreeCellEquiv hNf).symm)) ℓ ∧
        (linStapledAvg (fun e ↦ (Z e).1) ℓ r s).im =
          linStapledAvg (extendTreeZero (w_im ∘ (nonTreeCellEquiv hNf).symm)) ℓ := by
      intro ℓ r s
      have hcond_e : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
          (linCondStep (fun e ↦ (Z e).1) y ν b r s).re =
            linCondStep (extendTreeZero
              ((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re) ∘
                (nonTreeCellEquiv hNf).symm)) y ν b ∧
          (linCondStep (fun e ↦ (Z e).1) y ν b r s).im =
            linCondStep (extendTreeZero
              ((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im) ∘
                (nonTreeCellEquiv hNf).symm)) y ν b := by
        intro y ν b
        cases b <;> simp [linCondStep, (htz_entry _ r s).1, (htz_entry _ r s).2]
      unfold linStapledAvg linStapledPath linFwdTrans linLongTwoStep
      dsimp only
      simp only [Matrix.smul_apply, Complex.real_smul, Matrix.sum_apply, Matrix.sub_apply,
        Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.re_sum, Complex.im_sum,
        Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
        (hcond_e _ _ _).1, (hcond_e _ _ _).2, (htz_entry _ r s).1, (htz_entry _ r s).2]
      exact ⟨trivial, trivial⟩
    have hplaq_sum :
        (∑ p : Plaquette4D Nf, frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2) =
        ∑ r : Fin d, ∑ s : Fin d,
          ((∑ p : Plaquette4D Nf,
              ‖linPlaqCurl (extendTreeZero
                ((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re) ∘
                  (nonTreeCellEquiv hNf).symm)) p‖ ^ 2) +
            (∑ p : Plaquette4D Nf,
              ‖linPlaqCurl (extendTreeZero
                ((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im) ∘
                  (nonTreeCellEquiv hNf).symm)) p‖ ^ 2)) := by
      simp_rw [frobNorm_sq_eq_sum_re_im_fcbm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(hcurv_entry p r s).1, (hcurv_entry p r s).2, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hwire_sum :
        (∑ ℓ : Link4D Nc, frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2) =
        ∑ r : Fin d, ∑ s : Fin d,
          ((∑ ℓ : Link4D Nc, (((B ℓ).1 r s).re -
              linStapledAvg (extendTreeZero
                ((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re) ∘
                  (nonTreeCellEquiv hNf).symm)) ℓ) ^ 2) +
            (∑ ℓ : Link4D Nc, (((B ℓ).1 r s).im -
              linStapledAvg (extendTreeZero
                ((fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im) ∘
                  (nonTreeCellEquiv hNf).symm)) ℓ) ^ 2)) := by
      simp_rw [frobNorm_sq_eq_sum_re_im_fcbm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im,
        (havg_entry ℓ r s).1, (havg_entry ℓ r s).2]
    rw [hplaq_sum, hwire_sum, Finset.mul_sum]
    unfold matrixQuadForm
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let b_re : Link4D Nc → ℝ := fun ℓ ↦ ((B ℓ).1 r s).re
    let b_im : Link4D Nc → ℝ := fun ℓ ↦ ((B ℓ).1 r s).im
    let w_re : Site4D Nc × CellNonTreeIdx → ℝ :=
      fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).re
    let w_im : Site4D Nc × CellNonTreeIdx → ℝ :=
      fun i ↦ ((lieSchurSaddle F Nc a B i + φ i).1 r s).im
    have hw_re_sub : w_re - schurSaddle Nc a b_re = fun i ↦ ((φ i).1 r s).re := by
      funext i
      change (((lieSchurSaddle F Nc a B i).1 r s).re + ((φ i).1 r s).re) -
        schurSaddle Nc a b_re i = ((φ i).1 r s).re
      rw [(lieSchurSaddle_re_im_eq_fcbm F a B i r s).1]
      ring
    have hw_im_sub : w_im - schurSaddle Nc a b_im = fun i ↦ ((φ i).1 r s).im := by
      funext i
      change (((lieSchurSaddle F Nc a B i).1 r s).im + ((φ i).1 r s).im) -
        schurSaddle Nc a b_im i = ((φ i).1 r s).im
      rw [(lieSchurSaddle_re_im_eq_fcbm F a B i r s).2]
      ring
    have hsq_re := (jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha).2.1 w_re b_re
    have hsq_im := (jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha).2.1 w_im b_im
    rw [hw_re_sub] at hsq_re
    rw [hw_im_sub] at hsq_im
    have hf_re := scalar_fine_jointQuad_eq_fcbm hNf a w_re b_re
    have hf_im := scalar_fine_jointQuad_eq_fcbm hNf a w_im b_im
    linarith
  · intro φ
    have hsum_φ : (∑ i : Site4D Nc × CellNonTreeIdx, frobNorm (φ i).1 ^ 2) =
        ∑ r : Fin d, ∑ s : Fin d,
          ((∑ i, (((φ i).1 r s).re) ^ 2) + (∑ i, (((φ i).1 r s).im) ^ 2)) := by
      simp_rw [frobNorm_sq_eq_sum_re_im_fcbm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_add_distrib
    rw [hsum_φ, Finset.mul_sum, Finset.mul_sum]
    unfold matrixQuadForm
    refine ⟨Finset.sum_le_sum fun r _ ↦ ?_, Finset.sum_le_sum fun r _ ↦ ?_⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hlo_re := quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha (fun i ↦ ((φ i).1 r s).re)
      have hlo_im := quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha (fun i ↦ ((φ i).1 r s).im)
      linarith
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hhi_re := quadFormMat_nonTreeHessMat_le_sharpUpper ha.le (fun i ↦ ((φ i).1 r s).re)
      have hhi_im := quadFormMat_nonTreeHessMat_le_sharpUpper ha.le (fun i ↦ ((φ i).1 r s).im)
      linarith
  · have hsum_B : (∑ ℓ : Link4D Nc, frobNorm (B ℓ).1 ^ 2) =
        ∑ r : Fin d, ∑ s : Fin d,
          ((∑ ℓ, (((B ℓ).1 r s).re) ^ 2) + (∑ ℓ, (((B ℓ).1 r s).im) ^ 2)) := by
      simp_rw [frobNorm_sq_eq_sum_re_im_fcbm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_add_distrib
    unfold matrixQuadForm
    refine ⟨Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ add_nonneg
      ((jointIntraBlockQuad_complete_square_and_min ha).2.2.1 _).1
      ((jointIntraBlockQuad_complete_square_and_min ha).2.2.1 _).1, ?_⟩
    rw [hsum_B, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hub_re := ((jointIntraBlockQuad_complete_square_and_min ha).2.2.1
      (fun ℓ ↦ ((B ℓ).1 r s).re)).2
    have hub_im := ((jointIntraBlockQuad_complete_square_and_min ha).2.2.1
      (fun ℓ ↦ ((B ℓ).1 r s).im)).2
    linarith

private lemma one_le_sharpSchurSaddleSupConst_fcbm {a : ℝ} (ha : 0 < a) :
    1 ≤ sharpSchurSaddleSupConst a := by
  have hc_pos : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  have hc_le : sharpNonTreeCoercivityConst a ≤ a / 64 := min_le_right _ _
  have h1 : (7840 * 64 : ℝ) ≤ 7840 * a / sharpNonTreeCoercivityConst a := by
    rw [le_div_iff₀ hc_pos]; linarith
  have ht_pos : 0 < sharpNonTreeCTRate a / 4 := div_pos (sharpNonTreeCTRate_pos ha) (by norm_num)
  have hexp_lt1 : Real.exp (-(sharpNonTreeCTRate a / 4)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(sharpNonTreeCTRate a / 4)) := Real.exp_pos _
  have hden_pos : 0 < 1 - Real.exp (-(sharpNonTreeCTRate a / 4)) := by linarith
  have hden_le1 : 1 - Real.exp (-(sharpNonTreeCTRate a / 4)) ≤ 1 := by linarith
  have hbase_ge2 : (2 : ℝ) ≤ 2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4))) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hp4_ge1 : (1 : ℝ) ≤ (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4 := by
    calc (1 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hbase_ge2 4
  unfold sharpSchurSaddleSupConst
  calc (1 : ℝ) ≤ (7840 * 64 : ℝ) * 1 := by norm_num
    _ ≤ (7840 * a / sharpNonTreeCoercivityConst a) *
          (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4 :=
        mul_le_mul h1 hp4_ge1 zero_le_one (div_nonneg (by linarith) hc_pos.le)

private lemma treeZeroLieEmbed_add_fcbm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Φ₁ Φ₂ : Site4D Nc × CellNonTreeIdx → F.lieAlg) (e : Link4D Nf) :
    (treeZeroLieEmbed F hNf (Φ₁ + Φ₂) e).1 =
      (treeZeroLieEmbed F hNf Φ₁ e).1 + (treeZeroLieEmbed F hNf Φ₂ e).1 := by
  unfold treeZeroLieEmbed extendTreeZero
  split_ifs <;> simp

private lemma treeZeroLieEmbed_frobNorm_le_fcbm
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Φ : Site4D Nc × CellNonTreeIdx → F.lieAlg) {M : ℝ} (hM : 0 ≤ M)
    (hΦ : ∀ i, frobNorm (Φ i).1 ≤ M) (e : Link4D Nf) :
    frobNorm (treeZeroLieEmbed F hNf Φ e).1 ≤ M := by
  by_cases hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · unfold treeZeroLieEmbed
    rw [extendTreeZero_mem_tree _ hmem]
    simp [frobNorm_zero, hM]
  · unfold treeZeroLieEmbed extendTreeZero
    rw [dite_eq_left hmem]
    exact hΦ _

lemma linStapledAvg_mem_lieAlg_fcbm
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (Z : Link4D Nf → F.lieAlg) (ℓ : Link4D Nc) :
    linStapledAvg (fun e ↦ (Z e).1) ℓ ∈ F.lieAlg := by
  have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (fun e ↦ (Z e).1) y ν b ∈ F.lieAlg := fun y ν b ↦ by
    cases b
    · exact F.lieAlg.zero_mem
    · exact (Z (y, ν)).2
  have hfwd : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (fun e ↦ (Z e).1) y η σ ∈ F.lieAlg := fun y η σ ↦
    F.lieAlg.add_mem (F.lieAlg.add_mem (F.lieAlg.add_mem
      (hcond _ _ _) (hcond _ _ _)) (hcond _ _ _)) (hcond _ _ _)
  unfold linStapledAvg
  refine F.lieAlg.smul_mem _ (F.lieAlg.sum_mem fun η _ ↦ F.lieAlg.sum_mem fun σ _ ↦ ?_)
  unfold linStapledPath linLongTwoStep
  exact F.lieAlg.sub_mem
    (F.lieAlg.add_mem (hfwd _ _ _) (F.lieAlg.add_mem (Z _).2 (Z _).2))
    (hfwd _ _ _)

/-- **`FCBM3b` (`multiplicative_saddle_action_cubic_sandwich`):**
    Under multiplicative non-tree fluctuation coordinates
    `U e := expElemFaithful F (X_sad e).1 (X_sad e).2 * expElemFaithful F (Y e).1 (Y e).2`
    (`M_tot := sharpSchurSaddleSupConst a * r_c + r_fluct ≤ 1 / 80`, `0 < a`), the sum of fine
    plaquette deficits plus stapled wire log-ratios between `v_avg ℓ` and `v ℓ = exp(B ℓ)` equals
    `(1 / 2) * matrixQuadForm (schurCoarseMat Nc a) B +
    (1 / 2) * matrixQuadForm (nonTreeHessMat Nc a) φ`
    up to `(15360 + 120000 * a) * |Site4D Nc| * M_tot ^ 3`. -/
theorem multiplicative_saddle_action_cubic_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a r_c r_fluct : ℝ} (ha : 0 < a) (hrc : 0 ≤ r_c) (hrf : 0 ≤ r_fluct)
    {B : Link4D Nc → F.lieAlg} (hB : ∀ ℓ : Link4D Nc, frobNorm (B ℓ).1 ≤ r_c)
    {φ : Site4D Nc × CellNonTreeIdx → F.lieAlg}
    (hφ : ∀ i : Site4D Nc × CellNonTreeIdx, frobNorm (φ i).1 ≤ r_fluct)
    (hM_tot : sharpSchurSaddleSupConst a * r_c + r_fluct ≤ 1 / 80) :
    let X_sad := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a B)
    let Y := treeZeroLieEmbed F hNf φ
    let Z := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a B + φ)
    let U : Link4D Nf → G := fun e ↦
      expElemFaithful F (X_sad e).1 (X_sad e).2 * expElemFaithful F (Y e).1 (Y e).2
    let v : Link4D Nc → G := fun ℓ ↦ expElemFaithful F (B ℓ).1 (B ℓ).2
    let v_avg : Link4D Nc → G := fun ℓ ↦
      expElemFaithful F (linStapledAvg (fun e ↦ (Z e).1) ℓ)
        (linStapledAvg_mem_lieAlg_fcbm F Z ℓ)
    let M_tot := sharpSchurSaddleSupConst a * r_c + r_fluct
    |((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) +
        ∑ ℓ : Link4D Nc,
          Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (v_avg ℓ) /
            stapledLinkKer G F.wilsonPlaq a U ℓ (v ℓ))) -
      ((1 / 2 : ℝ) * matrixQuadForm (schurCoarseMat Nc a) B +
        (1 / 2 : ℝ) * matrixQuadForm (nonTreeHessMat Nc a) φ)| ≤
      (15360 + 120000 * a) * (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3 := by
  intro X_sad Y Z U v v_avg M_tot
  obtain ⟨hsad_bd, hsq_comp, _, _⟩ :=
    lieSchurSaddle_frobNorm_and_square_completion F hNf ha hrc hB
  set M_s : ℝ := sharpSchurSaddleSupConst a * r_c
  have hMs_nn : 0 ≤ M_s :=
    mul_nonneg (zero_le_one.trans (one_le_sharpSchurSaddleSupConst_fcbm ha)) hrc
  have hMtot_nn : 0 ≤ M_tot := add_nonneg hMs_nn hrf
  have hZ_sum : ∀ e : Link4D Nf, (Z e).1 = (X_sad e).1 + (Y e).1 := fun e ↦
    treeZeroLieEmbed_add_fcbm F hNf (lieSchurSaddle F Nc a B) φ e
  have hXs_bd : ∀ e : Link4D Nf, frobNorm (X_sad e).1 ≤ M_s := fun e ↦
    treeZeroLieEmbed_frobNorm_le_fcbm F hNf (lieSchurSaddle F Nc a B) hMs_nn hsad_bd e
  have hY_bd : ∀ e : Link4D Nf, frobNorm (Y e).1 ≤ r_fluct := fun e ↦
    treeZeroLieEmbed_frobNorm_le_fcbm F hNf φ hrf hφ e
  have hZ_bd : ∀ e : Link4D Nf, frobNorm (Z e).1 ≤ M_tot := fun e ↦ by
    rw [hZ_sum e]
    exact (frobNorm_add_le _ _).trans (add_le_add (hXs_bd e) (hY_bd e))
  have hU_lin : ∀ e : Link4D Nf,
      frobNorm (F.rep.ρ (U e) - 1 - (Z e).1) ≤ 2 * M_tot ^ 2 ∧
        frobNorm (F.rep.ρ (U e) - 1) ≤ 2 * M_tot := by
    intro e
    obtain ⟨he1, hr1⟩ := single_exp_linear_approx_fcbm hMs_nn (by linarith) (hXs_bd e)
    obtain ⟨he2, hr2⟩ := single_exp_linear_approx_fcbm hrf (by linarith) (hY_bd e)
    let u1 := repToUnitaryHom F.rep (expElemFaithful F (X_sad e).1 (X_sad e).2)
    let u2 := repToUnitaryHom F.rep (expElemFaithful F (Y e).1 (Y e).2)
    have hu1 : u1.1 = NormedSpace.exp (X_sad e).1 := rep_expElemFaithful F _ _
    have hu2 : u2.1 = NormedSpace.exp (Y e).1 := rep_expElemFaithful F _ _
    rw [← hu1] at he1 hr1
    rw [← hu2] at he2 hr2
    obtain ⟨hem, hrm⟩ := unitary_mul_lin_fcbm u1 u2 (X_sad e).1 (Y e).1
      (by positivity) he1 he2 hr1 hr2 (hY_bd e)
    have hU_eq : F.rep.ρ (U e) = (u1 * u2).1 := by
      change F.rep.ρ (expElemFaithful F (X_sad e).1 (X_sad e).2 *
        expElemFaithful F (Y e).1 (Y e).2) = _
      rw [F.rep.ρ_mul]; rfl
    have hMtot_eq : M_tot = M_s + r_fluct := rfl
    rw [hU_eq, hZ_sum e, hMtot_eq]
    refine ⟨hem.trans ?_, hrm.trans (by linarith)⟩
    nlinarith [hMs_nn, hrf]
  -- Bound each fine plaquette deficit against `(1/2) frobNorm (linCurv4D Z)^2` (`≤ 80 * M_tot^3`).
  have hplaq_pt : ∀ p : Plaquette4D Nf,
      |((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) -
          (1 / 2 : ℝ) * frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2| ≤
        80 * M_tot ^ 3 := by
    rintro ⟨x, pq⟩
    rw [faithful_plaq_defect_eq_half_twoStep_diff_sq]
    set μ := pq.1.1
    set ν := pq.1.2
    obtain ⟨he12, _⟩ := unitary_mul_lin_fcbm
      (repToUnitaryHom F.rep (U (x, μ)))
      (repToUnitaryHom F.rep (U (shiftSite4D x μ, ν)))
      (Z (x, μ)).1 (Z (shiftSite4D x μ, ν)).1
      (by positivity) (hU_lin _).1 (hU_lin _).1 (hU_lin _).2 (hU_lin _).2 (hZ_bd _)
    obtain ⟨he43, _⟩ := unitary_mul_lin_fcbm
      (repToUnitaryHom F.rep (U (x, ν)))
      (repToUnitaryHom F.rep (U (shiftSite4D x ν, μ)))
      (Z (x, ν)).1 (Z (shiftSite4D x ν, μ)).1
      (by positivity) (hU_lin _).1 (hU_lin _).1 (hU_lin _).2 (hU_lin _).2 (hZ_bd _)
    set D := (F.rep.ρ (U (x, μ)) * F.rep.ρ (U (shiftSite4D x μ, ν))) -
      (F.rep.ρ (U (x, ν)) * F.rep.ρ (U (shiftSite4D x ν, μ)))
    set L_p := linCurv4D (fun e ↦ (Z e).1) x μ ν
    set Err := D - L_p
    have hErr_eq : Err =
        ((repToUnitaryHom F.rep (U (x, μ)) * repToUnitaryHom F.rep (U (shiftSite4D x μ, ν))).1 -
          1 - ((Z (x, μ)).1 + (Z (shiftSite4D x μ, ν)).1)) -
        ((repToUnitaryHom F.rep (U (x, ν)) * repToUnitaryHom F.rep (U (shiftSite4D x ν, μ))).1 -
          1 - ((Z (x, ν)).1 + (Z (shiftSite4D x ν, μ)).1)) := by
      dsimp [Err, D, L_p]; unfold linCurv4D
      change (F.rep.ρ (U (x, μ)) * F.rep.ρ (U (shiftSite4D x μ, ν)) -
          F.rep.ρ (U (x, ν)) * F.rep.ρ (U (shiftSite4D x ν, μ))) - _ =
        (F.rep.ρ (U (x, μ)) * F.rep.ρ (U (shiftSite4D x μ, ν)) - 1 - _) -
          (F.rep.ρ (U (x, ν)) * F.rep.ρ (U (shiftSite4D x ν, μ)) - 1 - _)
      abel
    have hErr_le : frobNorm Err ≤ 12 * M_tot ^ 2 := by
      rw [hErr_eq]
      refine (frobNorm_sub_le _ _).trans ?_
      nlinarith [he12, he43]
    have hLp_le : frobNorm L_p ≤ 4 * M_tot := by
      dsimp [L_p]; unfold linCurv4D
      have t1 := frobNorm_sub_le
        ((Z (x, μ)).1 + (Z (shiftSite4D x μ, ν)).1 - (Z (shiftSite4D x ν, μ)).1) (Z (x, ν)).1
      have t2 := frobNorm_sub_le ((Z (x, μ)).1 + (Z (shiftSite4D x μ, ν)).1)
        (Z (shiftSite4D x ν, μ)).1
      have t3 := frobNorm_add_le (Z (x, μ)).1 (Z (shiftSite4D x μ, ν)).1
      linarith [hZ_bd (x, μ), hZ_bd (shiftSite4D x μ, ν),
        hZ_bd (shiftSite4D x ν, μ), hZ_bd (x, ν)]
    have hdiff : |(1 / 2 : ℝ) * frobNorm D ^ 2 - (1 / 2 : ℝ) * frobNorm L_p ^ 2| ≤
        frobNorm L_p * frobNorm Err + (1 / 2 : ℝ) * frobNorm Err ^ 2 :=
      half_frobNorm_sq_sub_le_fcbm D L_p
    have hsq_err : frobNorm Err ^ 2 ≤ 144 * M_tot ^ 4 := by
      calc frobNorm Err ^ 2 ≤ (12 * M_tot ^ 2) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) hErr_le 2
        _ = 144 * M_tot ^ 4 := by ring
    have hm43 : M_tot ^ 4 ≤ (1 / 80 : ℝ) * M_tot ^ 3 := by
      calc M_tot ^ 4 = M_tot * M_tot ^ 3 := by ring
        _ ≤ (1 / 80 : ℝ) * M_tot ^ 3 := mul_le_mul_of_nonneg_right hM_tot (by positivity)
    have hprod_lp : frobNorm L_p * frobNorm Err ≤ 48 * M_tot ^ 3 := by
      calc frobNorm L_p * frobNorm Err ≤ (4 * M_tot) * (12 * M_tot ^ 2) :=
            mul_le_mul hLp_le hErr_le (frobNorm_nonneg _) (by positivity)
        _ = 48 * M_tot ^ 3 := by ring
    nlinarith [pow_nonneg hMtot_nn 3]
  -- Bound each coarse wire log-ratio against `(a/2) frobNorm (B ℓ - linStapledAvg Z ℓ)^2`.
  have hwire_pt : ∀ ℓ : Link4D Nc,
      |Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (v_avg ℓ) /
          stapledLinkKer G F.wilsonPlaq a U ℓ (v ℓ)) -
        (a / 2 : ℝ) * frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2| ≤
        30000 * a * M_tot ^ 3 := by
    intro ℓ
    have havg_bd : frobNorm (linStapledAvg (fun e ↦ (Z e).1) ℓ) ≤ 10 * M_tot := by
      unfold linStapledAvg
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      calc (1 / 192 : ℝ) *
            frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              linStapledPath (fun e ↦ (Z e).1) ℓ η σ)
          ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              frobNorm (linStapledPath (fun e ↦ (Z e).1) ℓ η σ) :=
            mul_le_mul_of_nonneg_left
              ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ frobNorm_sum_le _ _))
              (by norm_num)
        _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 * M_tot) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
                (stapledPath_gen_lin_fcbm F U (fun e ↦ (Z e).1) hMtot_nn (by norm_num)
                  (fun e ↦ (hU_lin e).1) (fun e ↦ (hU_lin e).2) hZ_bd ℓ η σ).2.2)
              (by norm_num)
        _ = 10 * M_tot := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
              nsmul_eq_mul]
            ring
    have hrc_le_M : r_c ≤ 10 * M_tot := by
      have h1 := one_le_sharpSchurSaddleSupConst_fcbm ha
      have hrc_Ms : r_c ≤ M_s := by dsimp [M_s]; nlinarith
      dsimp [M_tot]; linarith
    have hw := stapledLinkKer_gen_wire_weld_fcbm F a U (fun e ↦ (Z e).1)
      (linStapledAvg_mem_lieAlg_fcbm F Z ℓ) (B ℓ).2
      hMtot_nn (c₂ := 2) (K_y := 10) (E_path := 342) (C_out := 30000)
      (by norm_num) (by norm_num)
      (fun e ↦ (hU_lin e).1) (fun e ↦ (hU_lin e).2) hZ_bd
      (by linarith) havg_bd ((hB ℓ).trans hrc_le_M) (by norm_num) (by linarith) ℓ
    simpa [sub_self, frobNorm_zero, abs_of_pos ha] using hw
  -- Cardinalities: `|Plaquette4D Nf| = 96 * |Site4D Nc|` and `|Link4D Nc| = 4 * |Site4D Nc|`.
  have hcard_plaq : (Fintype.card (Plaquette4D Nf) : ℝ) =
      96 * (Fintype.card (Site4D Nc) : ℝ) := by
    have hsite : Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
      have heq := Fintype.card_congr (blockSiteEquiv hNf)
      have hb4 : Fintype.card (Fin 4 → Bool) = 16 := by decide
      rw [Fintype.card_prod, hb4, mul_comm] at heq
      exact heq.symm
    have hp6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    have hprod : Fintype.card (Plaquette4D Nf) = 96 * Fintype.card (Site4D Nc) := by
      rw [Fintype.card_prod, hsite, hp6]; ring
    exact_mod_cast hprod
  have hcard_link : (Fintype.card (Link4D Nc) : ℝ) = 4 * (Fintype.card (Site4D Nc) : ℝ) := by
    have hprod : Fintype.card (Link4D Nc) = 4 * Fintype.card (Site4D Nc) := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    exact_mod_cast hprod
  have hsum_plaq :
      |(∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) -
          (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf,
            frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2| ≤
        7680 * (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p : Plaquette4D Nf, (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) -
          (1 / 2 : ℝ) * frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2)|
        ≤ ∑ _p : Plaquette4D Nf, (80 * M_tot ^ 3) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ hplaq_pt p)
      _ = 7680 * (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_plaq]; ring
  have hsum_wire :
      |(∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (v_avg ℓ) /
          stapledLinkKer G F.wilsonPlaq a U ℓ (v ℓ))) -
        (a / 2 : ℝ) * ∑ ℓ : Link4D Nc,
          frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2| ≤
        120000 * a * (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ ℓ : Link4D Nc, (Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (v_avg ℓ) /
            stapledLinkKer G F.wilsonPlaq a U ℓ (v ℓ)) -
          (a / 2 : ℝ) * frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2)|
        ≤ ∑ _ℓ : Link4D Nc, (30000 * a * M_tot ^ 3) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ hwire_pt ℓ)
      _ = 120000 * a * (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_link]; ring
  have hquad_eq :
      (1 / 2 : ℝ) * (∑ p : Plaquette4D Nf,
          frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc,
          frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2) =
      (1 / 2 : ℝ) * matrixQuadForm (schurCoarseMat Nc a) B +
        (1 / 2 : ℝ) * matrixQuadForm (nonTreeHessMat Nc a) φ := by
    have hsq :
        (∑ p : Plaquette4D Nf,
            frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2) +
          a * (∑ ℓ : Link4D Nc,
            frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2) =
        matrixQuadForm (nonTreeHessMat Nc a) φ + matrixQuadForm (schurCoarseMat Nc a) B :=
      hsq_comp φ
    linear_combination (1 / 2 : ℝ) * hsq
  rw [← hquad_eq]
  have hsplit_tot :
      ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) +
          ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (v_avg ℓ) /
            stapledLinkKer G F.wilsonPlaq a U ℓ (v ℓ))) -
        ((1 / 2 : ℝ) * (∑ p : Plaquette4D Nf,
            frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2) +
          (a / 2 : ℝ) * (∑ ℓ : Link4D Nc,
            frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2)) =
      ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) -
          (1 / 2 : ℝ) * (∑ p : Plaquette4D Nf,
            frobNorm (linCurv4D (fun e ↦ (Z e).1) p.1 p.2.1.1 p.2.1.2) ^ 2)) +
        ((∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (v_avg ℓ) /
            stapledLinkKer G F.wilsonPlaq a U ℓ (v ℓ))) -
          (a / 2 : ℝ) * (∑ ℓ : Link4D Nc,
            frobNorm ((B ℓ).1 - linStapledAvg (fun e ↦ (Z e).1) ℓ) ^ 2)) := by ring
  rw [hsplit_tot]
  refine (abs_add_le _ _).trans ?_
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card (Site4D Nc) : ℝ) := Nat.cast_nonneg _
  have hm3_nn : 0 ≤ M_tot ^ 3 := pow_nonneg hMtot_nn 3
  have hprod_nn : 0 ≤ (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3 := mul_nonneg hcard_nn hm3_nn
  linarith [hsum_plaq, hsum_wire, hprod_nn]

/-! ## Section 4 (`FCBM4`): `m`-Step `r₀ = 417` Banach Contraction & `L¹` Flow Propagation -/

/-- Dyadic torus sequence `dyadicTorusSeq N₀ k = 2 ^ k • N₀` (alias of `dyadicGrid N₀`). -/
abbrev dyadicTorusSeq (N₀ : Fin 4 → ℕ) : ℕ → (Fin 4 → ℕ) :=
  dyadicGrid N₀

local instance instNeZeroDyadicTorusSeqFCBM (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicTorusSeq N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicTorusSeq N₀ k μ) := instNeZeroDyadicTorusSeqFCBM N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicTorusSeq N₀ k μ))⟩

/-- **`FCBM4a` (`iterated_reblock_banach_le_two_sup`):**
    Across arbitrary `m : ℕ` downward dyadic blocking steps on `dyadicTorusSeq N₀` starting from
    `K_step m = 0`, if each step residual `|K_step s - reblockPolymerActivity ... (K_step (s+1))|`
    has Banach norm `≤ δ_max` at rate `sharpNonTreeCTRate aBlockUV / 2` and patch radius
    `sharpReblockPatchRadius = 417`, then `polymerBanachNorm ... (K_step 0) ≤ 2 * δ_max`
    uniformly in `m`. -/
theorem iterated_reblock_banach_le_two_sup
    {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)]
    (m : ℕ) {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (K_step : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ : Finset (Site4D (dyadicTorusSeq N₀ s)),
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq N₀ s)) (ΔK s) ≤ δ_max) :
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
      (torusSpan4D N₀) (K_step 0) ≤ 2 * δ_max := by
  let κ := sharpNonTreeCTRate aBlockUV / 2
  have hind : ∀ j : ℕ, j ≤ m →
      polymerBanachNorm κ (torusSpan4D (dyadicTorusSeq N₀ (m - j))) (K_step (m - j)) ≤
        2 * δ_max := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hK_top]
      have h0 : polymerBanachNorm κ (torusSpan4D (dyadicTorusSeq N₀ m)) 0 = 0 := by
        unfold polymerBanachNorm; simp
      rw [h0]; linarith
    | succ j ih =>
      intro hj_le
      let s := m - (j + 1)
      have hs_lt : s < m := by omega
      have hs_succ : m - j = s + 1 := by omega
      have hprev : polymerBanachNorm κ (torusSpan4D (dyadicTorusSeq N₀ (s + 1)))
          (K_step (s + 1)) ≤ 2 * δ_max := by
        rw [← hs_succ]; exact ih (Nat.le_of_succ_le hj_le)
      let R_old := reblockPolymerActivity (Nc := dyadicTorusSeq N₀ s)
        (Nf := dyadicTorusSeq N₀ (s + 1)) (fun _ ↦ rfl) sharpReblockPatchRadius (K_step (s + 1))
      let D_s : Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ := fun Γ ↦ K_step s Γ - R_old Γ
      have hK_split : K_step s = fun Γ ↦ R_old Γ + D_s Γ := by
        funext Γ; dsimp [D_s]; ring
      have htri := polymerBanachNorm_triangle κ (torusSpan4D (dyadicTorusSeq N₀ s)) R_old D_s
      rw [← hK_split] at htri
      have hcon := (sharpNonTree_reblock_banach_half_contract
        (Nc := dyadicTorusSeq N₀ s) (Nf := dyadicTorusSeq N₀ (s + 1))
        (fun _ ↦ rfl) (K_step (s + 1))).2.1
      have hD_le : polymerBanachNorm κ (torusSpan4D (dyadicTorusSeq N₀ s)) D_s ≤
          polymerBanachNorm κ (torusSpan4D (dyadicTorusSeq N₀ s)) (ΔK s) := by
        unfold polymerBanachNorm
        refine Finset.sum_le_sum fun Γ _ ↦ ?_
        have hpt := hstep_pt s hs_lt Γ
        have hΔ_nn : 0 ≤ ΔK s Γ := (abs_nonneg _).trans hpt
        rw [abs_of_nonneg hΔ_nn]
        exact mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
      have hΔ_s := hΔ_bd s hs_lt
      change polymerBanachNorm κ (torusSpan4D (dyadicTorusSeq N₀ s)) (K_step s) ≤ 2 * δ_max
      dsimp [κ, R_old] at htri hcon hD_le hΔ_s hprev ⊢
      linarith
  have hm := hind m le_rfl
  generalize hk : m - m = k at hm
  rw [Nat.sub_self] at hk
  subst hk
  exact hm

/-- **`FCBM4b` (`faithful_multiscale_polymer_and_l1_flow_bound`):**
    Combines `m`-step downward `sharpReblockPatchRadius = 417` Banach contraction with `m`-uniform
    geometric `linkHaar4D G` `L¹` remainder accumulation along `dyadicTorusSeq N₀`. -/
theorem faithful_multiscale_polymer_and_l1_flow_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)]
    (m : ℕ) {δ_max C_lf γ_lf β_floor : ℝ}
    (hδ : 0 ≤ δ_max) (hClf : 0 ≤ C_lf) (hγ : 0 < γ_lf)
    (K_step : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ : Finset (Site4D (dyadicTorusSeq N₀ s)),
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq N₀ s)) (ΔK s) ≤ δ_max)
    (R_step E_step : ∀ s : ℕ, (Link4D (dyadicTorusSeq N₀ s) → G) → ℝ)
    (hR_top : ∫ U, |R_step m U| ∂(linkHaar4D G (dyadicTorusSeq N₀ m)) = 0)
    (hR_step : ∀ s : ℕ, s < m →
      ∫ V, |R_step s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
        ∫ U, |R_step (s + 1) U| ∂(linkHaar4D G (dyadicTorusSeq N₀ (s + 1))) +
          ∫ V, |E_step s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)))
    (hE_l1 : ∀ s : ℕ, s < m →
      ∫ V, |E_step s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
        C_lf * Real.exp (-γ_lf * ((s : ℝ) + β_floor))) :
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D N₀) (K_step 0) ≤ 2 * δ_max ∧
      ∫ V, |R_step 0 V| ∂(linkHaar4D G N₀) ≤
        C_lf * Real.exp (-γ_lf * β_floor) / (1 - Real.exp (-γ_lf)) := by
  refine ⟨iterated_reblock_banach_le_two_sup m hδ K_step ΔK hK_top hstep_pt hΔ_bd, ?_⟩
  let q : ℝ := Real.exp (-γ_lf)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := by linarith
  have hgeom_ind : ∀ j : ℕ, j ≤ m →
      ∫ V, |R_step (m - j) V| ∂(linkHaar4D G (dyadicTorusSeq N₀ (m - j))) ≤
        C_lf * Real.exp (-γ_lf * β_floor) *
          ∑ k ∈ Finset.range j, q ^ (m - j + k) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [Nat.sub_zero, hR_top]
    | succ j ih =>
      intro hj_le
      let s := m - (j + 1)
      have hs_lt : s < m := by omega
      have hs_succ : m - j = s + 1 := by omega
      have hprev := ih (Nat.le_of_succ_le hj_le)
      rw [hs_succ] at hprev
      have hst := hR_step s hs_lt
      have he := hE_l1 s hs_lt
      have hexp_split : C_lf * Real.exp (-γ_lf * ((s : ℝ) + β_floor)) =
          C_lf * Real.exp (-γ_lf * β_floor) * q ^ s := by
        dsimp [q]
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 2; ring
      have hsum_succ : q ^ s + ∑ k ∈ Finset.range j, q ^ (s + 1 + k) =
          ∑ k ∈ Finset.range (j + 1), q ^ (s + k) := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        have heq_s : ∑ k ∈ Finset.range j, q ^ (s + 1 + k) =
            ∑ k ∈ Finset.range j, q ^ (s + (k + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
        rw [heq_s]
        ring
      change ∫ V, |R_step s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
        C_lf * Real.exp (-γ_lf * β_floor) * ∑ k ∈ Finset.range (j + 1), q ^ (s + k)
      calc ∫ V, |R_step s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s))
          ≤ ∫ U, |R_step (s + 1) U| ∂(linkHaar4D G (dyadicTorusSeq N₀ (s + 1))) +
              ∫ V, |E_step s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) := hst
        _ ≤ C_lf * Real.exp (-γ_lf * β_floor) * (∑ k ∈ Finset.range j, q ^ (s + 1 + k)) +
              C_lf * Real.exp (-γ_lf * β_floor) * q ^ s := by
            rw [← hexp_split]; exact add_le_add hprev he
        _ = C_lf * Real.exp (-γ_lf * β_floor) *
              (q ^ s + ∑ k ∈ Finset.range j, q ^ (s + 1 + k)) := by ring
        _ = C_lf * Real.exp (-γ_lf * β_floor) *
              ∑ k ∈ Finset.range (j + 1), q ^ (s + k) := by rw [hsum_succ]
  have hm_bd := hgeom_ind m le_rfl
  generalize hk : m - m = k at hm_bd
  rw [Nat.sub_self] at hk
  subst hk
  simp only [zero_add] at hm_bd
  have hsum_le : (∑ k ∈ Finset.range m, q ^ k) ≤ 1 / (1 - q) := by
    have hg := geom_sum_eq hq_lt1.ne m
    have hrew : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hg, hrew]
    have hqm_nn : 0 ≤ q ^ m := pow_nonneg hq_pos.le m
    exact div_le_div_of_nonneg_right (by linarith) h1q_pos.le
  calc ∫ V, |R_step 0 V| ∂(linkHaar4D G N₀)
      ≤ C_lf * Real.exp (-γ_lf * β_floor) * ∑ k ∈ Finset.range m, q ^ k := hm_bd
    _ ≤ C_lf * Real.exp (-γ_lf * β_floor) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hClf (Real.exp_pos _).le)
    _ = C_lf * Real.exp (-γ_lf * β_floor) / (1 - q) := mul_one_div _ _

end

end Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
