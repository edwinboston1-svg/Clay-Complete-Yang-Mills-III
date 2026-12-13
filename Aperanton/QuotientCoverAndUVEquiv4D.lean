/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.SimpleLieSharpRateAndE8Group4D
import Aperanton.RescaledScheduleGroundedBridge4D
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.FaithfulRescaledCubeField4D

/-!
# Central-Quotient Pushforward Identities, 3-Cube Non-Abelian Bianchi Lifting, Lie-Algebra
Universality, and UV Action Comparison in 4D

Serves `DOCS/III-MULTI-CHANNEL-CURVATURE-EMT-AND-QUOTIENT-SYNTHESIS-4D-PREREGISTRATION.md` (§3.1)
and `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`
(`QCU1`–`QCU6`).

## Summary of Sections

1. **Part I (`CoreCoverPart`):**
   - `carrierOnto` pushforward identities (`ymExpect4D`, `latticeSchwinger`,
   `latticeMixedSchwinger`,
     `siteCorr`, `latVar`, `ursellCumulant4`, `MeshContraction`);
   - Asymptotic `MeshContraction` transfer across convergent off-diagonal Schwinger differences;
   - Exact 4D non-abelian 3-cube Bianchi identity `cube3BianchiProd_eq_one` and contractible
     sub-cube central lifting (`cq2_openBox_small_plaquette_lift`,
     `cq2_torus_subBox_small_plaquette_lift`, `cq2_cube_subBox_small_plaquette_lift`);
   - Lie-algebra dimension invariance across faithful carriers (`Module.finrank ℝ F.lieAlg`).
2. **Part II (`UVTransferPart`):**
   - Normalized Haar measure pushforward along continuous surjective homomorphisms;
   - Four-even box plaquette large-field concentration (`faithful_plaquette_largeField_evenBox`);
   - Lie-bracket preservation under tangent pushforward and Killing-matched Frobenius/action bounds;
   - `FaithfulGaugeCarrier` `MeshContraction` without irreducibility (`Spin(4k)` Dirac compatible).

Classical Haar uniqueness, Lie-algebra Killing proportionality, and covering homotopy lift facts
carry `W = 0`; the 4D lattice-gauge Bianchi coboundary vanishing, contractible sub-cube lift, and
even-box Peierls bounds are machine-checked here with zero `sorry` and zero custom axioms.

## What this file does not prove

* `faithful_cube_rung_contraction` and `faithful_rescaled_cube_meshContraction_of_cold` take cold
  boxes as hypotheses (`hcold : swapDefect4D G F.wilsonPlaq β N₀ ≤ 1 / 80`, at one coupling in the
  first and at every step of the schedule in the second). No cold box is proved in this file.
* `eventually_norm_bdd_latS_of_hoffB` and
  `meshContraction_latS_of_asymptotic_schwinger_diff_of_hoffB` take the off-diagonal bound `hoffB`
  as a hypothesis.
* `meshContraction_of_asymptotic_schwinger_diff` carries a contraction from one family to another
  GIVEN that their difference tends to zero (`hdiff`). That the lattice family of a quotient group
  and the family of its cover differ by a vanishing amount is not proved here.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

namespace Aperanton.QuotientCoverAndUVEquiv4D

section CoreCoverPart


open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RescaledScheduleGroundedBridge4D

noncomputable section

/-!
## Section 1 (`CQ1`): Exact Haar Pushforward Along `carrierOnto` Across All Lattice Channels

When a gauge group `G` acts on an internal color vector space `ℂ^d` via a continuous unitary
representation `L.carrier.rep`, elements of the central kernel `ker(carrierOnto L) ≤ Z(G)` act as
the identity matrix `I_d` and are completely invisible to every parallel-transport matrix built from
that representation. Meanwhile, pushing the uniform Haar link measure on `G` forward to the faithful
matrix image `carrierRange L ≤ U(d)` yields the uniform Haar link measure on `carrierRange L`
(`linkHaar4D_map_carrierOnto`). This section packages `carrierRange L` into its canonical
`CompactNonAbelianGaugeCarrier` and proves exact equality at every finite `(β, N, a)` across all
single- and multi-channel curvature observables, Schwinger distributions, Ursell cumulants, and
mesh-contraction predicates.
-/

section CarrierOntoPushforward

section HomHolonomyPushforward

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] (π : G₁ →* G₂) {N : Fin 4 → ℕ}

/-- Pushing link variables along any group homomorphism `π : G₁ →* G₂` commutes with unoriented
    elementary plaquette holonomies `plaquetteHolonomy4D`. -/
lemma plaquetteHolonomy4D_map_hom (U : Link4D N → G₁) (p : Plaquette4D N) :
    plaquetteHolonomy4D (fun e ↦ π (U e)) p = π (plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  simp only [map_mul, map_inv]

/-- Pushing link variables along any group homomorphism `π : G₁ →* G₂` commutes with oriented
    elementary plaquette holonomies `orientedPlaqHolonomy4D`. -/
lemma orientedPlaqHolonomy4D_map_hom (U : Link4D N → G₁) (y : Site4D N) (μ ν : Fin 4) :
    orientedPlaqHolonomy4D (fun e ↦ π (U e)) y μ ν = π (orientedPlaqHolonomy4D U y μ ν) := by
  unfold orientedPlaqHolonomy4D
  simp only [map_mul, map_inv]

/-- Pushing link variables along `π : G₁ →* G₂` commutes with hypercube corner edges `cubeEdge`. -/
lemma cubeEdge_map_hom (U : Link4D N → G₁) (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge (fun e ↦ π (U e)) x ε α = π (cubeEdge U x ε α) := by
  unfold cubeEdge
  split_ifs <;> simp only [map_inv]

/-- Pushing link variables along `π : G₁ →* G₂` commutes with unoriented hypercube corner loops. -/
lemma rawCornerLoop_map_hom (U : Link4D N → G₁) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    rawCornerLoop (fun e ↦ π (U e)) x ε μ ν = π (rawCornerLoop U x ε μ ν) := by
  unfold rawCornerLoop
  simp only [cubeEdge_map_hom, map_mul]

/-- Pushing link variables along `π : G₁ →* G₂` commutes with coherently oriented corner
    plaquettes. -/
lemma orientedCornerPlaq_map_hom (U : Link4D N → G₁) (x : Site4D N)
    (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (fun e ↦ π (U e)) x ε μ ν = π (orientedCornerPlaq U x ε μ ν) := by
  unfold orientedCornerPlaq
  split_ifs <;> exact rawCornerLoop_map_hom π U x ε _ _

/-- Pushing link variables along `π : G₁ →* G₂` commutes with single-step directed walk factors. -/
lemma stepLinkElem4D_map_hom (U : Link4D N → G₁) (y : Site4D N) (st : Fin 4 × Bool) :
    stepLinkElem4D (fun e ↦ π (U e)) y st = π (stepLinkElem4D U y st) := by
  unfold stepLinkElem4D
  split_ifs <;> simp only [map_inv]

/-- Pushing link variables along `π : G₁ →* G₂` commutes with arbitrary lattice path holonomies. -/
lemma pathHolonomy4D_map_hom (U : Link4D N → G₁) (y : Site4D N) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (fun e ↦ π (U e)) y steps = π (pathHolonomy4D U y steps) := by
  induction steps generalizing y with
  | nil => simp [pathHolonomy4D]
  | cons st rest ih =>
      simp only [pathHolonomy4D, stepLinkElem4D_map_hom, ih, map_mul]

end HomHolonomyPushforward

section ContinuityHelpers

private lemma continuous_finsetProd_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (1 : ℝ))
  | insert a s ha ih =>
      have hfun : (fun x : X ↦ ∏ i ∈ insert a s, f i x) =
          fun x ↦ f a x * ∏ i ∈ s, f i x := by
        funext x
        exact Finset.prod_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {N : Fin 4 → ℕ}

/-- Continuity of `orientedPlaqHolonomy4D` in the link configuration `U : Link4D N → H`. -/
lemma continuous_orientedPlaqHolonomy4D (y : Site4D N) (μ ν : Fin 4) :
    Continuous (fun U : Link4D N → H ↦ orientedPlaqHolonomy4D U y μ ν) := by
  unfold orientedPlaqHolonomy4D
  exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
    (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv

/-- Continuity of `pathHolonomy4D` in the link configuration `U : Link4D N → H`. -/
lemma continuous_pathHolonomy4D (y : Site4D N) (steps : List (Fin 4 × Bool)) :
    Continuous (fun U : Link4D N → H ↦ pathHolonomy4D U y steps) := by
  induction steps generalizing y with
  | nil =>
      simpa [pathHolonomy4D] using (continuous_const : Continuous fun _ : Link4D N → H ↦ (1 : H))
  | cons st rest ih =>
      simp only [pathHolonomy4D]
      refine Continuous.mul ?_ (ih (stepSite4D y st))
      unfold stepLinkElem4D
      by_cases hd : st.2 = true
      · simp only [hd, ↓reduceIte]
        exact continuous_apply _
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact (continuous_apply _).inv

/-- Continuity of `latticeCurvQuadRaw` in the link configuration `U : Link4D N → H`. -/
lemma continuous_latticeCurvQuadRaw {d : ℕ} (R : ContUnitaryRep H d)
    (i j k l : Fin 4) (x : Site4D N) :
    Continuous (fun U : Link4D N → H ↦ latticeCurvQuadRaw R i j k l x U) := by
  have hρ_cont : Continuous R.ρ := continuous_matrix fun a b ↦ R.ρ_cont a b
  have h1 : Continuous (fun U : Link4D N → H ↦
      R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) :=
    (hρ_cont.comp (continuous_orientedPlaqHolonomy4D x i j)).sub
      (hρ_cont.comp (continuous_orientedPlaqHolonomy4D x j i))
  have h2 : Continuous (fun U : Link4D N → H ↦
      R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k)) :=
    (hρ_cont.comp (continuous_orientedPlaqHolonomy4D x k l)).sub
      (hρ_cont.comp (continuous_orientedPlaqHolonomy4D x l k))
  unfold latticeCurvQuadRaw
  have hprod : Continuous (fun U : Link4D N → H ↦
      (R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
        (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k))) :=
    h1.mul h2
  have htr : Continuous (fun U : Link4D N → H ↦
      (((R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
        (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k))).trace)) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun a _ ↦ hprod.matrix_elem a a
  exact (Complex.continuous_re.comp htr).neg

/-- Continuity of `displacedPlaqMonomial` in `U : Link4D N → H` for continuous `s : H → ℝ`. -/
lemma continuous_displacedPlaqMonomial {s : H → ℝ} (hs : Continuous s)
    (w : DisplacedPlaqMonomial4D) (x : Site4D N) :
    Continuous (fun U : Link4D N → H ↦ displacedPlaqMonomial s w x U) := by
  induction w with
  | nil =>
      simpa [displacedPlaqMonomial] using
        (continuous_const : Continuous fun _ : Link4D N → H ↦ (1 : ℝ))
  | cons item rest ih =>
      simp only [displacedPlaqMonomial, List.map_cons, List.prod_cons]
      exact (hs.comp
        (continuous_orientedPlaqHolonomy4D (x + idxSite N item.1) item.2.1 item.2.2)).mul ih

/-- Continuity of `displacedPlaqCombo` in `U : Link4D N → H` for continuous `s : H → ℝ`. -/
lemma continuous_displacedPlaqCombo {s : H → ℝ} (hs : Continuous s)
    (w : DisplacedPlaqMonomial4D) (mix : List (ℝ × DisplacedPlaqMonomial4D)) (x : Site4D N) :
    Continuous (fun U : Link4D N → H ↦ displacedPlaqCombo s w mix x U) := by
  unfold displacedPlaqCombo
  refine (continuous_displacedPlaqMonomial hs w x).add ?_
  induction mix with
  | nil =>
      simpa using (continuous_const : Continuous fun _ : Link4D N → H ↦ (0 : ℝ))
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_const.mul (continuous_displacedPlaqMonomial hs p.2 x)).add ih

/-- Continuity of `closedLoopTraceObs` in `U : Link4D N → H`. -/
lemma continuous_closedLoopTraceObs {d : ℕ} (R : ContUnitaryRep H d)
    (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool) (x : Site4D N) :
    Continuous (fun U : Link4D N → H ↦ closedLoopTraceObs R δ steps useIm x U) := by
  unfold closedLoopTraceObs
  by_cases hdisp : netLoopDisp4D steps = 0
  · simp only [hdisp, ↓reduceIte]
    have hchar : Continuous (fun U : Link4D N → H ↦
        R.char (pathHolonomy4D U (x + idxSite N δ) steps)) := by
      unfold ContUnitaryRep.char Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun a _ ↦
        (R.ρ_cont a a).comp (continuous_pathHolonomy4D (x + idxSite N δ) steps)
    by_cases him : useIm = true
    · simp only [him, ↓reduceIte]
      exact Complex.continuous_im.comp hchar
    · simp only [him, Bool.false_eq_true, ↓reduceIte]
      exact Complex.continuous_re.comp hchar
  · simp only [hdisp, ↓reduceIte]
    exact continuous_const

/-- Continuity of `closedLoopMonomial` in `U : Link4D N → H`. -/
lemma continuous_closedLoopMonomial {d : ℕ} (R : ContUnitaryRep H d)
    (p : ClosedLoopPoly4D) (x : Site4D N) :
    Continuous (fun U : Link4D N → H ↦ closedLoopMonomial R p x U) := by
  induction p with
  | nil =>
      simpa [closedLoopMonomial] using
        (continuous_const : Continuous fun _ : Link4D N → H ↦ (1 : ℝ))
  | cons item rest ih =>
      simp only [closedLoopMonomial, List.map_cons, List.prod_cons]
      exact (continuous_closedLoopTraceObs R item.1 item.2.1 item.2.2 x).mul ih

/-- Continuity of `closedLoopPolyCombo` in `U : Link4D N → H`. -/
lemma continuous_closedLoopPolyCombo {d : ℕ} (R : ContUnitaryRep H d)
    (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D)) (x : Site4D N) :
    Continuous (fun U : Link4D N → H ↦ closedLoopPolyCombo R p mix x U) := by
  unfold closedLoopPolyCombo
  refine (continuous_closedLoopMonomial R p x).add ?_
  induction mix with
  | nil =>
      simpa using (continuous_const : Continuous fun _ : Link4D N → H ↦ (0 : ℝ))
  | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_const.mul (continuous_closedLoopMonomial R q.2 x)).add ih

end ContinuityHelpers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Explicit non-commutativity witness on `carrierRange L` via `noncomm_carrierRange L`. -/
theorem carrierRangeGaugeCarrier_not_mul_comm (L : IsCompactConnectedSimpleLieGroup G) :
    ¬ ∀ u v : carrierRange L, u * v = v * u :=
  noncomm_carrierRange L

/-- `(carrierRangeGaugeCarrier L).wilsonPlaq` coincides definitionally with `matrixPlaq L`. -/
@[simp]
lemma carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq
    (L : IsCompactConnectedSimpleLieGroup G) :
    (carrierRangeGaugeCarrier L).wilsonPlaq = matrixPlaq L :=
  rfl

/-- `L.carrier.wilsonPlaq` factors identically through `carrierOnto L`. -/
@[simp]
lemma wilsonPlaq_carrierOnto (L : IsCompactConnectedSimpleLieGroup G) (g : G) :
    (carrierRangeGaugeCarrier L).wilsonPlaq (carrierOnto L g) = L.carrier.wilsonPlaq g :=
  rfl

/-- `carrierRangeRep L` composed with `carrierOnto L` recovers `L.carrier.rep.ρ` identically. -/
@[simp]
lemma carrierRangeRep_apply_carrierOnto (L : IsCompactConnectedSimpleLieGroup G) (g : G) :
    (carrierRangeRep L).ρ (carrierOnto L g) = L.carrier.rep.ρ g :=
  rfl

/-- Complex trace character of `carrierRangeRep L` composed with `carrierOnto L`. -/
@[simp]
lemma carrierRangeRep_char_carrierOnto (L : IsCompactConnectedSimpleLieGroup G) (g : G) :
    (carrierRangeRep L).char (carrierOnto L g) = L.carrier.rep.char g :=
  rfl

/-- Kernel of `carrierOnto L` equals `(carrierHom L).ker`. -/
lemma ker_carrierOnto_eq (L : IsCompactConnectedSimpleLieGroup G) :
    (carrierOnto L).ker = (carrierHom L).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact Subtype.ext_iff

/-- Kernel of `carrierOnto L` is central in `G`. -/
theorem ker_carrierOnto_le_center (L : IsCompactConnectedSimpleLieGroup G) :
    (carrierOnto L).ker ≤ Subgroup.center G := by
  rw [ker_carrierOnto_eq]
  exact ker_carrierHom_le_center L

/-- Kernel of `carrierOnto L` is finite. -/
theorem finite_ker_carrierOnto (L : IsCompactConnectedSimpleLieGroup G) :
    ((carrierOnto L).ker : Set G).Finite := by
  rw [ker_carrierOnto_eq]
  exact finite_ker_carrierHom L

/-- Pointwise identity for the scalar `0^{++}` 24-face hypercube observable `plaqCubeCellField`
    under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem plaqCubeCellField_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqCubeCellField (carrierRangeGaugeCarrier L).wilsonPlaq x (fun e ↦ carrierOnto L (U e)) =
      plaqCubeCellField L.carrier.wilsonPlaq x U := by
  unfold plaqCubeCellField
  have h1 : (carrierRangeGaugeCarrier L).wilsonPlaq 1 = L.carrier.wilsonPlaq 1 := by
    rw [← map_one (carrierOnto L), wilsonPlaq_carrierOnto]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [plaquetteHolonomy4D_map_hom (carrierOnto L), wilsonPlaq_carrierOnto]

private lemma curvBilinear_carrierOnto (L : IsCompactConnectedSimpleLieGroup G) (A B : G) :
    curvBilinear (carrierRangeGaugeCarrier L).wilsonPlaq (carrierOnto L A) (carrierOnto L B) =
      curvBilinear L.carrier.wilsonPlaq A B := by
  unfold curvBilinear
  rw [← map_inv, ← map_mul, ← map_mul, wilsonPlaq_carrierOnto, wilsonPlaq_carrierOnto]

/-- Pointwise identity for the parity-odd `0^{-+}` topological density `plaqDualPseudoscalarField`
    under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem plaqDualPseudoscalarField_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqDualPseudoscalarField (carrierRangeGaugeCarrier L).wilsonPlaq x
        (fun e ↦ carrierOnto L (U e)) =
      plaqDualPseudoscalarField L.carrier.wilsonPlaq x U := by
  unfold plaqDualPseudoscalarField cornerDualDensity
  have h1 : (carrierRangeGaugeCarrier L).wilsonPlaq 1 = L.carrier.wilsonPlaq 1 := by
    rw [← map_one (carrierOnto L), wilsonPlaq_carrierOnto]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  simp only [orientedCornerPlaq_map_hom (carrierOnto L), curvBilinear_carrierOnto]

private lemma cubePlanePlaqAvg_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) (μ ν : Fin 4) :
    cubePlanePlaqAvg (carrierRangeGaugeCarrier L).wilsonPlaq x
        (fun e ↦ carrierOnto L (U e)) μ ν =
      cubePlanePlaqAvg L.carrier.wilsonPlaq x U μ ν := by
  unfold cubePlanePlaqAvg
  split_ifs with h
  · rfl
  · have h1 : (carrierRangeGaugeCarrier L).wilsonPlaq 1 = L.carrier.wilsonPlaq 1 := by
      rw [← map_one (carrierOnto L), wilsonPlaq_carrierOnto]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [orientedCornerPlaq_map_hom (carrierOnto L), wilsonPlaq_carrierOnto]

/-- Pointwise identity for the symmetric traceless `2^{++}` stress-energy density
    `plaqStressTensorField` under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem plaqStressTensorField_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField (carrierRangeGaugeCarrier L).wilsonPlaq μ ν x
        (fun e ↦ carrierOnto L (U e)) =
      plaqStressTensorField L.carrier.wilsonPlaq μ ν x U := by
  unfold plaqStressTensorField
  split_ifs with h
  · simp only [cubePlanePlaqAvg_carrierOnto]
  · have h1 : (carrierRangeGaugeCarrier L).wilsonPlaq 1 = L.carrier.wilsonPlaq 1 := by
      rw [← map_one (carrierOnto L), wilsonPlaq_carrierOnto]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [orientedCornerPlaq_map_hom (carrierOnto L), curvBilinear_carrierOnto]

/-- Pointwise identity for the rank-4 curvature-product observable `latticeCurvQuadRaw`
    under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem latticeCurvQuadRaw_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    latticeCurvQuadRaw (carrierRangeRep L) i j k l x (fun e ↦ carrierOnto L (U e)) =
      latticeCurvQuadRaw L.carrier.rep i j k l x U := by
  unfold latticeCurvQuadRaw
  simp only [orientedPlaqHolonomy4D_map_hom (carrierOnto L), carrierRangeRep_apply_carrierOnto]

/-- Pointwise identity for displaced-plaquette curvature monomials under `carrierOnto L`. -/
theorem displacedPlaqMonomial_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (w : DisplacedPlaqMonomial4D) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqMonomial (carrierRangeGaugeCarrier L).wilsonPlaq w x
        (fun e ↦ carrierOnto L (U e)) =
      displacedPlaqMonomial L.carrier.wilsonPlaq w x U := by
  unfold displacedPlaqMonomial
  congr 1
  refine List.map_congr_left fun item _ ↦ ?_
  rw [orientedPlaqHolonomy4D_map_hom (carrierOnto L), wilsonPlaq_carrierOnto]

/-- Pointwise identity for renormalized displaced-plaquette combinations `displacedPlaqCombo`
    under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem displacedPlaqCombo_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (w : DisplacedPlaqMonomial4D) (mix : List (ℝ × DisplacedPlaqMonomial4D))
    (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqCombo (carrierRangeGaugeCarrier L).wilsonPlaq w mix x
        (fun e ↦ carrierOnto L (U e)) =
      displacedPlaqCombo L.carrier.wilsonPlaq w mix x U := by
  unfold displacedPlaqCombo
  rw [displacedPlaqMonomial_carrierOnto]
  congr 2
  refine List.map_congr_left fun p _ ↦ ?_
  rw [displacedPlaqMonomial_carrierOnto]

/-- Pointwise identity for real and imaginary closed-loop traces `closedLoopTraceObs`
    under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem closedLoopTraceObs_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopTraceObs (carrierRangeRep L) δ steps useIm x (fun e ↦ carrierOnto L (U e)) =
      closedLoopTraceObs L.carrier.rep δ steps useIm x U := by
  unfold closedLoopTraceObs
  by_cases hdisp : netLoopDisp4D steps = 0
  · simp only [hdisp, ↓reduceIte, pathHolonomy4D_map_hom (carrierOnto L),
      carrierRangeRep_char_carrierOnto]
  · simp only [hdisp, ↓reduceIte]

/-- Pointwise identity for closed-loop curvature monomials under `carrierOnto L`. -/
theorem closedLoopMonomial_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (p : ClosedLoopPoly4D) (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial (carrierRangeRep L) p x (fun e ↦ carrierOnto L (U e)) =
      closedLoopMonomial L.carrier.rep p x U := by
  unfold closedLoopMonomial
  congr 1
  refine List.map_congr_left fun item _ ↦ ?_
  exact closedLoopTraceObs_carrierOnto L item.1 item.2.1 item.2.2 x U

/-- Pointwise identity for renormalized closed-loop combinations `closedLoopPolyCombo`
    under `U ↦ fun e ↦ carrierOnto L (U e)`. -/
theorem closedLoopPolyCombo_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo (carrierRangeRep L) p mix x (fun e ↦ carrierOnto L (U e)) =
      closedLoopPolyCombo L.carrier.rep p mix x U := by
  unfold closedLoopPolyCombo
  rw [closedLoopMonomial_carrierOnto]
  congr 2
  refine List.map_congr_left fun q _ ↦ ?_
  rw [closedLoopMonomial_carrierOnto]

/-- **CQ1b (`wilsonPartition4D_eq_carrierRangeGaugeCarrier`):**
    Exact equality of the 4D partition function on `(G, L)` and on
    `(carrierRange L, carrierRangeGaugeCarrier L)` at every `(β, N)`. -/
theorem wilsonPartition4D_eq_carrierRangeGaugeCarrier
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G L.carrier.wilsonPlaq β N =
      wilsonPartition4D (carrierRange L) (carrierRangeGaugeCarrier L).wilsonPlaq β N :=
  wilsonPartition4D_eq_carrierRange L β N

/-- **CQ1c (`ymExpect4D_eq_carrierRange_of_aestronglyMeasurable`):**
    For every observable `F : (Link4D N → carrierRange L) → ℝ` that is a.e. strongly measurable
    with respect to `linkHaar4D (carrierRange L) N`, pulling `F` back along `carrierOnto L`
    preserves `ymExpect4D` identically at every `(β, N)`. -/
theorem ymExpect4D_eq_carrierRange_of_aestronglyMeasurable
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {F : (Link4D N → carrierRange L) → ℝ}
    (hF : AEStronglyMeasurable F (linkHaar4D (carrierRange L) N)) :
    ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ F (fun e ↦ carrierOnto L (U e))) =
      ymExpect4D (carrierRange L) (carrierRangeGaugeCarrier L).wilsonPlaq β N F := by
  unfold ymExpect4D
  rw [wilsonPartition4D_eq_carrierRangeGaugeCarrier L β N]
  congr 1
  rw [← linkHaar4D_map_carrierOnto L N]
  have hm : Measurable (fun (U : Link4D N → G) (e : Link4D N) ↦ carrierOnto L (U e)) :=
    (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)).measurable
  have hB : Continuous
      (wilsonBoltzmann4D (carrierRangeGaugeCarrier L).wilsonPlaq β :
        (Link4D N → carrierRange L) → ℝ) :=
    continuous_wilsonBoltzmann4D (carrierRange L) (continuous_matrixPlaq L) β
  have hBF : AEStronglyMeasurable
      (fun V : Link4D N → carrierRange L ↦
        wilsonBoltzmann4D (carrierRangeGaugeCarrier L).wilsonPlaq β V * F V)
      (Measure.map (fun (U : Link4D N → G) (e : Link4D N) ↦ carrierOnto L (U e))
        (linkHaar4D G N)) := by
    rw [linkHaar4D_map_carrierOnto L N]
    exact hB.aestronglyMeasurable.mul hF
  rw [MeasureTheory.integral_map hm.aemeasurable hBF]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  congr 1
  unfold wilsonBoltzmann4D wilsonAction4D
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_map_hom (carrierOnto L), wilsonPlaq_carrierOnto]

/-- **CQ1c' (`ymExpect4D_eq_carrierRange`):**
    Exact `ymExpect4D` pushforward identity for every continuous observable `F_H` on
    `Link4D N → carrierRange L` and any `F_G` factoring through `carrierOnto L`. -/
theorem ymExpect4D_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {F_G : (Link4D N → G) → ℝ} {F_H : (Link4D N → carrierRange L) → ℝ}
    (hcont : Continuous F_H)
    (hfac : ∀ U : Link4D N → G, F_G U = F_H (fun e ↦ carrierOnto L (U e))) :
    ymExpect4D G L.carrier.wilsonPlaq β N F_G =
      ymExpect4D (carrierRange L) (carrierRangeGaugeCarrier L).wilsonPlaq β N F_H := by
  have heq : F_G = fun U : Link4D N → G ↦ F_H (fun e ↦ carrierOnto L (U e)) := funext hfac
  rw [heq]
  exact ymExpect4D_eq_carrierRange_of_aestronglyMeasurable L β N hcont.aestronglyMeasurable

/-- Exact `fieldMean` pushforward for any site observable factoring continuously through
    `carrierOnto L`. -/
theorem fieldMean_eq_carrierRange_of_factor
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ_G : Site4D N → (Link4D N → G) → ℝ}
    {φ_H : Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont0 : Continuous (φ_H 0))
    (hfac0 : ∀ U : Link4D N → G, φ_G 0 U = φ_H 0 (fun e ↦ carrierOnto L (U e))) :
    fieldMean L.carrier.wilsonPlaq β N φ_G =
      fieldMean (carrierRangeGaugeCarrier L).wilsonPlaq β N φ_H :=
  ymExpect4D_eq_carrierRange L β N hcont0 hfac0

/-- Exact `fieldMean` equality for `plaqCubeCellField` on `G` and `carrierRange L`. -/
theorem fieldMean_plaqCubeCellField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    fieldMean L.carrier.wilsonPlaq β N (plaqCubeCellField L.carrier.wilsonPlaq) =
      fieldMean (carrierRangeGaugeCarrier L).wilsonPlaq β N
        (plaqCubeCellField (carrierRangeGaugeCarrier L).wilsonPlaq) :=
  fieldMean_eq_carrierRange_of_factor L β N
    (continuous_plaqCubeCellField (continuous_matrixPlaq L) 0)
    (fun U ↦ (plaqCubeCellField_carrierOnto L 0 U).symm)

/-- **CQ1d (`rescaledCubeField_carrierOnto`):**
    The deterministically rescaled centered hypercube observable `rescaledCubeField` on `(G, L)`
    coincides pointwise with the pullback of `rescaledCubeField` on `carrierRangeGaugeCarrier L`
    along `carrierOnto L` at every `(Z, β, N, x, U)`. -/
theorem rescaledCubeField_carrierOnto
    (L : IsCompactConnectedSimpleLieGroup G) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (U : Link4D N → G) :
    rescaledCubeField (carrierRangeGaugeCarrier L) Z β N x (fun e ↦ carrierOnto L (U e)) =
      rescaledCubeField L.carrier Z β N x U := by
  unfold rescaledCubeField aff
  rw [plaqCubeCellField_carrierOnto L x U, fieldMean_plaqCubeCellField_eq_carrierRange L β N]

/-- Exact `siteCorrSites` equality for any site observable factoring continuously through
    `carrierOnto L`. -/
theorem siteCorrSites_eq_carrierRange_of_factor
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ_G : Site4D N → (Link4D N → G) → ℝ}
    {φ_H : Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ y : Site4D N, Continuous (φ_H y))
    (hfac : ∀ (y : Site4D N) (U : Link4D N → G), φ_G y U = φ_H y (fun e ↦ carrierOnto L (U e)))
    (n : ℕ) (σ : Fin n → Site4D N) :
    siteCorrSites L.carrier.wilsonPlaq β N φ_G n σ =
      siteCorrSites (carrierRangeGaugeCarrier L).wilsonPlaq β N φ_H n σ := by
  unfold siteCorrSites
  refine ymExpect4D_eq_carrierRange L β N
    (continuous_finsetProd_real Finset.univ fun i _ ↦ hcont (σ i)) fun U ↦ ?_
  exact Finset.prod_congr rfl fun i _ ↦ hfac (σ i) U

/-- Exact `siteCorr` equality on `SpacetimeN n` for any site observable factoring continuously
    through `carrierOnto L`. -/
theorem siteCorr_eq_carrierRange_of_factor
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ_G : Site4D N → (Link4D N → G) → ℝ}
    {φ_H : Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ y : Site4D N, Continuous (φ_H y))
    (hfac : ∀ (y : Site4D N) (U : Link4D N → G), φ_G y U = φ_H y (fun e ↦ carrierOnto L (U e)))
    (n : ℕ) :
    siteCorr L.carrier.wilsonPlaq β N a φ_G n =
      siteCorr (carrierRangeGaugeCarrier L).wilsonPlaq β N a φ_H n := by
  funext x
  exact siteCorrSites_eq_carrierRange_of_factor L β N hcont hfac n _

/-- Exact `latticeSchwinger` equality as tempered distributions for any site observable factoring
    continuously through `carrierOnto L`. -/
theorem latticeSchwinger_eq_carrierRange_of_factor
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ_G : Site4D N → (Link4D N → G) → ℝ}
    {φ_H : Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ y : Site4D N, Continuous (φ_H y))
    (hfac : ∀ (y : Site4D N) (U : Link4D N → G), φ_G y U = φ_H y (fun e ↦ carrierOnto L (U e)))
    (n : ℕ) :
    latticeSchwinger L.carrier.wilsonPlaq β N a φ_G n =
      latticeSchwinger (carrierRangeGaugeCarrier L).wilsonPlaq β N a φ_H n := by
  ext F
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr,
    siteCorr_eq_carrierRange_of_factor L β N a hcont hfac n]

/-- Exact `latS` off-diagonal family equality for any site observable factoring continuously
    through `carrierOnto L`. -/
theorem latS_eq_carrierRange_of_factor
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ_G : Site4D N → (Link4D N → G) → ℝ}
    {φ_H : Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ y : Site4D N, Continuous (φ_H y))
    (hfac : ∀ (y : Site4D N) (U : Link4D N → G), φ_G y U = φ_H y (fun e ↦ carrierOnto L (U e))) :
    latS L.carrier.wilsonPlaq β N a φ_G =
      latS (carrierRangeGaugeCarrier L).wilsonPlaq β N a φ_H := by
  funext n
  ext F
  simp only [latS_apply, latticeSchwinger_eq_carrierRange_of_factor L β N a hcont hfac n]

/-- Exact `latVar` equality for any site observable factoring continuously through
    `carrierOnto L`. -/
theorem latVar_eq_carrierRange_of_factor
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ_G : Site4D N → (Link4D N → G) → ℝ}
    {φ_H : Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ y : Site4D N, Continuous (φ_H y))
    (hfac : ∀ (y : Site4D N) (U : Link4D N → G), φ_G y U = φ_H y (fun e ↦ carrierOnto L (U e)))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latVar L.carrier.wilsonPlaq β N a φ_G R hR t₀ ht₀ f hf_bdd hf_pos =
      latVar (carrierRangeGaugeCarrier L).wilsonPlaq β N a φ_H R hR t₀ ht₀ f hf_bdd hf_pos := by
  unfold latVar
  rw [latticeSchwinger_eq_carrierRange_of_factor L β N a hcont hfac 2,
    latticeSchwinger_eq_carrierRange_of_factor L β N a hcont hfac 1]

/-- Exact `latticeMixedSiteCorrSites` equality for any tuple of site observables factoring
    continuously through `carrierOnto L`. -/
theorem latticeMixedSiteCorrSites_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (n : ℕ)
    {φs_G : Fin n → Site4D N → (Link4D N → G) → ℝ}
    {φs_H : Fin n → Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ (i : Fin n) (y : Site4D N), Continuous (φs_H i y))
    (hfac : ∀ (i : Fin n) (y : Site4D N) (U : Link4D N → G),
      φs_G i y U = φs_H i y (fun e ↦ carrierOnto L (U e)))
    (σ : Fin n → Site4D N) :
    latticeMixedSiteCorrSites L.carrier.wilsonPlaq β N n φs_G σ =
      latticeMixedSiteCorrSites (carrierRangeGaugeCarrier L).wilsonPlaq β N n φs_H σ := by
  unfold latticeMixedSiteCorrSites
  refine ymExpect4D_eq_carrierRange L β N
    (continuous_finsetProd_real Finset.univ fun i _ ↦ hcont i (σ i)) fun U ↦ ?_
  exact Finset.prod_congr rfl fun i _ ↦ hfac i (σ i) U

/-- Exact `latticeMixedSiteCorr` equality on `SpacetimeN n` for any tuple of site observables
    factoring continuously through `carrierOnto L`. -/
theorem latticeMixedSiteCorr_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ)
    {φs_G : Fin n → Site4D N → (Link4D N → G) → ℝ}
    {φs_H : Fin n → Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ (i : Fin n) (y : Site4D N), Continuous (φs_H i y))
    (hfac : ∀ (i : Fin n) (y : Site4D N) (U : Link4D N → G),
      φs_G i y U = φs_H i y (fun e ↦ carrierOnto L (U e))) :
    latticeMixedSiteCorr L.carrier.wilsonPlaq β N a n φs_G =
      latticeMixedSiteCorr (carrierRangeGaugeCarrier L).wilsonPlaq β N a n φs_H := by
  funext x
  exact latticeMixedSiteCorrSites_eq_carrierRange L β N n hcont hfac _

/-- **CQ1e (`latticeMixedSchwinger_eq_carrierRange`):**
    Exact multi-channel `latticeMixedSchwinger` equality as tempered distributions for any tuple
    of site observables factoring continuously through `carrierOnto L`. -/
theorem latticeMixedSchwinger_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ)
    {φs_G : Fin n → Site4D N → (Link4D N → G) → ℝ}
    {φs_H : Fin n → Site4D N → (Link4D N → carrierRange L) → ℝ}
    (hcont : ∀ (i : Fin n) (y : Site4D N), Continuous (φs_H i y))
    (hfac : ∀ (i : Fin n) (y : Site4D N) (U : Link4D N → G),
      φs_G i y U = φs_H i y (fun e ↦ carrierOnto L (U e))) :
    latticeMixedSchwinger L.carrier.wilsonPlaq β N a n φs_G =
      latticeMixedSchwinger (carrierRangeGaugeCarrier L).wilsonPlaq β N a n φs_H := by
  ext F
  unfold latticeMixedSchwinger
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq β N a n φs_G),
    MemLp.coeFn_toLp
      (memLp_latticeMixedSiteCorr (carrierRangeGaugeCarrier L).wilsonPlaq β N a n φs_H)]
    with x hx₁ hx₂
  rw [hx₁, hx₂, latticeMixedSiteCorr_eq_carrierRange L β N a n hcont hfac]

/-- Exact `siteCorr` equality for `plaqCubeCellField` on `(G, L)` and
    `carrierRangeGaugeCarrier L`. -/
theorem siteCorr_plaqCubeCellField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (n : ℕ) :
    siteCorr L.carrier.wilsonPlaq β N a (plaqCubeCellField L.carrier.wilsonPlaq) n =
      siteCorr (carrierRangeGaugeCarrier L).wilsonPlaq β N a
        (plaqCubeCellField (carrierRangeGaugeCarrier L).wilsonPlaq) n :=
  siteCorr_eq_carrierRange_of_factor L β N a
    (fun y ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) y)
    (fun y U ↦ (plaqCubeCellField_carrierOnto L y U).symm) n

/-- Exact `siteCorr` equality for `rescaledCubeField` on `(G, L)` and
    `carrierRangeGaugeCarrier L`. -/
theorem siteCorr_rescaledCubeField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (n : ℕ) :
    siteCorr L.carrier.wilsonPlaq β N a (rescaledCubeField L.carrier Z β N) n =
      siteCorr (carrierRangeGaugeCarrier L).wilsonPlaq β N a
        (rescaledCubeField (carrierRangeGaugeCarrier L) Z β N) n :=
  siteCorr_eq_carrierRange_of_factor L β N a
    (fun y ↦ cont_aff Z _ (fun z ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) z) y)
    (fun y U ↦ (rescaledCubeField_carrierOnto L Z β N y U).symm) n

/-- Exact `latVar` equality for `plaqCubeCellField` on `(G, L)` and `carrierRangeGaugeCarrier L`. -/
theorem latVar_plaqCubeCellField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latVar L.carrier.wilsonPlaq β N a (plaqCubeCellField L.carrier.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos =
      latVar (carrierRangeGaugeCarrier L).wilsonPlaq β N a
        (plaqCubeCellField (carrierRangeGaugeCarrier L).wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos :=
  latVar_eq_carrierRange_of_factor L β N a
    (fun y ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) y)
    (fun y U ↦ (plaqCubeCellField_carrierOnto L y U).symm)
    R hR t₀ ht₀ f hf_bdd hf_pos

/-- Exact `latVar` equality for `rescaledCubeField` on `(G, L)` and `carrierRangeGaugeCarrier L`. -/
theorem latVar_rescaledCubeField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latVar L.carrier.wilsonPlaq β N a (rescaledCubeField L.carrier Z β N)
        R hR t₀ ht₀ f hf_bdd hf_pos =
      latVar (carrierRangeGaugeCarrier L).wilsonPlaq β N a
        (rescaledCubeField (carrierRangeGaugeCarrier L) Z β N)
        R hR t₀ ht₀ f hf_bdd hf_pos :=
  latVar_eq_carrierRange_of_factor L β N a
    (fun y ↦ cont_aff Z _ (fun z ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) z) y)
    (fun y U ↦ (rescaledCubeField_carrierOnto L Z β N y U).symm)
    R hR t₀ ht₀ f hf_bdd hf_pos

/-- Exact `latticeSchwinger` equality for `plaqCubeCellField` on `(G, L)` and
    `carrierRangeGaugeCarrier L`. -/
theorem latticeSchwinger_plaqCubeCellField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (n : ℕ) :
    latticeSchwinger L.carrier.wilsonPlaq β N a (plaqCubeCellField L.carrier.wilsonPlaq) n =
      latticeSchwinger (carrierRangeGaugeCarrier L).wilsonPlaq β N a
        (plaqCubeCellField (carrierRangeGaugeCarrier L).wilsonPlaq) n :=
  latticeSchwinger_eq_carrierRange_of_factor L β N a
    (fun y ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) y)
    (fun y U ↦ (plaqCubeCellField_carrierOnto L y U).symm) n

/-- Exact `latticeSchwinger` equality for `rescaledCubeField` on `(G, L)` and
    `carrierRangeGaugeCarrier L`. -/
theorem latticeSchwinger_rescaledCubeField_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G) (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (n : ℕ) :
    latticeSchwinger L.carrier.wilsonPlaq β N a (rescaledCubeField L.carrier Z β N) n =
      latticeSchwinger (carrierRangeGaugeCarrier L).wilsonPlaq β N a
        (rescaledCubeField (carrierRangeGaugeCarrier L) Z β N) n :=
  latticeSchwinger_eq_carrierRange_of_factor L β N a
    (fun y ↦ cont_aff Z _ (fun z ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) z) y)
    (fun y U ↦ (rescaledCubeField_carrierOnto L Z β N y U).symm) n

/-- **CQ1f (`rescaledCubeFam_eq_carrierRange`):**
    Exact equality of the off-diagonal lattice Schwinger families `rescaledCubeFam` on `(G, L)`
    and on `carrierRangeGaugeCarrier L` across all schedule rungs `m : ℕ` and arities `n : ℕ`. -/
theorem rescaledCubeFam_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) :
    rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat =
      rescaledCubeFam (carrierRangeGaugeCarrier L) N_lat a_lat β_lat Z_lat := by
  funext m
  exact latS_eq_carrierRange_of_factor L (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (fun y ↦ cont_aff (Z_lat m) _
      (fun z ↦ continuous_plaqCubeCellField (continuous_matrixPlaq L) z) y)
    (fun y U ↦ (rescaledCubeField_carrierOnto L (Z_lat m) (β_lat m) (cube4 (N_lat m)) y U).symm)

/-- **CQ1g (`ursellCumulant4_rescaledCubeFam_eq_carrierRange`):**
    Exact equality of the 4-point connected Ursell cumulant `ursellCumulant4` on `rescaledCubeFam`
    between `(G, L)` and `carrierRangeGaugeCarrier L` at every rung `m` and separated test
    quadruple `T`. -/
theorem ursellCumulant4_rescaledCubeFam_eq_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T =
      ursellCumulant4
        (rescaledCubeFam (carrierRangeGaugeCarrier L) N_lat a_lat β_lat Z_lat m) T := by
  rw [rescaledCubeFam_eq_carrierRange L N_lat a_lat β_lat Z_lat]

/-- **CQ1h (`meshContraction_rescaledCubeFam_iff_carrierRange`):**
    Exact equivalence of `MeshContraction` on `rescaledCubeFam` between `(G, L)` and
    `carrierRangeGaugeCarrier L` at every rate `Δ` and mesh step `δ`. -/
theorem meshContraction_rescaledCubeFam_iff_carrierRange
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (Δ δ : ℝ) :
    MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat) Δ δ ↔
      MeshContraction
        (rescaledCubeFam (carrierRangeGaugeCarrier L) N_lat a_lat β_lat Z_lat) Δ δ := by
  rw [rescaledCubeFam_eq_carrierRange L N_lat a_lat β_lat Z_lat]

end CarrierOntoPushforward

/-!
## Section 2: Asymptotic Transfer of `MeshContraction` Across Off-Diagonal Schwinger Sequences

In Osterwalder–Schrader quantum reconstruction, a positive mass gap `Δ > 0` is detected on discrete
time shifts `n * δ` by `MeshContraction Sk Δ δ`: for every finite linear combination `x` of
positive-time test chains, the connected Euclidean inner product between `x` and its time shift
`shiftLin (n * δ) x` is bounded eventually in `k` by the variance of `x` times `exp(-Δ * n * δ)`
plus a vanishing remainder `e k → 0`.

When two sequences of off-diagonal Schwinger families `Sk₁` and `Sk₂` approach one another
asymptotically (`Sk₁ k n F - Sk₂ k n F → 0` for every arity `n` and off-diagonal test `F`),
bilinearity of `form` forces `form (Sk₂ k) x y - form (Sk₁ k) x y → 0` for every pair `x, y`.
Whenever the vacuum-channel pairing `form (Sk₁ k) x (Finsupp.single vac 1)` is eventually bounded
in `k` — which holds automatically along any convergent Schwinger sequence `Sk₁ k n F → S n F`
as well as along any full lattice sequence satisfying `hoffB` and `N_lat m * a_lat m → ∞` — the
quadratic vacuum-subtraction shift `(form (Sk₁ k) x vac₁)^2 - (form (Sk₂ k) x vac₁)^2` also tends
to `0`, transferring both convergence to `S` and `MeshContraction` with identical `(Δ, δ)`.
-/

section AsymptoticMeshContraction

private lemma tendsto_finsetSum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum := h1.add h2
      rw [add_zero] at hsum
      exact hsum.congr fun k ↦ (Finset.sum_insert ha).symm

private lemma eventually_bdd_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, |f i k| ≤ B) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, |∑ i ∈ s, f i k| ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | insert a s ha ih =>
      obtain ⟨Ba, hBa⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨Bs, hBs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine ⟨Ba + Bs, ?_⟩
      filter_upwards [hBa, hBs] with k hka hks
      rw [Finset.sum_insert ha]
      exact (abs_add_le _ _).trans (add_le_add hka hks)

private lemma sq_sub_sq_tendsto_zero_of_eventually_bdd
    {a b : ℕ → ℝ} {B : ℝ}
    (hbdd : ∀ᶠ k : ℕ in atTop, |a k| ≤ B)
    (hdiff : Tendsto (fun k : ℕ ↦ b k - a k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ (b k) ^ 2 - (a k) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := 2 * max B 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hsmall : ∀ᶠ k : ℕ in atTop, dist (b k - a k) 0 < min 1 (ε / M) :=
    Metric.tendsto_nhds.mp hdiff (min 1 (ε / M)) (lt_min one_pos (div_pos hε hM_pos))
  filter_upwards [hbdd, hsmall] with k hkB hkd
  rw [Real.dist_eq, sub_zero] at hkd ⊢
  have hba1 : |b k - a k| < 1 := hkd.trans_le (min_le_left _ _)
  have hbaε : |b k - a k| < ε / M := hkd.trans_le (min_le_right _ _)
  have haM : |a k| ≤ max B 0 := hkB.trans (le_max_left B 0)
  have hbM : |b k| ≤ max B 0 + 1 := by
    have htri : |b k| ≤ |a k| + |b k - a k| := by
      have hid : b k = a k + (b k - a k) := by ring
      calc |b k| = |a k + (b k - a k)| := congrArg abs hid
        _ ≤ |a k| + |b k - a k| := abs_add_le _ _
    linarith
  have hsum_le : |b k + a k| ≤ M := by
    have htri : |b k + a k| ≤ |b k| + |a k| := abs_add_le _ _
    dsimp [M]
    linarith
  have hfac : |(b k) ^ 2 - (a k) ^ 2| = |b k + a k| * |b k - a k| := by
    have hid : (b k) ^ 2 - (a k) ^ 2 = (b k + a k) * (b k - a k) := by ring
    rw [hid, abs_mul]
  calc |(b k) ^ 2 - (a k) ^ 2|
      = |b k + a k| * |b k - a k| := hfac
    _ ≤ M * |b k - a k| := mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hbaε hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Asymptotic vanishing of `Sk₁ k n F - Sk₂ k n F` transfers pointwise convergence to `S n F`. -/
theorem tendsto_of_asymptotic_schwinger_diff
    {Sk₁ Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0))
    {n : ℕ} {F : OffDiagSchwartzSubmodule n}
    (hconv : Tendsto (fun k : ℕ ↦ Sk₁ k n F) atTop (𝓝 (S n F))) :
    Tendsto (fun k : ℕ ↦ Sk₂ k n F) atTop (𝓝 (S n F)) := by
  have h := hconv.sub (hdiff n F)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

/-- Bilinear `form` differences tend to `0` whenever `Sk₁ k n F - Sk₂ k n F → 0` at every
    `(n, F)`. -/
theorem form_sub_tendsto_zero_of_asymptotic_schwinger_diff
    {Sk₁ Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0))
    (x y : PChain →₀ ℝ) :
    Tendsto (fun k : ℕ ↦ form (Sk₂ k) x y - form (Sk₁ k) x y) atTop (𝓝 0) := by
  have hpair : ∀ P Q : PChain,
      Tendsto (fun k : ℕ ↦ pairVal (Sk₂ k) P Q - pairVal (Sk₁ k) P Q) atTop (𝓝 0) := by
    intro P Q
    have h0 := (hdiff (P.r + Q.r) (timeOrderedOSPairOffDiag P.toChain Q.toChain)).neg
    rw [neg_zero] at h0
    exact h0.congr fun k ↦ by
      unfold pairVal
      ring
  have hkern : ∀ P Q : PChain,
      Tendsto (fun k : ℕ ↦ kern (Sk₂ k) P Q - kern (Sk₁ k) P Q) atTop (𝓝 0) := by
    intro P Q
    have hPQ : Tendsto (fun k : ℕ ↦ (pairVal (Sk₂ k) P Q - pairVal (Sk₁ k) P Q).re)
        atTop (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hpair P Q)
      rwa [Complex.zero_re] at h
    have hQP : Tendsto (fun k : ℕ ↦ (pairVal (Sk₂ k) Q P - pairVal (Sk₁ k) Q P).re)
        atTop (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hpair Q P)
      rwa [Complex.zero_re] at h
    have hsum := (hPQ.add hQP).div_const 2
    rw [add_zero, zero_div] at hsum
    exact hsum.congr fun k ↦ by
      unfold kern
      simp only [Complex.sub_re]
      ring
  have hterm : ∀ P Q : PChain,
      Tendsto (fun k : ℕ ↦ x P * y Q * (kern (Sk₂ k) P Q - kern (Sk₁ k) P Q)) atTop (𝓝 0) := by
    intro P Q
    have hm := (hkern P Q).const_mul (x P * y Q)
    rwa [mul_zero] at hm
  have htot : Tendsto
      (fun k : ℕ ↦ ∑ P ∈ x.support, ∑ Q ∈ y.support,
        x P * y Q * (kern (Sk₂ k) P Q - kern (Sk₁ k) P Q))
      atTop (𝓝 0) :=
    tendsto_finsetSum_zero x.support fun P _ ↦
      tendsto_finsetSum_zero y.support fun Q _ ↦ hterm P Q
  refine htot.congr fun k ↦ ?_
  rw [form_apply, form_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ by ring

/-- **Asymptotic `MeshContraction` Transfer Under Bounded Vacuum Pairing
    (`meshContraction_of_asymptotic_schwinger_diff_of_vac_bdd`):**
    Whenever `Sk₁ k n F - Sk₂ k n F → 0` for all `(n, F)` and `form (Sk₁ k) x (Finsupp.single vac
    1)`
    is eventually bounded for each `x : PChain →₀ ℝ`, `MeshContraction Sk₁ Δ δ` implies
    `MeshContraction Sk₂ Δ δ` at the exact same rate `Δ` and mesh step `δ`. -/
theorem meshContraction_of_asymptotic_schwinger_diff_of_vac_bdd
    {Sk₁ Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0))
    (hbdd : ∀ x : PChain →₀ ℝ, ∃ B : ℝ, ∀ᶠ k : ℕ in atTop,
      |form (Sk₁ k) x (Finsupp.single vac 1)| ≤ B)
    {Δ δ : ℝ}
    (hmesh₁ : MeshContraction Sk₁ Δ δ) :
    MeshContraction Sk₂ Δ δ := by
  intro x n
  obtain ⟨e₁, he₁, hev₁⟩ := hmesh₁ x n
  obtain ⟨B, hB⟩ := hbdd x
  let vac₁ : PChain →₀ ℝ := Finsupp.single vac 1
  let sh : PChain →₀ ℝ := shiftLin ((n : ℝ) * δ) x
  have hf_sh := form_sub_tendsto_zero_of_asymptotic_schwinger_diff hdiff x sh
  have hf_xx := form_sub_tendsto_zero_of_asymptotic_schwinger_diff hdiff x x
  have hf_vac := form_sub_tendsto_zero_of_asymptotic_schwinger_diff hdiff x vac₁
  have hsq_vac := sq_sub_sq_tendsto_zero_of_eventually_bdd hB hf_vac
  let u₁ : ℕ → ℝ := fun k ↦ form (Sk₁ k) x sh - (form (Sk₁ k) x vac₁) ^ 2
  let u₂ : ℕ → ℝ := fun k ↦ form (Sk₂ k) x sh - (form (Sk₂ k) x vac₁) ^ 2
  let v₁ : ℕ → ℝ := fun k ↦ form (Sk₁ k) x x - (form (Sk₁ k) x vac₁) ^ 2
  let v₂ : ℕ → ℝ := fun k ↦ form (Sk₂ k) x x - (form (Sk₂ k) x vac₁) ^ 2
  have hu_diff : Tendsto (fun k : ℕ ↦ |u₂ k - u₁ k|) atTop (𝓝 0) := by
    have hsub := hf_sh.sub hsq_vac
    rw [sub_zero] at hsub
    have habs : Tendsto (fun k : ℕ ↦ |(form (Sk₂ k) x sh - form (Sk₁ k) x sh) -
        ((form (Sk₂ k) x vac₁) ^ 2 - (form (Sk₁ k) x vac₁) ^ 2)|) atTop (𝓝 0) := by
      simpa using hsub.abs
    exact habs.congr fun k ↦ congrArg abs (by dsimp [u₁, u₂]; ring)
  have hv_diff : Tendsto (fun k : ℕ ↦ |v₁ k - v₂ k| * Real.exp (-Δ * ((n : ℝ) * δ)))
      atTop (𝓝 0) := by
    have hsub := (hf_xx.sub hsq_vac).neg
    rw [sub_zero, neg_zero] at hsub
    have habs : Tendsto (fun k : ℕ ↦ |-((form (Sk₂ k) x x - form (Sk₁ k) x x) -
        ((form (Sk₂ k) x vac₁) ^ 2 - (form (Sk₁ k) x vac₁) ^ 2))|) atTop (𝓝 0) := by
      simpa using hsub.abs
    have h1 : Tendsto (fun k : ℕ ↦ |v₁ k - v₂ k|) atTop (𝓝 0) :=
      habs.congr fun k ↦ congrArg abs (by dsimp [v₁, v₂]; ring)
    have hm := h1.mul_const (Real.exp (-Δ * ((n : ℝ) * δ)))
    rwa [zero_mul] at hm
  refine ⟨fun k ↦ e₁ k + |u₂ k - u₁ k| + |v₁ k - v₂ k| * Real.exp (-Δ * ((n : ℝ) * δ)), ?_, ?_⟩
  · have hsum := (he₁.add hu_diff).add hv_diff
    rwa [add_zero, add_zero] at hsum
  · refine hev₁.mono fun k hk ↦ ?_
    have hexp_nn : 0 ≤ Real.exp (-Δ * ((n : ℝ) * δ)) := (Real.exp_pos _).le
    have htri_u : |u₂ k| ≤ |u₁ k| + |u₂ k - u₁ k| := by
      have hid : u₂ k = u₁ k + (u₂ k - u₁ k) := by ring
      calc |u₂ k| = |u₁ k + (u₂ k - u₁ k)| := congrArg abs hid
        _ ≤ |u₁ k| + |u₂ k - u₁ k| := abs_add_le _ _
    have hv_le : (v₁ k - v₂ k) * Real.exp (-Δ * ((n : ℝ) * δ)) ≤
        |v₁ k - v₂ k| * Real.exp (-Δ * ((n : ℝ) * δ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hexp_nn
    change |u₂ k| ≤ v₂ k * Real.exp (-Δ * ((n : ℝ) * δ)) +
      (e₁ k + |u₂ k - u₁ k| + |v₁ k - v₂ k| * Real.exp (-Δ * ((n : ℝ) * δ)))
    have hk' : |u₁ k| ≤ v₁ k * Real.exp (-Δ * ((n : ℝ) * δ)) + e₁ k := hk
    linarith

/-- Pointwise eventual boundedness of `‖Sk₁ k n F‖` transfers `MeshContraction` under asymptotic
    Schwinger agreement. -/
theorem meshContraction_of_asymptotic_schwinger_diff_of_norm_bdd
    {Sk₁ Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0))
    (hnorm : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ‖Sk₁ k n F‖ ≤ B)
    {Δ δ : ℝ}
    (hmesh₁ : MeshContraction Sk₁ Δ δ) :
    MeshContraction Sk₂ Δ δ := by
  refine meshContraction_of_asymptotic_schwinger_diff_of_vac_bdd hdiff (fun x ↦ ?_) hmesh₁
  let vac₁ : PChain →₀ ℝ := Finsupp.single vac 1
  have hterm : ∀ P ∈ x.support, ∀ Q ∈ vac₁.support,
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, |x P * vac₁ Q * kern (Sk₁ k) P Q| ≤ B := by
    intro P _ Q _
    obtain ⟨B₁, hB₁⟩ := hnorm (P.r + Q.r) (timeOrderedOSPairOffDiag P.toChain Q.toChain)
    obtain ⟨B₂, hB₂⟩ := hnorm (Q.r + P.r) (timeOrderedOSPairOffDiag Q.toChain P.toChain)
    refine ⟨|x P * vac₁ Q| * ((max B₁ 0 + max B₂ 0) / 2), ?_⟩
    filter_upwards [hB₁, hB₂] with k hk₁ hk₂
    have hre₁ : |(pairVal (Sk₁ k) P Q).re| ≤ max B₁ 0 :=
      (Complex.abs_re_le_norm _).trans (hk₁.trans (le_max_left B₁ 0))
    have hre₂ : |(pairVal (Sk₁ k) Q P).re| ≤ max B₂ 0 :=
      (Complex.abs_re_le_norm _).trans (hk₂.trans (le_max_left B₂ 0))
    have hk_le : |kern (Sk₁ k) P Q| ≤ (max B₁ 0 + max B₂ 0) / 2 := by
      unfold kern
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (pairVal (Sk₁ k) P Q).re (pairVal (Sk₁ k) Q P).re]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hk_le (abs_nonneg _)
  obtain ⟨Btot, hBtot⟩ := eventually_bdd_finsetSum x.support fun P hP ↦
    eventually_bdd_finsetSum vac₁.support fun Q hQ ↦ hterm P hP Q hQ
  refine ⟨Btot, hBtot.mono fun k hk ↦ ?_⟩
  rwa [form_apply]

/-- **Main Asymptotic `MeshContraction` & Limit Transfer
    (`meshContraction_of_asymptotic_schwinger_diff`):**
    If `Sk₁, Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` satisfy
    `∀ n F, Tendsto (fun k ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0)` and `Sk₁` converges to `S`,
    then:
    1. `Sk₂` converges to the exact same continuum Schwinger family `S` at every `(n, F)`;
    2. `MeshContraction Sk₁ Δ δ` transfers to `MeshContraction Sk₂ Δ δ` with the exact same
       rate `Δ` and mesh step `δ`. -/
theorem meshContraction_of_asymptotic_schwinger_diff
    {Sk₁ Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0))
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F) atTop (𝓝 (S n F))) :
    (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₂ k n F) atTop (𝓝 (S n F))) ∧
    (∀ {Δ δ : ℝ}, MeshContraction Sk₁ Δ δ → MeshContraction Sk₂ Δ δ) := by
  refine ⟨fun n F ↦ tendsto_of_asymptotic_schwinger_diff hdiff (hconv n F), fun {Δ δ} hmesh₁ ↦ ?_⟩
  refine meshContraction_of_asymptotic_schwinger_diff_of_vac_bdd hdiff (fun x ↦ ?_) hmesh₁
  have hlim := form_tendsto hconv x (Finsupp.single vac 1)
  refine ⟨|form S x (Finsupp.single vac 1)| + 1, ?_⟩
  have hnear : ∀ᶠ k : ℕ in atTop,
      dist (form (Sk₁ k) x (Finsupp.single vac 1)) (form S x (Finsupp.single vac 1)) < 1 :=
    Metric.tendsto_nhds.mp hlim 1 one_pos
  refine hnear.mono fun k hk ↦ ?_
  rw [Real.dist_eq] at hk
  have htri : |form (Sk₁ k) x (Finsupp.single vac 1)| ≤
      |form S x (Finsupp.single vac 1)| +
        |form (Sk₁ k) x (Finsupp.single vac 1) - form S x (Finsupp.single vac 1)| := by
    have hid : form (Sk₁ k) x (Finsupp.single vac 1) =
        form S x (Finsupp.single vac 1) +
          (form (Sk₁ k) x (Finsupp.single vac 1) - form S x (Finsupp.single vac 1)) := by ring
    calc |form (Sk₁ k) x (Finsupp.single vac 1)|
        = |form S x (Finsupp.single vac 1) +
            (form (Sk₁ k) x (Finsupp.single vac 1) - form S x (Finsupp.single vac 1))| :=
          congrArg abs hid
      _ ≤ _ := abs_add_le _ _
  linarith

/-- On any lattice sequence satisfying `hIR` (`N_lat m * a_lat m → ∞`) and `hoffB`, every
    off-diagonal evaluation `‖latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F‖` is
    eventually bounded in `m` (prior to extracting any convergent subsequence). -/
theorem eventually_norm_bdd_latS_of_hoffB
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ}
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {C₀ : ℝ}
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
      ‖latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F‖ ≤ B := by
  rcases F.2 with ⟨δ_F, R_F, hδ_F, hR_F, hsep⟩
  set M_F : ℝ := max (C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ_F ^ (-(4 * (n : ℤ) + 3)))) 0
  have hM_nn : 0 ≤ M_F := le_max_right _ _
  have hIR_R : ∀ᶠ m : ℕ in atTop, 4 * R_F ≤ (N_lat m : ℝ) * a_lat m :=
    hIR.eventually_ge_atTop (4 * R_F)
  refine ⟨M_F * ∫ x : SpacetimeN n, ‖F.1 x‖, ?_⟩
  filter_upwards [hIR_R, hoffB n hδ_F] with m hmR hmB
  rw [latS_apply, latticeSchwinger_apply_siteCorr]
  calc ‖∫ x : SpacetimeN n,
        F.1 x * ((siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x : ℝ) : ℂ)‖
      ≤ ∫ x : SpacetimeN n,
          ‖F.1 x * ((siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN n, (M_F * ‖F.1 x‖) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (F.1.integrable.norm.const_mul M_F) (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx0 : F.1 x = 0
        · simp [hx0]
        · obtain ⟨hb, hs⟩ := hsep x hx0
          have hball : x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := by
            intro i
            have hle_R : R_F ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
            exact (hb i).trans (pow_le_pow_left₀ hR_F.le hle_R 2)
          have hcorr : |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤ M_F :=
            (hmB x hs hball).trans (le_max_left _ _)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hcorr (norm_nonneg _)
    _ = M_F * ∫ x : SpacetimeN n, ‖F.1 x‖ := integral_const_mul M_F _

/-- Full-sequence `MeshContraction` transfer from a `latS` family satisfying `hIR` and `hoffB`
    to any asymptotically agreeing family `Sk₂` (prior to subsequence extraction). -/
theorem meshContraction_latS_of_asymptotic_schwinger_diff_of_hoffB
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ}
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {C₀ : ℝ}
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    {Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F - Sk₂ m n F) atTop (𝓝 0))
    {Δ δ : ℝ}
    (hmesh₁ : MeshContraction
      (fun m ↦ latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) Δ δ) :
    MeshContraction Sk₂ Δ δ :=
  meshContraction_of_asymptotic_schwinger_diff_of_norm_bdd hdiff
    (eventually_norm_bdd_latS_of_hoffB N_lat a_lat β_lat hIR φ_lat hoffB) hmesh₁

end AsymptoticMeshContraction

/-!
## Section 3 (`CQ2`): Finite-Central-Cover Neighborhoods, 4D 3-Cube Bianchi Identity, & Sub-Box Lift

Consider a continuous surjective group homomorphism `π : Gc →* H` between compact Hausdorff
topological groups whose kernel `π.ker` is finite and central (`π.ker ≤ Subgroup.center Gc`).
Locally around the identity `1`, `Gc` and `H` look identical, whereas globally on a periodic 4-torus
non-contractible 2-cycles can carry central topological flux (`H²(T⁴; π.ker) ≠ 0`).

On any contractible sub-box `B(L)` (`L μ < N μ` inside `Site4D N`), however, `H²(B(L); π.ker) = 0`
(`box_H2_exact`). When every plaquette holonomy of an `H`-configuration on `B(L)` lies inside a
sufficiently small open neighborhood `π '' V₁` of `1 ∈ H`, the non-abelian 3-cube surface Bianchi
identity combines with centrality of `π.ker` and conjugation-invariance of `V₁` to force the
obstruction 2-cochain `z : BoxPlaq L → π.ker` to be cocycle-free (`d₂ z = 0`). Applying the
explicit Poincaré homotopy `boxHomotopy2` removes `z` by a linkwise `π.ker`-shift, producing a
genuine `Gc`-configuration lifting `U` everywhere on the torus whose plaquette holonomies inside
`B(L)` all belong to `V₁`.
-/

section CentralCoverBianchiAndLift

/-- The 6 basepoint-transported oriented boundary face holonomies of the elementary 3-cube
    `(x, p, q, r)` on the 4D periodic torus `Site4D N`. -/
def cube4DTransportedFace {N : Fin 4 → ℕ} {H : Type*} [Group H]
    (U : Link4D N → H) (x : Site4D N) (p q r : Fin 4) : Fin 6 → H
  | 0 => orientedPlaqHolonomy4D U x p q
  | 1 => U (x, q) * orientedPlaqHolonomy4D U (shiftSite4D x q) p r * (U (x, q))⁻¹
  | 2 => orientedPlaqHolonomy4D U x q r
  | 3 => U (x, r) * (orientedPlaqHolonomy4D U (shiftSite4D x r) p q)⁻¹ * (U (x, r))⁻¹
  | 4 => (orientedPlaqHolonomy4D U x p r)⁻¹
  | 5 => U (x, p) * (orientedPlaqHolonomy4D U (shiftSite4D x p) q r)⁻¹ * (U (x, p))⁻¹

/-- Ordered 6-face non-abelian Bianchi product around the elementary 3-cube `(x, p, q, r)` on
    `Site4D N`. -/
def cube3BianchiProd {N : Fin 4 → ℕ} {H : Type*} [Group H]
    (U : Link4D N → H) (x : Site4D N) (p q r : Fin 4) : H :=
  cube4DTransportedFace U x p q r 0 *
  cube4DTransportedFace U x p q r 1 *
  cube4DTransportedFace U x p q r 2 *
  cube4DTransportedFace U x p q r 3 *
  cube4DTransportedFace U x p q r 4 *
  cube4DTransportedFace U x p q r 5

/-- **Exact 4D Non-Abelian 3-Cube Surface Bianchi Identity (`cube3BianchiProd_eq_one`):**
    In ANY group `H`, for every torus `N`, link configuration `U : Link4D N → H`, basepoint
    `x : Site4D N`, and triple of directions `p, q, r : Fin 4`, every one of the 12 cube links
    cancels telescopically across the 6 transported face holonomies: `cube3BianchiProd U x p q r
    = 1`. -/
theorem cube3BianchiProd_eq_one {N : Fin 4 → ℕ} {H : Type*} [Group H]
    (U : Link4D N → H) (x : Site4D N) (p q r : Fin 4) :
    cube3BianchiProd U x p q r = 1 := by
  let cfg : Cube3DConfig H :=
    { x00 := U (x, p)
      x10 := U (x + Pi.single q 1, p)
      x01 := U (x + Pi.single r 1, p)
      x11 := U (x + Pi.single q 1 + Pi.single r 1, p)
      y00 := U (x, q)
      y10 := U (x + Pi.single p 1, q)
      y01 := U (x + Pi.single r 1, q)
      y11 := U (x + Pi.single p 1 + Pi.single r 1, q)
      z00 := U (x, r)
      z10 := U (x + Pi.single p 1, r)
      z01 := U (x + Pi.single q 1, r)
      z11 := U (x + Pi.single p 1 + Pi.single q 1, r) }
  have hqp : x + Pi.single q 1 + Pi.single p 1 = x + Pi.single p 1 + Pi.single q 1 := by abel
  have hrp : x + Pi.single r 1 + Pi.single p 1 = x + Pi.single p 1 + Pi.single r 1 := by abel
  have hrq : x + Pi.single r 1 + Pi.single q 1 = x + Pi.single q 1 + Pi.single r 1 := by abel
  have hmatch : cube3BianchiProd U x p q r =
      cube3DTransportedFace cfg 0 * cube3DTransportedFace cfg 1 *
      cube3DTransportedFace cfg 2 * cube3DTransportedFace cfg 3 *
      cube3DTransportedFace cfg 4 * cube3DTransportedFace cfg 5 := by
    unfold cube3BianchiProd cube4DTransportedFace orientedPlaqHolonomy4D
      cube3DTransportedFace cube3DFace
    simp only [shiftSite4D_eq_add_single, hqp, hrp, hrq, cfg]
  rw [hmatch]
  exact cube3D_bianchi_identity cfg

/-- Plaquette holonomy on the finite open 4D box `BoxLink L → H`. -/
def openBoxPlaqHol {L : Fin 4 → ℕ} {H : Type*} [Group H]
    (U : BoxLink L → H) (p : BoxPlaq L) : H :=
  let x := p.1.1
  let a := p.1.2.1.1
  let b := p.1.2.1.2
  have hne : a ≠ b := ne_of_lt p.1.2.2
  U (mkBoxLink x a p.2.1) *
  U (mkBoxLink (boxStep x a p.2.1) b (by rw [boxStep_apply_ne x p.2.1 hne.symm]; exact p.2.2)) *
  (U (mkBoxLink (boxStep x b p.2.2) a (by rw [boxStep_apply_ne x p.2.2 hne]; exact p.2.1)))⁻¹ *
  (U (mkBoxLink x b p.2.2))⁻¹

private lemma openBoxPlaqHol_eq_links {L : Fin 4 → ℕ} {H : Type*} [Group H]
    (U : BoxLink L → H) (P : BoxPlaq L) (e1 e2 e3 e4 : BoxLink L)
    (h1 : (P.1.1, P.1.2.1.1) = e1.1)
    (h2 : (boxStep P.1.1 P.1.2.1.1 P.2.1, P.1.2.1.2) = e2.1)
    (h3 : (boxStep P.1.1 P.1.2.1.2 P.2.2, P.1.2.1.1) = e3.1)
    (h4 : (P.1.1, P.1.2.1.2) = e4.1) :
    openBoxPlaqHol U P = U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹ := by
  unfold openBoxPlaqHol
  dsimp only
  have he1 : mkBoxLink P.1.1 P.1.2.1.1 P.2.1 = e1 := Subtype.ext h1
  have he2 : mkBoxLink (boxStep P.1.1 P.1.2.1.1 P.2.1) P.1.2.1.2
      (by rw [boxStep_apply_ne P.1.1 P.2.1 (ne_of_lt P.1.2.2).symm]; exact P.2.2) = e2 :=
    Subtype.ext h2
  have he3 : mkBoxLink (boxStep P.1.1 P.1.2.1.2 P.2.2) P.1.2.1.1
      (by rw [boxStep_apply_ne P.1.1 P.2.2 (ne_of_lt P.1.2.2)]; exact P.2.1) = e3 :=
    Subtype.ext h3
  have he4 : mkBoxLink P.1.1 P.1.2.1.2 P.2.2 = e4 := Subtype.ext h4
  rw [he1, he2, he3, he4]

/-- Exact 6-face non-abelian Bianchi identity on every 3-cube `(x, p, q, r)` of the finite open
    4D box `B(L)`, stated with opaque `BoxPlaq L` witnesses `p0..p5` so rewriting never unfolds
    subtype coordinate proofs. -/
theorem openBox_cube_bianchi_identity {L : Fin 4 → ℕ} {H : Type*} [Group H]
    (U : BoxLink L → H) (x : BoxSite L) {p q r : Fin 4}
    (hpq : p < q) (hqr : q < r)
    (hp : (x p).val < L p) (hq : (x q).val < L q) (hr : (x r).val < L r)
    (p0 p1 p2 p3 p4 p5 : BoxPlaq L)
    (hp0 : p0.1 = (x, ⟨(p, q), hpq⟩))
    (hp1 : p1.1 = (boxStep x q hq, ⟨(p, r), hpq.trans hqr⟩))
    (hp2 : p2.1 = (x, ⟨(q, r), hqr⟩))
    (hp3 : p3.1 = (boxStep x r hr, ⟨(p, q), hpq⟩))
    (hp4 : p4.1 = (x, ⟨(p, r), hpq.trans hqr⟩))
    (hp5 : p5.1 = (boxStep x p hp, ⟨(q, r), hqr⟩)) :
    openBoxPlaqHol U p0 *
    (U (mkBoxLink x q hq) * openBoxPlaqHol U p1 * (U (mkBoxLink x q hq))⁻¹) *
    openBoxPlaqHol U p2 *
    (U (mkBoxLink x r hr) * (openBoxPlaqHol U p3)⁻¹ * (U (mkBoxLink x r hr))⁻¹) *
    (openBoxPlaqHol U p4)⁻¹ *
    (U (mkBoxLink x p hp) * (openBoxPlaqHol U p5)⁻¹ * (U (mkBoxLink x p hp))⁻¹) = 1 := by
  have hpr : p < r := hpq.trans hqr
  have hne_pq : p ≠ q := ne_of_lt hpq
  have hne_qr : q ≠ r := ne_of_lt hqr
  have hne_pr : p ≠ r := ne_of_lt hpr
  have hp_xq : (boxStep x q hq p).val < L p := by rw [boxStep_apply_ne x hq hne_pq]; exact hp
  have hq_xp : (boxStep x p hp q).val < L q := by rw [boxStep_apply_ne x hp hne_pq.symm]; exact hq
  have hr_xp : (boxStep x p hp r).val < L r := by rw [boxStep_apply_ne x hp hne_pr.symm]; exact hr
  have hr_xq : (boxStep x q hq r).val < L r := by rw [boxStep_apply_ne x hq hne_qr.symm]; exact hr
  have hp_xr : (boxStep x r hr p).val < L p := by rw [boxStep_apply_ne x hr hne_pr]; exact hp
  have hq_xr : (boxStep x r hr q).val < L q := by rw [boxStep_apply_ne x hr hne_qr]; exact hq
  have hp_xqr : (boxStep (boxStep x q hq) r hr_xq p).val < L p := by
    rw [boxStep_apply_ne (boxStep x q hq) hr_xq hne_pr]; exact hp_xq
  have hq_xpr : (boxStep (boxStep x p hp) r hr_xp q).val < L q := by
    rw [boxStep_apply_ne (boxStep x p hp) hr_xp hne_qr]; exact hq_xp
  have hr_xpq : (boxStep (boxStep x p hp) q hq_xp r).val < L r := by
    rw [boxStep_apply_ne (boxStep x p hp) hq_xp hne_qr.symm]; exact hr_xp
  let e_x00 : BoxLink L := mkBoxLink x p hp
  let e_x10 : BoxLink L := mkBoxLink (boxStep x q hq) p hp_xq
  let e_x01 : BoxLink L := mkBoxLink (boxStep x r hr) p hp_xr
  let e_x11 : BoxLink L := mkBoxLink (boxStep (boxStep x q hq) r hr_xq) p hp_xqr
  let e_y00 : BoxLink L := mkBoxLink x q hq
  let e_y10 : BoxLink L := mkBoxLink (boxStep x p hp) q hq_xp
  let e_y01 : BoxLink L := mkBoxLink (boxStep x r hr) q hq_xr
  let e_y11 : BoxLink L := mkBoxLink (boxStep (boxStep x p hp) r hr_xp) q hq_xpr
  let e_z00 : BoxLink L := mkBoxLink x r hr
  let e_z10 : BoxLink L := mkBoxLink (boxStep x p hp) r hr_xp
  let e_z01 : BoxLink L := mkBoxLink (boxStep x q hq) r hr_xq
  let e_z11 : BoxLink L := mkBoxLink (boxStep (boxStep x p hp) q hq_xp) r hr_xpq
  let cfg : Cube3DConfig H :=
    { x00 := U e_x00, x10 := U e_x10, x01 := U e_x01, x11 := U e_x11
      y00 := U e_y00, y10 := U e_y10, y01 := U e_y01, y11 := U e_y11
      z00 := U e_z00, z10 := U e_z10, z01 := U e_z01, z11 := U e_z11 }
  have boxStep_congr : ∀ {y₁ y₂ : BoxSite L} {μ₁ μ₂ : Fin 4}
      (hy : y₁ = y₂) (hμ : μ₁ = μ₂)
      (h₁ : (y₁ μ₁).val < L μ₁) (h₂ : (y₂ μ₂).val < L μ₂),
      boxStep y₁ μ₁ h₁ = boxStep y₂ μ₂ h₂ := by
    intro y₁ y₂ μ₁ μ₂ hy hμ h₁ h₂
    cases hy; cases hμ; rfl
  have h01 : p0.1.1 = x := congrArg Prod.fst hp0
  have h02a : p0.1.2.1.1 = p := congrArg (fun u ↦ u.2.1.1) hp0
  have h02b : p0.1.2.1.2 = q := congrArg (fun u ↦ u.2.1.2) hp0
  have hP0 := openBoxPlaqHol_eq_links U p0 e_x00 e_y10 e_x10 e_y00
    (Prod.ext h01 h02a)
    (Prod.ext (boxStep_congr h01 h02a p0.2.1 hp) h02b)
    (Prod.ext (boxStep_congr h01 h02b p0.2.2 hq) h02a)
    (Prod.ext h01 h02b)
  have h11 : p1.1.1 = boxStep x q hq := congrArg Prod.fst hp1
  have h12a : p1.1.2.1.1 = p := congrArg (fun u ↦ u.2.1.1) hp1
  have h12b : p1.1.2.1.2 = r := congrArg (fun u ↦ u.2.1.2) hp1
  have hP1 := openBoxPlaqHol_eq_links U p1 e_x10 e_z11 e_x11 e_z01
    (Prod.ext h11 h12a)
    (Prod.ext ((boxStep_congr h11 h12a p1.2.1 hp_xq).trans (boxStep_comm x hne_pq.symm hq hp)) h12b)
    (Prod.ext (boxStep_congr h11 h12b p1.2.2 hr_xq) h12a)
    (Prod.ext h11 h12b)
  have h21 : p2.1.1 = x := congrArg Prod.fst hp2
  have h22a : p2.1.2.1.1 = q := congrArg (fun u ↦ u.2.1.1) hp2
  have h22b : p2.1.2.1.2 = r := congrArg (fun u ↦ u.2.1.2) hp2
  have hP2 := openBoxPlaqHol_eq_links U p2 e_y00 e_z01 e_y01 e_z00
    (Prod.ext h21 h22a)
    (Prod.ext (boxStep_congr h21 h22a p2.2.1 hq) h22b)
    (Prod.ext (boxStep_congr h21 h22b p2.2.2 hr) h22a)
    (Prod.ext h21 h22b)
  have h31 : p3.1.1 = boxStep x r hr := congrArg Prod.fst hp3
  have h32a : p3.1.2.1.1 = p := congrArg (fun u ↦ u.2.1.1) hp3
  have h32b : p3.1.2.1.2 = q := congrArg (fun u ↦ u.2.1.2) hp3
  have hP3 := openBoxPlaqHol_eq_links U p3 e_x01 e_y11 e_x11 e_y01
    (Prod.ext h31 h32a)
    (Prod.ext ((boxStep_congr h31 h32a p3.2.1 hp_xr).trans (boxStep_comm x hne_pr.symm hr hp)) h32b)
    (Prod.ext ((boxStep_congr h31 h32b p3.2.2 hq_xr).trans (boxStep_comm x hne_qr.symm hr hq)) h32a)
    (Prod.ext h31 h32b)
  have h41 : p4.1.1 = x := congrArg Prod.fst hp4
  have h42a : p4.1.2.1.1 = p := congrArg (fun u ↦ u.2.1.1) hp4
  have h42b : p4.1.2.1.2 = r := congrArg (fun u ↦ u.2.1.2) hp4
  have hP4 := openBoxPlaqHol_eq_links U p4 e_x00 e_z10 e_x01 e_z00
    (Prod.ext h41 h42a)
    (Prod.ext (boxStep_congr h41 h42a p4.2.1 hp) h42b)
    (Prod.ext (boxStep_congr h41 h42b p4.2.2 hr) h42a)
    (Prod.ext h41 h42b)
  have h51 : p5.1.1 = boxStep x p hp := congrArg Prod.fst hp5
  have h52a : p5.1.2.1.1 = q := congrArg (fun u ↦ u.2.1.1) hp5
  have h52b : p5.1.2.1.2 = r := congrArg (fun u ↦ u.2.1.2) hp5
  have hP5 := openBoxPlaqHol_eq_links U p5 e_y10 e_z11 e_y11 e_z10
    (Prod.ext h51 h52a)
    (Prod.ext (boxStep_congr h51 h52a p5.2.1 hq_xp) h52b)
    (Prod.ext (boxStep_congr h51 h52b p5.2.2 hr_xp) h52a)
    (Prod.ext h51 h52b)
  rw [hP0, hP1, hP2, hP3, hP4, hP5]
  exact cube3D_bianchi_identity cfg

section TopologicalGroupCoverLemmas

/-- Any continuous surjective homomorphism `π : Gc →* H` from a compact group `Gc` onto a Hausdorff
    group `H` is an open map (`IsOpenMap π`). -/
theorem isOpenMap_of_continuous_surjective_hom
    {Gc H : Type*} [Group Gc] [TopologicalSpace Gc] [IsTopologicalGroup Gc] [CompactSpace Gc]
    [Group H] [TopologicalSpace H] [T2Space H]
    (π : Gc →* H) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    IsOpenMap π := by
  intro V hV
  set V_sat : Set Gc := ⋃ k ∈ (π.ker : Set Gc), (fun g : Gc ↦ g * k) '' V
  have hV_sat_open : IsOpen V_sat :=
    isOpen_biUnion fun k _ ↦ (Homeomorph.mulRight k).isOpenMap V hV
  have hpre_eq : π ⁻¹' (π '' V) = V_sat := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, V_sat, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hxV, hxπ⟩
      refine ⟨x⁻¹ * g, ?_, x, hxV, by group⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hxπ, inv_mul_cancel]
    · rintro ⟨k, hk, x, hxV, rfl⟩
      refine ⟨x, hxV, ?_⟩
      rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]
  have hcompl_closed : IsClosed ((π '' V)ᶜ) := by
    have himg : π '' (V_satᶜ) = (π '' V)ᶜ := by
      rw [← hpre_eq]
      ext h
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hh
        obtain ⟨g, rfl⟩ := hπ_surj h
        exact ⟨g, hh, rfl⟩
    rw [← himg]
    exact (hV_sat_open.isClosed_compl.isCompact.image hπ_cont).isClosed
  exact isClosed_compl_iff.mp hcompl_closed

private lemma exists_symm_open_mul_subset
    {Gc : Type*} [Group Gc] [TopologicalSpace Gc] [IsTopologicalGroup Gc]
    {W : Set Gc} (hW_open : IsOpen W) (h1W : (1 : Gc) ∈ W) :
    ∃ U : Set Gc, IsOpen U ∧ (1 : Gc) ∈ U ∧ (∀ x ∈ U, x⁻¹ ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, x * y ∈ W := by
  have hmul_open : IsOpen ((fun p : Gc × Gc ↦ p.1 * p.2) ⁻¹' W) :=
    hW_open.preimage (continuous_fst.mul continuous_snd)
  have h11 : ((1 : Gc), (1 : Gc)) ∈ (fun p : Gc × Gc ↦ p.1 * p.2) ⁻¹' W := by
    simpa using h1W
  obtain ⟨A, B, hA, hB, h1A, h1B, hAB⟩ := isOpen_prod_iff.mp hmul_open 1 1 h11
  let C : Set Gc := A ∩ B
  have hC : IsOpen C := hA.inter hB
  have h1C : (1 : Gc) ∈ C := ⟨h1A, h1B⟩
  let U : Set Gc := C ∩ {x : Gc | x⁻¹ ∈ C}
  refine ⟨U, hC.inter (hC.preimage continuous_inv), ⟨h1C, by simpa using h1C⟩,
    fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩, fun x hx y hy ↦ ?_⟩
  exact hAB (Set.mk_mem_prod hx.1.1 hy.1.2)

/-- In any compact topological group `Gc`, every open neighborhood `W` of `1` contains an open,
    symmetric, conjugation-invariant neighborhood `V` of `1`. -/
theorem exists_conjInvariant_symm_open_nhds_one
    {Gc : Type*} [Group Gc] [TopologicalSpace Gc] [IsTopologicalGroup Gc] [CompactSpace Gc]
    {W : Set Gc} (hW_open : IsOpen W) (h1W : (1 : Gc) ∈ W) :
    ∃ V : Set Gc, IsOpen V ∧ (1 : Gc) ∈ V ∧ V ⊆ W ∧
      (∀ x ∈ V, x⁻¹ ∈ V) ∧ (∀ (g : Gc) {x : Gc}, x ∈ V → g * x * g⁻¹ ∈ V) := by
  let f : Gc × Gc → Gc := fun p ↦ p.1 * p.2 * p.1⁻¹
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have hpre_open : IsOpen (f ⁻¹' W) := hW_open.preimage hf
  have hslice : ∀ g : Gc, ∃ (A B : Set Gc),
      IsOpen A ∧ IsOpen B ∧ g ∈ A ∧ (1 : Gc) ∈ B ∧ A ×ˢ B ⊆ f ⁻¹' W := by
    intro g
    have hg1 : (g, (1 : Gc)) ∈ f ⁻¹' W := by
      change g * 1 * g⁻¹ ∈ W
      simpa using h1W
    obtain ⟨A, B, hA, hB, hgA, h1B, hAB⟩ := isOpen_prod_iff.mp hpre_open g 1 hg1
    exact ⟨A, B, hA, hB, hgA, h1B, hAB⟩
  choose A B hA_open hB_open hgA h1B hAB using hslice
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover A hA_open
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, hgA g⟩)
  let U₀ : Set Gc := ⋂ g ∈ s, B g
  have hU₀_open : IsOpen U₀ := isOpen_biInter_finset fun g _ ↦ hB_open g
  have h1U₀ : (1 : Gc) ∈ U₀ := Set.mem_biInter fun g _ ↦ h1B g
  let U₁ : Set Gc := U₀ ∩ {y : Gc | y⁻¹ ∈ U₀}
  have hU₁_open : IsOpen U₁ := hU₀_open.inter (hU₀_open.preimage continuous_inv)
  have h1U₁ : (1 : Gc) ∈ U₁ := ⟨h1U₀, by simpa using h1U₀⟩
  have hconj_W : ∀ (g : Gc) {y : Gc}, y ∈ U₁ → g * y * g⁻¹ ∈ W := by
    intro g y hy
    obtain ⟨g₀, hg₀s, hgg₀⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ g))
    have hyB : y ∈ B g₀ := Set.mem_iInter₂.mp hy.1 g₀ hg₀s
    exact hAB g₀ (Set.mk_mem_prod hgg₀ hyB)
  let V : Set Gc := ⋃ g : Gc, (fun y : Gc ↦ g * y * g⁻¹) '' U₁
  have hV_open : IsOpen V := isOpen_iUnion fun g ↦
    ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenMap U₁ hU₁_open
  refine ⟨V, hV_open, ?_, ?_, ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨1, 1, h1U₁, by group⟩
  · rintro x ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩
    exact hconj_W g hy
  · rintro x ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩
    refine Set.mem_iUnion.mpr ⟨g, y⁻¹, ⟨hy.2, by simpa using hy.1⟩, by group⟩
  · rintro h x ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩
    refine Set.mem_iUnion.mpr ⟨h * g, y, hy, by group⟩

/-- **CQ2a (`exists_finite_ker_small_field_neighborhoods`):**
    For any compact Hausdorff groups `Gc, H` and continuous surjective homomorphism `π : Gc →* H`
    with `(π.ker : Set Gc).Finite`, there exist open symmetric identity neighborhoods `V₁, V₆ ⊆ Gc`
    and a local continuous lift `locLift : H → Gc` on the open identity neighborhood `π '' V₁`
    such that:
    1. `1 ∈ V₁`, `V₁` is symmetric and conjugation-invariant (`∀ g : Gc, ∀ x ∈ V₁, g * x * g⁻¹ ∈
    V₁`),
       and `V₁ ⊆ V₆`;
    2. `1 ∈ V₆`, `V₆` is symmetric, every 6-fold product `x₁ * x₂ * x₃ * x₄ * x₅ * x₆` of elements
       of `V₁` lies in `V₆`, and `V₆ ∩ (π.ker : Set Gc) = {1}`;
    3. `π` is injective on all pairwise products `V₁ * V₁` (hence injective on `V₁`);
    4. `π '' V₁` is an open identity neighborhood in `H`, `ContinuousOn locLift (π '' V₁)`,
       `locLift 1 = 1`, and for every `u ∈ π '' V₁`, `locLift u` is the unique `w ∈ V₁` with
       `π w = u` (preserving inverses and `Gc`-conjugation). -/
theorem exists_finite_ker_small_field_neighborhoods
    {Gc H : Type*} [Group Gc] [TopologicalSpace Gc] [IsTopologicalGroup Gc]
    [CompactSpace Gc] [T2Space Gc]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (π : Gc →* H) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hker_fin : (π.ker : Set Gc).Finite) :
    ∃ (V₁ V₆ : Set Gc) (locLift : H → Gc),
      IsOpen V₁ ∧ (1 : Gc) ∈ V₁ ∧ (∀ x ∈ V₁, x⁻¹ ∈ V₁) ∧
      (∀ (g : Gc) {x : Gc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁) ∧
      IsOpen V₆ ∧ (1 : Gc) ∈ V₆ ∧ (∀ x ∈ V₆, x⁻¹ ∈ V₆) ∧
      (∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
        x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆) ∧
      V₆ ∩ (π.ker : Set Gc) = {(1 : Gc)} ∧
      (∀ a₁ ∈ V₁, ∀ a₂ ∈ V₁, ∀ b₁ ∈ V₁, ∀ b₂ ∈ V₁,
        π (a₁ * a₂) = π (b₁ * b₂) → a₁ * a₂ = b₁ * b₂) ∧
      IsOpen (π '' V₁) ∧ (1 : H) ∈ π '' V₁ ∧
      ContinuousOn locLift (π '' V₁) ∧ locLift 1 = 1 ∧
      (∀ u ∈ π '' V₁, locLift u ∈ V₁ ∧ π (locLift u) = u ∧
        (∀ w ∈ V₁, π w = u ↔ w = locLift u) ∧
        u⁻¹ ∈ π '' V₁ ∧ locLift u⁻¹ = (locLift u)⁻¹ ∧
        ∀ g : Gc, π g * u * (π g)⁻¹ ∈ π '' V₁ ∧
          locLift (π g * u * (π g)⁻¹) = g * locLift u * g⁻¹) := by
  classical
  have hdiff_fin : ((π.ker : Set Gc) \ {(1 : Gc)}).Finite :=
    hker_fin.subset Set.sdiff_subset
  let W₀ : Set Gc := (((π.ker : Set Gc) \ {(1 : Gc)})ᶜ)
  have hW₀_open : IsOpen W₀ := hdiff_fin.isClosed.isOpen_compl
  have h1W₀ : (1 : Gc) ∈ W₀ := by simp [W₀]
  let V₆ : Set Gc := W₀ ∩ {x : Gc | x⁻¹ ∈ W₀}
  have hV₆_open : IsOpen V₆ := hW₀_open.inter (hW₀_open.preimage continuous_inv)
  have h1V₆ : (1 : Gc) ∈ V₆ := ⟨h1W₀, by simpa using h1W₀⟩
  have hV₆_symm : ∀ x ∈ V₆, x⁻¹ ∈ V₆ := fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩
  have hV₆_ker : V₆ ∩ (π.ker : Set Gc) = {(1 : Gc)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzV, hzK⟩
      by_contra hne
      exact hzV.1 ⟨hzK, hne⟩
    · rintro rfl
      exact ⟨h1V₆, π.ker.one_mem⟩
  obtain ⟨U₄, hU₄_open, h1U₄, _, hU₄_mul⟩ := exists_symm_open_mul_subset hV₆_open h1V₆
  obtain ⟨U₂, hU₂_open, h1U₂, _, hU₂_mul⟩ := exists_symm_open_mul_subset hU₄_open h1U₄
  obtain ⟨U₁, hU₁_open, h1U₁, _, hU₁_mul⟩ := exists_symm_open_mul_subset hU₂_open h1U₂
  obtain ⟨V₁, hV₁_open, h1V₁, hV₁_sub, hV₁_symm, hV₁_conj⟩ :=
    exists_conjInvariant_symm_open_nhds_one hU₁_open h1U₁
  have hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆ := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ x₅ hx₅ x₆ hx₆
    have p12 : x₁ * x₂ ∈ U₂ := hU₁_mul x₁ (hV₁_sub hx₁) x₂ (hV₁_sub hx₂)
    have p34 : x₃ * x₄ ∈ U₂ := hU₁_mul x₃ (hV₁_sub hx₃) x₄ (hV₁_sub hx₄)
    have p56 : x₅ * x₆ ∈ U₂ := hU₁_mul x₅ (hV₁_sub hx₅) x₆ (hV₁_sub hx₆)
    have p1234 : (x₁ * x₂) * (x₃ * x₄) ∈ U₄ := hU₂_mul _ p12 _ p34
    have p561 : (x₅ * x₆) * 1 ∈ U₄ := by
      rw [mul_one]
      simpa using hU₂_mul _ p56 1 h1U₂
    rw [mul_one] at p561
    have h6 : ((x₁ * x₂) * (x₃ * x₄)) * (x₅ * x₆) ∈ V₆ := hU₄_mul _ p1234 _ p561
    simpa [mul_assoc] using h6
  have hinj2 : ∀ a₁ ∈ V₁, ∀ a₂ ∈ V₁, ∀ b₁ ∈ V₁, ∀ b₂ ∈ V₁,
      π (a₁ * a₂) = π (b₁ * b₂) → a₁ * a₂ = b₁ * b₂ := by
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hπeq
    have hk_mem : (a₁ * a₂)⁻¹ * (b₁ * b₂) ∈ (π.ker : Set Gc) := by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hπeq, inv_mul_cancel]
    have hV_mem : (a₁ * a₂)⁻¹ * (b₁ * b₂) ∈ V₆ := by
      have hid : (a₁ * a₂)⁻¹ * (b₁ * b₂) = a₂⁻¹ * a₁⁻¹ * b₁ * b₂ * 1 * 1 := by group
      rw [hid]
      exact hprod6 _ (hV₁_symm a₂ ha₂) _ (hV₁_symm a₁ ha₁) b₁ hb₁ b₂ hb₂ 1 h1V₁ 1 h1V₁
    have h1eq : (a₁ * a₂)⁻¹ * (b₁ * b₂) = 1 :=
      Set.mem_singleton_iff.mp (hV₆_ker ▸ ⟨hV_mem, hk_mem⟩)
    exact inv_mul_eq_one.mp h1eq
  have hinj1 : ∀ w₁ ∈ V₁, ∀ w₂ ∈ V₁, π w₁ = π w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ h
    have := hinj2 w₁ hw₁ 1 h1V₁ w₂ hw₂ 1 h1V₁ (by simpa using h)
    simpa using this
  have hopen_map : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  have hπV₁_open : IsOpen (π '' V₁) := hopen_map V₁ hV₁_open
  have h1_πV₁ : (1 : H) ∈ π '' V₁ := ⟨1, h1V₁, map_one π⟩
  let locLift : H → Gc := fun u ↦ if hu : u ∈ π '' V₁ then Classical.choose hu else 1
  have hloc_spec : ∀ u ∈ π '' V₁, locLift u ∈ V₁ ∧ π (locLift u) = u := by
    intro u hu
    dsimp [locLift]
    simp only [hu, ↓reduceDIte]
    exact Classical.choose_spec hu
  have hloc_uniq : ∀ u ∈ π '' V₁, ∀ w ∈ V₁, π w = u ↔ w = locLift u := by
    intro u hu w hw
    constructor
    · intro hπw
      exact hinj1 w hw (locLift u) (hloc_spec u hu).1 (hπw.trans (hloc_spec u hu).2.symm)
    · rintro rfl
      exact (hloc_spec u hu).2
  have hloc_1 : locLift 1 = 1 := ((hloc_uniq 1 h1_πV₁ 1 h1V₁).mp (map_one π)).symm
  have hloc_cont : ContinuousOn locLift (π '' V₁) := by
    rw [continuousOn_open_iff hπV₁_open]
    intro O hO
    have heq : π '' V₁ ∩ locLift ⁻¹' O = π '' (O ∩ V₁) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hu, hluO⟩
        exact ⟨locLift u, ⟨hluO, (hloc_spec u hu).1⟩, (hloc_spec u hu).2⟩
      · rintro ⟨w, ⟨hwO, hwV₁⟩, rfl⟩
        have hmem : π w ∈ π '' V₁ := ⟨w, hwV₁, rfl⟩
        have hw_eq : w = locLift (π w) := (hloc_uniq (π w) hmem w hwV₁).mp rfl
        exact ⟨hmem, hw_eq ▸ hwO⟩
    rw [heq]
    exact hopen_map (O ∩ V₁) (hO.inter hV₁_open)
  refine ⟨V₁, V₆, locLift, hV₁_open, h1V₁, hV₁_symm, hV₁_conj,
    hV₆_open, h1V₆, hV₆_symm, hprod6, hV₆_ker, hinj2, hπV₁_open, h1_πV₁,
    hloc_cont, hloc_1, fun u hu ↦ ?_⟩
  refine ⟨(hloc_spec u hu).1, (hloc_spec u hu).2, hloc_uniq u hu, ?_, ?_, ?_⟩
  · exact ⟨(locLift u)⁻¹, hV₁_symm _ (hloc_spec u hu).1, by rw [map_inv, (hloc_spec u hu).2]⟩
  · have hu_inv : u⁻¹ ∈ π '' V₁ :=
      ⟨(locLift u)⁻¹, hV₁_symm _ (hloc_spec u hu).1, by rw [map_inv, (hloc_spec u hu).2]⟩
    exact ((hloc_uniq u⁻¹ hu_inv (locLift u)⁻¹ (hV₁_symm _ (hloc_spec u hu).1)).mp
      (by rw [map_inv, (hloc_spec u hu).2])).symm
  · intro g
    have hconj_V₁ : g * locLift u * g⁻¹ ∈ V₁ := hV₁_conj g (hloc_spec u hu).1
    have hconj_π : π (g * locLift u * g⁻¹) = π g * u * (π g)⁻¹ := by
      rw [map_mul, map_mul, map_inv, (hloc_spec u hu).2]
    have hmem_c : π g * u * (π g)⁻¹ ∈ π '' V₁ := ⟨g * locLift u * g⁻¹, hconj_V₁, hconj_π⟩
    exact ⟨hmem_c, ((hloc_uniq _ hmem_c _ hconj_V₁).mp hconj_π).symm⟩

end TopologicalGroupCoverLemmas

section SubBoxLift

private lemma center_comm_elem {Gc : Type*} [Group Gc] {z : Gc}
    (hz : z ∈ Subgroup.center Gc) (g : Gc) :
    z * g = g * z :=
  (Subgroup.mem_center_iff.mp hz g).symm

/-- **CQ2b (`cq2_openBox_small_plaquette_lift`):**
    On any finite open 4D box `B(L)` (`L : Fin 4 → ℕ`), let `π : Gc →* H` be a surjective group
    homomorphism with central kernel `π.ker ≤ Subgroup.center Gc`, and let `V₁, V₆ ⊆ Gc` satisfy
    the small-field neighborhood conditions (`1 ∈ V₁`, `V₁` symmetric & conjugation-invariant,
    6-fold products of `V₁` inside `V₆`, `V₆ ∩ π.ker = {1}`).
    Then for EVERY `H`-configuration `U : BoxLink L → H` with `∀ p : BoxPlaq L, openBoxPlaqHol U
    p ∈ π '' V₁`:
    1. There exists `U_lift : BoxLink L → Gc` such that `∀ e, π (U_lift e) = U e` and
       `∀ p, openBoxPlaqHol U_lift p ∈ V₁`;
    2. Any two such lifts `U_lift1, U_lift2` have identical plaquette holonomies on `BoxPlaq L`
    and differ
       by a unique origin-pinned `π.ker`-valued site gauge transformation on `BoxSite L` (`H¹ =
       0`). -/
theorem cq2_openBox_small_plaquette_lift
    {Gc H : Type*} [Group Gc] [Group H]
    (π : Gc →* H) (hπ_surj : Function.Surjective π)
    (hker_cent : π.ker ≤ Subgroup.center Gc)
    {V₁ V₆ : Set Gc}
    (h1V₁ : (1 : Gc) ∈ V₁)
    (hV₁_symm : ∀ x ∈ V₁, x⁻¹ ∈ V₁)
    (hV₁_conj : ∀ (g : Gc) {x : Gc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁)
    (hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆)
    (hV₆_ker : ∀ z ∈ π.ker, z ∈ V₆ → z = 1)
    (L : Fin 4 → ℕ)
    (U : BoxLink L → H)
    (hsmall : ∀ p : BoxPlaq L, openBoxPlaqHol U p ∈ π '' V₁) :
    (∃ U_lift : BoxLink L → Gc,
      (∀ e : BoxLink L, π (U_lift e) = U e) ∧
      (∀ p : BoxPlaq L, openBoxPlaqHol U_lift p ∈ V₁)) ∧
    (∀ U_lift1 U_lift2 : BoxLink L → Gc,
      (∀ e : BoxLink L, π (U_lift1 e) = U e) →
      (∀ p : BoxPlaq L, openBoxPlaqHol U_lift1 p ∈ V₁) →
      (∀ e : BoxLink L, π (U_lift2 e) = U e) →
      (∀ p : BoxPlaq L, openBoxPlaqHol U_lift2 p ∈ V₁) →
      (∀ p : BoxPlaq L, openBoxPlaqHol U_lift1 p = openBoxPlaqHol U_lift2 p) ∧
      ∃! g_z : BoxSite L → π.ker,
        g_z (boxOrigin L) = 1 ∧
        ∀ e : BoxLink L,
          U_lift2 e = (g_z e.1.1).1 * U_lift1 e * ((g_z (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) := by
  let instCommKer : CommGroup π.ker :=
    { (inferInstance : Group π.ker) with
      mul_comm := fun a b ↦ Subtype.ext (center_comm_elem (hker_cent a.2) b.1) }
  have hinj_V₁ : ∀ w₁ ∈ V₁, ∀ w₂ ∈ V₁, π w₁ = π w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hπeq
    have hk : w₁⁻¹ * w₂ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπeq, inv_mul_cancel]
    have h6 : w₁⁻¹ * w₂ ∈ V₆ := by
      have hid : w₁⁻¹ * w₂ = w₁⁻¹ * w₂ * 1 * 1 * 1 * 1 := by group
      rw [hid]
      exact hprod6 _ (hV₁_symm w₁ hw₁) w₂ hw₂ 1 h1V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁
    exact inv_mul_eq_one.mp (hV₆_ker _ hk h6)
  -- Helper: twisting a link configuration by a ker-valued 1-cochain multiplies openBoxPlaqHol by
  -- boxD1
  have hplaq_twist : ∀ (W : BoxLink L → Gc) (η : BoxLink L → Additive π.ker) (p : BoxPlaq L),
      openBoxPlaqHol (fun e ↦ (Additive.toMul (η e)).1 * W e) p =
        (Additive.toMul (boxD1 L (Additive π.ker) η p)).1 * openBoxPlaqHol W p := by
    intro W η ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
    have hne : a ≠ b := ne_of_lt hab
    dsimp only [openBoxPlaqHol, boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    let e_xa := mkBoxLink x a ha
    let e_xab := mkBoxLink (boxStep x a ha) b (by rw [boxStep_apply_ne x ha hne.symm]; exact hb)
    let e_xba := mkBoxLink (boxStep x b hb) a (by rw [boxStep_apply_ne x hb hne]; exact ha)
    let e_xb := mkBoxLink x b hb
    set z1 : Gc := (Additive.toMul (η e_xa)).1
    set z2 : Gc := (Additive.toMul (η e_xab)).1
    set z3 : Gc := (Additive.toMul (η e_xba)).1
    set z4 : Gc := (Additive.toMul (η e_xb)).1
    have hz1 : z1 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (η e_xa)).2
    have hz2 : z2 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (η e_xab)).2
    have hz3 : z3 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (η e_xba)).2
    have hz4 : z4 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (η e_xb)).2
    have hco : (Additive.toMul
        ((η e_xab - η e_xb) - (η e_xba - η e_xa))).1 = z1 * z2 * z3⁻¹ * z4⁻¹ := by
      simp only [toMul_sub, div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      dsimp only [z1, z2, z3, z4]
      have h1 : z2 * z4⁻¹ * (z3 * z1⁻¹)⁻¹ = z2 * z4⁻¹ * z1 * z3⁻¹ := by group
      rw [h1]
      calc z2 * z4⁻¹ * z1 * z3⁻¹
          = z2 * (z4⁻¹ * z1) * z3⁻¹ := by group
        _ = z2 * (z1 * z4⁻¹) * z3⁻¹ := by rw [← center_comm_elem hz1 z4⁻¹]
        _ = (z2 * z1) * (z4⁻¹ * z3⁻¹) := by group
        _ = (z1 * z2) * (z3⁻¹ * z4⁻¹) := by
            rw [← center_comm_elem hz1 z2, center_comm_elem (Subgroup.inv_mem _ hz3) z4⁻¹]
        _ = z1 * z2 * z3⁻¹ * z4⁻¹ := by group
    rw [hco]
    change (z1 * W e_xa) * (z2 * W e_xab) * (z3 * W e_xba)⁻¹ * (z4 * W e_xb)⁻¹ =
      (z1 * z2 * z3⁻¹ * z4⁻¹) * (W e_xa * W e_xab * (W e_xba)⁻¹ * (W e_xb)⁻¹)
    calc (z1 * W e_xa) * (z2 * W e_xab) * (z3 * W e_xba)⁻¹ * (z4 * W e_xb)⁻¹
        = z1 * (W e_xa * z2) * W e_xab * ((W e_xba)⁻¹ * z3⁻¹) * ((W e_xb)⁻¹ * z4⁻¹) := by group
      _ = z1 * (z2 * W e_xa) * W e_xab * (z3⁻¹ * (W e_xba)⁻¹) * (z4⁻¹ * (W e_xb)⁻¹) := by
          rw [← center_comm_elem hz2 (W e_xa),
            ← center_comm_elem (Subgroup.inv_mem _ hz3) (W e_xba)⁻¹,
            ← center_comm_elem (Subgroup.inv_mem _ hz4) (W e_xb)⁻¹]
      _ = z1 * z2 * ((W e_xa * W e_xab) * z3⁻¹) * (W e_xba)⁻¹ * z4⁻¹ * (W e_xb)⁻¹ := by group
      _ = z1 * z2 * (z3⁻¹ * (W e_xa * W e_xab)) * (W e_xba)⁻¹ * z4⁻¹ * (W e_xb)⁻¹ := by
          rw [← center_comm_elem (Subgroup.inv_mem _ hz3) (W e_xa * W e_xab)]
      _ = z1 * z2 * z3⁻¹ * ((W e_xa * W e_xab * (W e_xba)⁻¹) * z4⁻¹) * (W e_xb)⁻¹ := by group
      _ = z1 * z2 * z3⁻¹ * (z4⁻¹ * (W e_xa * W e_xab * (W e_xba)⁻¹)) * (W e_xb)⁻¹ := by
          rw [← center_comm_elem (Subgroup.inv_mem _ hz4) (W e_xa * W e_xab * (W e_xba)⁻¹)]
      _ = (z1 * z2 * z3⁻¹ * z4⁻¹) * (W e_xa * W e_xab * (W e_xba)⁻¹ * (W e_xb)⁻¹) := by group
  constructor
  · -- Part 1: Existence of U_lift
    choose U_lift0 hU_lift0 using fun e : BoxLink L ↦ hπ_surj (U e)
    choose w hwV₁ hwπ using fun p : BoxPlaq L ↦ hsmall p
    have hπ_plaq0 : ∀ p : BoxPlaq L, π (openBoxPlaqHol U_lift0 p) = openBoxPlaqHol U p := by
      intro ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
      dsimp only [openBoxPlaqHol]
      simp only [map_mul, map_inv, hU_lift0]
    have hz_ker : ∀ p : BoxPlaq L, openBoxPlaqHol U_lift0 p * (w p)⁻¹ ∈ π.ker := by
      intro p
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_plaq0 p, hwπ p, mul_inv_cancel]
    let z : BoxPlaq L → Additive π.ker := fun p ↦
      Additive.ofMul ⟨openBoxPlaqHol U_lift0 p * (w p)⁻¹, hz_ker p⟩
    have hP_decomp : ∀ p : BoxPlaq L,
        openBoxPlaqHol U_lift0 p = (Additive.toMul (z p)).1 * w p := by
      intro p
      change openBoxPlaqHol U_lift0 p = (openBoxPlaqHol U_lift0 p * (w p)⁻¹) * w p
      group
    -- Prove d₂ z = 0 using openBox_cube_bianchi_identity + centrality + V₆ ∩ ker = {1}
    have hcoc : boxD2 L (Additive π.ker) z = 0 := by
      funext c
      rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
      have hpr : p < r := hpq.trans hqr
      let plPQ : Plane4D := ⟨(p, q), hpq⟩
      let plPR : Plane4D := ⟨(p, r), hpr⟩
      let plQR : Plane4D := ⟨(q, r), hqr⟩
      let p0 := mkBoxPlaq x plPQ hp hq
      let p1 := mkBoxPlaq (boxStep x q hq) plPR
        (by rw [boxStep_apply_ne x hq (ne_of_lt hpq)]; exact hp)
        (by rw [boxStep_apply_ne x hq (ne_of_lt hqr).symm]; exact hr)
      let p2 := mkBoxPlaq x plQR hq hr
      let p3 := mkBoxPlaq (boxStep x r hr) plPQ
        (by rw [boxStep_apply_ne x hr (ne_of_lt hpr)]; exact hp)
        (by rw [boxStep_apply_ne x hr (ne_of_lt hqr)]; exact hq)
      let p4 := mkBoxPlaq x plPR hp hr
      let p5 := mkBoxPlaq (boxStep x p hp) plQR
        (by rw [boxStep_apply_ne x hp (ne_of_lt hpq).symm]; exact hq)
        (by rw [boxStep_apply_ne x hp (ne_of_lt hpr).symm]; exact hr)
      have hbianchi := openBox_cube_bianchi_identity U_lift0 x hpq hqr hp hq hr
        p0 p1 p2 p3 p4 p5 rfl rfl rfl rfl rfl rfl
      rw [hP_decomp p0, hP_decomp p1, hP_decomp p2, hP_decomp p3,
        hP_decomp p4, hP_decomp p5] at hbianchi
      set z0 : Gc := (Additive.toMul (z p0)).1
      set z1 : Gc := (Additive.toMul (z p1)).1
      set z2 : Gc := (Additive.toMul (z p2)).1
      set z3 : Gc := (Additive.toMul (z p3)).1
      set z4 : Gc := (Additive.toMul (z p4)).1
      set z5 : Gc := (Additive.toMul (z p5)).1
      set gq : Gc := U_lift0 (mkBoxLink x q hq)
      set gr : Gc := U_lift0 (mkBoxLink x r hr)
      set gp : Gc := U_lift0 (mkBoxLink x p hp)
      set u0 : Gc := w p0
      set u1 : Gc := gq * w p1 * gq⁻¹
      set u2 : Gc := w p2
      set u3 : Gc := gr * (w p3)⁻¹ * gr⁻¹
      set u4 : Gc := (w p4)⁻¹
      set u5 : Gc := gp * (w p5)⁻¹ * gp⁻¹
      have hz0 : z0 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (z p0)).2
      have hz1 : z1 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (z p1)).2
      have hz2 : z2 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (z p2)).2
      have hz3 : z3 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (z p3)).2
      have hz4 : z4 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (z p4)).2
      have hz5 : z5 ∈ Subgroup.center Gc := hker_cent (Additive.toMul (z p5)).2
      have hf1 : gq * (z1 * w p1) * gq⁻¹ = z1 * u1 := by
        dsimp [u1]
        calc gq * (z1 * w p1) * gq⁻¹ = (gq * z1) * w p1 * gq⁻¹ := by group
          _ = (z1 * gq) * w p1 * gq⁻¹ := by rw [← center_comm_elem hz1 gq]
          _ = z1 * (gq * w p1 * gq⁻¹) := by group
      have hf3 : gr * (z3 * w p3)⁻¹ * gr⁻¹ = z3⁻¹ * u3 := by
        dsimp [u3]
        have hi : (z3 * w p3)⁻¹ = z3⁻¹ * (w p3)⁻¹ := by
          calc (z3 * w p3)⁻¹ = (w p3)⁻¹ * z3⁻¹ := by group
            _ = z3⁻¹ * (w p3)⁻¹ := (center_comm_elem (Subgroup.inv_mem _ hz3) (w p3)⁻¹).symm
        rw [hi]
        calc gr * (z3⁻¹ * (w p3)⁻¹) * gr⁻¹ = (gr * z3⁻¹) * (w p3)⁻¹ * gr⁻¹ := by group
          _ = (z3⁻¹ * gr) * (w p3)⁻¹ * gr⁻¹ := by
            rw [← center_comm_elem (Subgroup.inv_mem _ hz3) gr]
          _ = z3⁻¹ * (gr * (w p3)⁻¹ * gr⁻¹) := by group
      have hf4 : (z4 * w p4)⁻¹ = z4⁻¹ * u4 := by
        dsimp [u4]
        calc (z4 * w p4)⁻¹ = (w p4)⁻¹ * z4⁻¹ := by group
          _ = z4⁻¹ * (w p4)⁻¹ := (center_comm_elem (Subgroup.inv_mem _ hz4) (w p4)⁻¹).symm
      have hf5 : gp * (z5 * w p5)⁻¹ * gp⁻¹ = z5⁻¹ * u5 := by
        dsimp [u5]
        have hi : (z5 * w p5)⁻¹ = z5⁻¹ * (w p5)⁻¹ := by
          calc (z5 * w p5)⁻¹ = (w p5)⁻¹ * z5⁻¹ := by group
            _ = z5⁻¹ * (w p5)⁻¹ := (center_comm_elem (Subgroup.inv_mem _ hz5) (w p5)⁻¹).symm
        rw [hi]
        calc gp * (z5⁻¹ * (w p5)⁻¹) * gp⁻¹ = (gp * z5⁻¹) * (w p5)⁻¹ * gp⁻¹ := by group
          _ = (z5⁻¹ * gp) * (w p5)⁻¹ * gp⁻¹ := by
            rw [← center_comm_elem (Subgroup.inv_mem _ hz5) gp]
          _ = z5⁻¹ * (gp * (w p5)⁻¹ * gp⁻¹) := by group
      rw [hf1, hf3, hf4, hf5] at hbianchi
      have hpull : (z0 * u0) * (z1 * u1) * (z2 * u2) * (z3⁻¹ * u3) * (z4⁻¹ * u4) * (z5⁻¹ * u5) =
          (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹) * (u0 * u1 * u2 * u3 * u4 * u5) := by
        calc (z0 * u0) * (z1 * u1) * (z2 * u2) * (z3⁻¹ * u3) * (z4⁻¹ * u4) * (z5⁻¹ * u5)
            = z0 * (u0 * z1) * u1 * (z2 * u2) * (z3⁻¹ * u3) * (z4⁻¹ * u4) * (z5⁻¹ * u5) := by group
          _ = z0 * z1 * ((u0 * u1) * z2) * u2 * (z3⁻¹ * u3) * (z4⁻¹ * u4) * (z5⁻¹ * u5) := by
              rw [← center_comm_elem hz1 u0]; group
          _ = z0 * z1 * z2 * ((u0 * u1 * u2) * z3⁻¹) * u3 * (z4⁻¹ * u4) * (z5⁻¹ * u5) := by
              rw [← center_comm_elem hz2 (u0 * u1)]; group
          _ = z0 * z1 * z2 * z3⁻¹ * ((u0 * u1 * u2 * u3) * z4⁻¹) * u4 * (z5⁻¹ * u5) := by
              rw [← center_comm_elem (Subgroup.inv_mem _ hz3) (u0 * u1 * u2)]; group
          _ = z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * ((u0 * u1 * u2 * u3 * u4) * z5⁻¹) * u5 := by
              rw [← center_comm_elem (Subgroup.inv_mem _ hz4) (u0 * u1 * u2 * u3)]; group
          _ = (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹) * (u0 * u1 * u2 * u3 * u4 * u5) := by
              rw [← center_comm_elem (Subgroup.inv_mem _ hz5) (u0 * u1 * u2 * u3 * u4)]; group
      rw [hpull] at hbianchi
      have hd2_add : boxD2 L (Additive π.ker) z ⟨(x, ⟨(p, q, r), ⟨hpq, hqr⟩⟩), ⟨hp, hq, hr⟩⟩ =
          -(z p0 + z p1 + z p2 - z p3 - z p4 - z p5) := by
        dsimp only [boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, p0, p1, p2, p3, p4, p5]
        abel
      have hd2_val : (Additive.toMul
          (boxD2 L (Additive π.ker) z ⟨(x, ⟨(p, q, r), ⟨hpq, hqr⟩⟩), ⟨hp, hq, hr⟩⟩)).1 =
          u0 * u1 * u2 * u3 * u4 * u5 := by
        rw [hd2_add]
        have hto : (Additive.toMul (-(z p0 + z p1 + z p2 - z p3 - z p4 - z p5))).1 =
            (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹)⁻¹ := by
          simp only [toMul_neg, toMul_sub, toMul_add, div_eq_mul_inv, Subgroup.coe_mul,
            Subgroup.coe_inv]
          dsimp only [z0, z1, z2, z3, z4, z5]
        rw [hto]
        exact inv_eq_of_mul_eq_one_right hbianchi
      have hu_V₆ : u0 * u1 * u2 * u3 * u4 * u5 ∈ V₆ :=
        hprod6 u0 (hwV₁ p0) u1 (hV₁_conj gq (hwV₁ p1)) u2 (hwV₁ p2)
          u3 (hV₁_conj gr (hV₁_symm _ (hwV₁ p3))) u4 (hV₁_symm _ (hwV₁ p4))
          u5 (hV₁_conj gp (hV₁_symm _ (hwV₁ p5)))
      have hker_mem := (Additive.toMul
        (boxD2 L (Additive π.ker) z ⟨(x, ⟨(p, q, r), ⟨hpq, hqr⟩⟩), ⟨hp, hq, hr⟩⟩)).2
      have hval1 : (Additive.toMul
          (boxD2 L (Additive π.ker) z ⟨(x, ⟨(p, q, r), ⟨hpq, hqr⟩⟩), ⟨hp, hq, hr⟩⟩)).1 = 1 :=
        hV₆_ker _ hker_mem (hd2_val ▸ hu_V₆)
      exact Additive.toMul.injective (Subtype.ext hval1)
    let ζ : BoxLink L → Additive π.ker := -boxHomotopy2 z
    let U_lift : BoxLink L → Gc := fun e ↦ (Additive.toMul (ζ e)).1 * U_lift0 e
    refine ⟨U_lift, fun e ↦ ?_, fun p ↦ ?_⟩
    · dsimp [U_lift]
      rw [map_mul, MonoidHom.mem_ker.mp (Additive.toMul (ζ e)).2, one_mul, hU_lift0 e]
    · have hexact : boxD1 L (Additive π.ker) ζ = -z := by
        dsimp [ζ]
        rw [map_neg, box_H2_exact z hcoc]
      have hpl := hplaq_twist U_lift0 ζ p
      change openBoxPlaqHol U_lift p = _ at hpl
      rw [hexact] at hpl
      have hcancel : (Additive.toMul ((-z) p)).1 * openBoxPlaqHol U_lift0 p = w p := by
        rw [hP_decomp p]
        change ((Additive.toMul (z p)).1)⁻¹ * ((Additive.toMul (z p)).1 * w p) = w p
        group
      rw [hpl, hcancel]
      exact hwV₁ p
  · -- Part 2: Uniqueness up to origin-pinned ker-valued gauge transformation (H¹ = 0)
    intro U_lift1 U_lift2 hπ₁ hV₁₁ hπ₂ hV₁₂
    have hplaq_eq : ∀ p : BoxPlaq L, openBoxPlaqHol U_lift1 p = openBoxPlaqHol U_lift2 p := by
      intro p
      refine hinj_V₁ _ (hV₁₁ p) _ (hV₁₂ p) ?_
      rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
      dsimp only [openBoxPlaqHol]
      simp only [map_mul, map_inv, hπ₁, hπ₂]
    refine ⟨hplaq_eq, ?_⟩
    have hη_ker : ∀ e : BoxLink L, U_lift2 e * (U_lift1 e)⁻¹ ∈ π.ker := by
      intro e
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπ₂ e, hπ₁ e, mul_inv_cancel]
    let η : BoxLink L → Additive π.ker := fun e ↦
      Additive.ofMul ⟨U_lift2 e * (U_lift1 e)⁻¹, hη_ker e⟩
    have hU₂_eq : ∀ e : BoxLink L, U_lift2 e = (Additive.toMul (η e)).1 * U_lift1 e := by
      intro e
      change U_lift2 e = (U_lift2 e * (U_lift1 e)⁻¹) * U_lift1 e
      group
    have hd1_zero : boxD1 L (Additive π.ker) η = 0 := by
      funext p
      have htw := hplaq_twist U_lift1 η p
      have heq_fn : (fun e ↦ (Additive.toMul (η e)).1 * U_lift1 e) = U_lift2 :=
        funext fun e ↦ (hU₂_eq e).symm
      rw [heq_fn, ← hplaq_eq p] at htw
      have h1 : (Additive.toMul (boxD1 L (Additive π.ker) η p)).1 = 1 := by
        have hm : (Additive.toMul (boxD1 L (Additive π.ker) η p)).1 * openBoxPlaqHol U_lift1 p =
            1 * openBoxPlaqHol U_lift1 p := by
          rw [one_mul]
          exact htw.symm
        exact mul_right_cancel hm
      exact Additive.toMul.injective (Subtype.ext h1)
    let f₀ : BoxSite L → Additive π.ker := -boxHomotopy1 η
    let g₀ : BoxSite L → π.ker := fun x ↦ Additive.toMul (f₀ x)
    have hf₀_orig : g₀ (boxOrigin L) = 1 := by
      apply Subtype.ext
      change (Additive.toMul (-(boxHomotopy1 η (boxOrigin L)))).1 = 1
      have hz0 : boxHomotopy1 η (boxOrigin L) = 0 := by
        simp [boxHomotopy1, axisH1, boxOrigin]
      rw [hz0, neg_zero]
      rfl
    have hg₀_gauge : ∀ e : BoxLink L,
        U_lift2 e = (g₀ e.1.1).1 * U_lift1 e * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ := by
      intro e
      have hd0 : boxD0 L (Additive π.ker) f₀ e = -η e := by
        dsimp [f₀]
        rw [map_neg, box_H1_exact η hd1_zero]
        rfl
      have hstep_val : (g₀ e.1.1).1 * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ =
          (Additive.toMul (η e)).1 := by
        have hsub : f₀ e.1.1 - f₀ (boxStep e.1.1 e.1.2 e.2) = η e := by
          have := congrArg Neg.neg hd0
          dsimp [boxD0] at this
          abel_nf at this ⊢
          exact this
        rw [← hsub, toMul_sub, div_eq_mul_inv]
        rfl
      have hc : U_lift1 e * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ =
          ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ * U_lift1 e :=
        (center_comm_elem (Subgroup.inv_mem _ (hker_cent (g₀ _).2)) (U_lift1 e)).symm
      calc U_lift2 e = (Additive.toMul (η e)).1 * U_lift1 e := hU₂_eq e
        _ = ((g₀ e.1.1).1 * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) * U_lift1 e := by rw [hstep_val]
        _ = (g₀ e.1.1).1 * (((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ * U_lift1 e) := by group
        _ = (g₀ e.1.1).1 * (U_lift1 e * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) := by rw [← hc]
        _ = (g₀ e.1.1).1 * U_lift1 e * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ := by group
    refine ⟨g₀, ⟨hf₀_orig, hg₀_gauge⟩, ?_⟩
    rintro g₁ ⟨hg₁_orig, hg₁_gauge⟩
    funext x
    let f₁ : BoxSite L → Additive π.ker := fun y ↦ Additive.ofMul (g₁ y)
    have hd0_eq : boxD0 L (Additive π.ker) f₁ = boxD0 L (Additive π.ker) f₀ := by
      funext e
      have h1 := hg₁_gauge e
      have h0 := hg₀_gauge e
      have hc1 : U_lift1 e * ((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ =
          ((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ * U_lift1 e :=
        (center_comm_elem (Subgroup.inv_mem _ (hker_cent (g₁ _).2)) (U_lift1 e)).symm
      have hc0 : U_lift1 e * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ =
          ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ * U_lift1 e :=
        (center_comm_elem (Subgroup.inv_mem _ (hker_cent (g₀ _).2)) (U_lift1 e)).symm
      have heq_mul : ((g₁ e.1.1).1 * ((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) * U_lift1 e =
          ((g₀ e.1.1).1 * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) * U_lift1 e := by
        calc ((g₁ e.1.1).1 * ((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) * U_lift1 e
            = (g₁ e.1.1).1 * (((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ * U_lift1 e) := by group
          _ = (g₁ e.1.1).1 * U_lift1 e * ((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ := by
            rw [← hc1]; group
          _ = U_lift2 e := (h1).symm
          _ = (g₀ e.1.1).1 * U_lift1 e * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ := h0
          _ = (g₀ e.1.1).1 * (((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ * U_lift1 e) := by
            rw [mul_assoc, hc0]
          _ = ((g₀ e.1.1).1 * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹) * U_lift1 e := by group
      have heq_z : (g₁ e.1.1).1 * ((g₁ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ =
          (g₀ e.1.1).1 * ((g₀ (boxStep e.1.1 e.1.2 e.2)).1)⁻¹ :=
        mul_right_cancel heq_mul
      have hinv_eq : g₁ (boxStep e.1.1 e.1.2 e.2) * (g₁ e.1.1)⁻¹ =
          g₀ (boxStep e.1.1 e.1.2 e.2) * (g₀ e.1.1)⁻¹ := by
        apply Subtype.ext
        have hcomm1 := center_comm_elem (Subgroup.inv_mem _ (hker_cent (g₁ e.1.1).2))
          (g₁ (boxStep e.1.1 e.1.2 e.2)).1
        have hcomm0 := center_comm_elem (Subgroup.inv_mem _ (hker_cent (g₀ e.1.1).2))
          (g₀ (boxStep e.1.1 e.1.2 e.2)).1
        have hi := congrArg Inv.inv heq_z
        simpa [_root_.mul_inv_rev, inv_inv, ← hcomm1, ← hcomm0] using hi
      change f₁ (boxStep e.1.1 e.1.2 e.2) - f₁ e.1.1 =
        f₀ (boxStep e.1.1 e.1.2 e.2) - f₀ e.1.1
      have h1f : f₁ (boxStep e.1.1 e.1.2 e.2) - f₁ e.1.1 =
          Additive.ofMul (g₁ (boxStep e.1.1 e.1.2 e.2) * (g₁ e.1.1)⁻¹) := by
        dsimp [f₁]
        rw [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul]
      have h0f : f₀ (boxStep e.1.1 e.1.2 e.2) - f₀ e.1.1 =
          Additive.ofMul (g₀ (boxStep e.1.1 e.1.2 e.2) * (g₀ e.1.1)⁻¹) := by
        have hg₀_def : ∀ y, f₀ y = Additive.ofMul (g₀ y) := fun _ ↦ rfl
        rw [hg₀_def, hg₀_def, sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul]
      rw [h1f, h0f, hinv_eq]
    have hhom1 := box_homotopy_deg0 f₁ x
    have hhom0 := box_homotopy_deg0 f₀ x
    rw [hd0_eq, hhom0] at hhom1
    have horig_eq : f₁ (boxOrigin L) = f₀ (boxOrigin L) := by
      dsimp [f₁]
      rw [hg₁_orig, ← hf₀_orig]
      rfl
    rw [horig_eq] at hhom1
    have hfx : f₁ x = f₀ x := sub_left_inj.mp hhom1.symm
    exact congrArg Additive.toMul hfx

/-- Canonical site embedding `subBoxSite x₀ y` of `BoxSite L` (`y_μ ∈ {0, ..., L_μ}`) into the
    4D periodic torus `Site4D N` anchored at `x₀ : Site4D N`. -/
def subBoxSite {N L : Fin 4 → ℕ} (x₀ : Site4D N) (y : BoxSite L) : Site4D N :=
  fun μ ↦ x₀ μ + ((y μ).val : ZMod (N μ))

/-- Canonical link embedding of `BoxLink L` into `Link4D N` anchored at `x₀ : Site4D N`. -/
def subBoxLink {N L : Fin 4 → ℕ} (x₀ : Site4D N) (e : BoxLink L) : Link4D N :=
  (subBoxSite x₀ e.1.1, e.1.2)

lemma subBoxSite_boxStep {N L : Fin 4 → ℕ} (x₀ : Site4D N) (y : BoxSite L)
    (μ : Fin 4) (h : (y μ).val < L μ) :
    subBoxSite x₀ (boxStep y μ h) = shiftSite4D (subBoxSite x₀ y) μ := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [subBoxSite, boxStep_apply_self, shiftSite4D, Function.update_self, Nat.cast_add,
      Nat.cast_one, add_assoc]
  · simp [subBoxSite, boxStep_apply_ne y h hν, shiftSite4D, hν]

lemma subBoxSite_injective {N L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hLN : ∀ μ : Fin 4, L μ < N μ) (x₀ : Site4D N) :
    Function.Injective (subBoxSite (L := L) x₀) := by
  intro y₁ y₂ heq
  funext μ
  have h1 := congrFun heq μ
  dsimp [subBoxSite] at h1
  have hcast : ((y₁ μ).val : ZMod (N μ)) = ((y₂ μ).val : ZMod (N μ)) := add_left_cancel h1
  have hlt1 : (y₁ μ).val < N μ := Nat.lt_of_lt_of_le (y₁ μ).isLt (Nat.succ_le_of_lt (hLN μ))
  have hlt2 : (y₂ μ).val < N μ := Nat.lt_of_lt_of_le (y₂ μ).isLt (Nat.succ_le_of_lt (hLN μ))
  have hval : (y₁ μ).val = (y₂ μ).val := by
    have v1 := ZMod.val_natCast_of_lt hlt1
    have v2 := ZMod.val_natCast_of_lt hlt2
    rw [← v1, ← v2, hcast]
  exact Fin.ext hval

lemma subBoxLink_injective {N L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hLN : ∀ μ : Fin 4, L μ < N μ) (x₀ : Site4D N) :
    Function.Injective (subBoxLink (L := L) x₀) := by
  intro e₁ e₂ heq
  have heq' : (subBoxSite x₀ e₁.1.1, e₁.1.2) = (subBoxSite x₀ e₂.1.1, e₂.1.2) := heq
  have hs : e₁.1.1 = e₂.1.1 := subBoxSite_injective hLN x₀ (Prod.mk.inj heq').1
  exact Subtype.ext (Prod.ext hs (Prod.mk.inj heq').2)

/-- **CQ2c (`cq2_torus_subBox_small_plaquette_lift`):**
    Let `Gc, H` be compact Hausdorff groups and `π : Gc →* H` a continuous surjective homomorphism
    with finite central kernel (`π.ker ≤ Subgroup.center Gc`, `(π.ker : Set Gc).Finite`), equipped
    with `(V₁, V₆, locLift)` from `exists_finite_ker_small_field_neighborhoods`.
    For ANY torus `N : Fin 4 → ℕ`, sub-box dimensions `L : Fin 4 → ℕ` with `∀ μ, L μ < N μ`
    (so the sub-box `[0, L_0] × ⋯ × [0, L_3]` embeds without periodic wraparound), anchor site
    `x₀ : Site4D N`, and `H`-configuration `U : Link4D N → H` whose plaquettes inside `B(L)` lie
    in `π '' V₁`:
    there exists a global `Gc`-configuration `U_lift : Link4D N → Gc` lifting `U` on EVERY link
    of the
    torus (`∀ e : Link4D N, π (U_lift e) = U e`) such that on EVERY oriented plaquette `(y, μ, ν)`
    inside the sub-box (`(y μ).val < L μ`, `(y ν).val < L ν`),
    `orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν = locLift (orientedPlaqHolonomy4D U
    (subBoxSite x₀ y) μ ν) ∈ V₁`! -/
theorem cq2_torus_subBox_small_plaquette_lift
    {Gc H : Type*} [Group Gc] [Group H]
    (π : Gc →* H) (hπ_surj : Function.Surjective π)
    (hker_cent : π.ker ≤ Subgroup.center Gc)
    {V₁ V₆ : Set Gc} {locLift : H → Gc}
    (h1V₁ : (1 : Gc) ∈ V₁)
    (hV₁_symm : ∀ x ∈ V₁, x⁻¹ ∈ V₁)
    (hV₁_conj : ∀ (g : Gc) {x : Gc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁)
    (hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆)
    (hV₆_ker : ∀ z ∈ π.ker, z ∈ V₆ → z = 1)
    (hloc_1 : locLift 1 = 1)
    (hloc_uniq : ∀ u ∈ π '' V₁, ∀ w ∈ V₁, π w = u ↔ w = locLift u)
    {N L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hLN : ∀ μ : Fin 4, L μ < N μ)
    (x₀ : Site4D N)
    (U : Link4D N → H)
    (hsmall : ∀ (y : BoxSite L) (μ ν : Fin 4),
      (y μ).val < L μ → (y ν).val < L ν →
      orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν ∈ π '' V₁) :
    ∃ U_lift : Link4D N → Gc,
      (∀ e : Link4D N, π (U_lift e) = U e) ∧
      ∀ (y : BoxSite L) (μ ν : Fin 4),
        (y μ).val < L μ → (y ν).val < L ν →
        orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν ∈ V₁ ∧
        orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν =
          locLift (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν) := by
  classical
  let U_box : BoxLink L → H := fun e ↦ U (subBoxLink x₀ e)
  have hopen_eq : ∀ (W : Link4D N → H) (p : BoxPlaq L),
      openBoxPlaqHol (fun e ↦ W (subBoxLink x₀ e)) p =
        orientedPlaqHolonomy4D W (subBoxSite x₀ p.1.1) p.1.2.1.1 p.1.2.1.2 := by
    intro W ⟨⟨y, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
    dsimp only [openBoxPlaqHol, subBoxLink, mkBoxLink, orientedPlaqHolonomy4D]
    rw [subBoxSite_boxStep, subBoxSite_boxStep]
  have hsmall_box : ∀ p : BoxPlaq L, openBoxPlaqHol U_box p ∈ π '' V₁ := by
    intro p
    rw [hopen_eq U p]
    exact hsmall p.1.1 p.1.2.1.1 p.1.2.1.2 p.2.1 p.2.2
  obtain ⟨⟨U_box_lift, hπ_box, hV₁_box⟩, _⟩ := cq2_openBox_small_plaquette_lift
    π hπ_surj hker_cent h1V₁ hV₁_symm hV₁_conj hprod6 hV₆_ker L U_box hsmall_box
  choose U_out_lift hU_out_lift using fun e : Link4D N ↦ hπ_surj (U e)
  let U_lift : Link4D N → Gc := fun e ↦
    if h : ∃ eb : BoxLink L, subBoxLink x₀ eb = e then U_box_lift (Classical.choose h)
    else U_out_lift e
  have hU_on_box_lift : ∀ eb : BoxLink L, U_lift (subBoxLink x₀ eb) = U_box_lift eb := by
    intro eb
    have hex : ∃ eb' : BoxLink L, subBoxLink x₀ eb' = subBoxLink x₀ eb := ⟨eb, rfl⟩
    dsimp [U_lift]
    simp only [hex, ↓reduceDIte]
    have hinj := subBoxLink_injective hLN x₀ (Classical.choose_spec hex)
    rw [hinj]
  have hU_pi_lift : ∀ e : Link4D N, π (U_lift e) = U e := by
    intro e
    dsimp [U_lift]
    by_cases h : ∃ eb : BoxLink L, subBoxLink x₀ eb = e
    · simp only [h, ↓reduceDIte, hπ_box (Classical.choose h)]
      dsimp [U_box]
      rw [Classical.choose_spec h]
    · simp only [h, ↓reduceDIte, hU_out_lift e]
  have hopen_eq_lift : ∀ p : BoxPlaq L,
      orientedPlaqHolonomy4D U_lift (subBoxSite x₀ p.1.1) p.1.2.1.1 p.1.2.1.2 =
        openBoxPlaqHol U_box_lift p := by
    intro ⟨⟨y, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
    have hne : a ≠ b := ne_of_lt hab
    dsimp only [openBoxPlaqHol, mkBoxLink, orientedPlaqHolonomy4D]
    rw [← subBoxSite_boxStep x₀ y a ha, ← subBoxSite_boxStep x₀ y b hb]
    change U_lift (subBoxLink x₀ (mkBoxLink y a ha)) *
      U_lift (subBoxLink x₀
        (mkBoxLink (boxStep y a ha) b (by rw [boxStep_apply_ne y ha hne.symm]; exact hb))) *
      (U_lift (subBoxLink x₀
        (mkBoxLink (boxStep y b hb) a (by rw [boxStep_apply_ne y hb hne]; exact ha))))⁻¹ *
      (U_lift (subBoxLink x₀ (mkBoxLink y b hb)))⁻¹ = _
    simp only [hU_on_box_lift]
  refine ⟨U_lift, hU_pi_lift, fun y μ ν hμ hν ↦ ?_⟩
  have hπ_hol : π (orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν) =
      orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν := by
    rw [← orientedPlaqHolonomy4D_map_hom π U_lift]
    have heq_U : (fun e ↦ π (U_lift e)) = U := funext hU_pi_lift
    rw [heq_U]
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · let p : BoxPlaq L := mkBoxPlaq y ⟨(μ, ν), hlt⟩ hμ hν
    have hmem : orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν ∈ V₁ := by
      rw [hopen_eq_lift p]
      exact hV₁_box p
    exact ⟨hmem, (hloc_uniq _ (hsmall y μ ν hμ hν) _ hmem).mp hπ_hol⟩
  · have h1_hol_lift : orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ μ = 1 := by
      unfold orientedPlaqHolonomy4D
      group
    have h1_hol_U : orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ μ = 1 := by
      unfold orientedPlaqHolonomy4D
      group
    rw [h1_hol_lift, h1_hol_U, hloc_1]
    exact ⟨h1V₁, rfl⟩
  · let p : BoxPlaq L := mkBoxPlaq y ⟨(ν, μ), hgt⟩ hν hμ
    have hmem_swap : orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) ν μ ∈ V₁ := by
      rw [hopen_eq_lift p]
      exact hV₁_box p
    have hmem : orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν ∈ V₁ := by
      rw [orientedPlaqHolonomy4D_swap_inv]
      exact hV₁_symm _ hmem_swap
    exact ⟨hmem, (hloc_uniq _ (hsmall y μ ν hμ hν) _ hmem).mp hπ_hol⟩

/-- **CQ2d (`cq2_cube_subBox_small_plaquette_lift`):**
    Isotropic specialization of `cq2_torus_subBox_small_plaquette_lift` to `[0, M)⁴` inside
    `cube4 N` (`M < N`): whenever all plaquettes on `[0, M]⁴` lie in `π '' V₁`, there exists a
    torus-wide lift `U_lift : Link4D (cube4 N) → Gc` of `U` whose plaquettes at every site
    `y : Fin 4 → Fin M` and all `μ, ν : Fin 4` belong to `V₁` and equal `locLift (U_{y, μν})`. -/
theorem cq2_cube_subBox_small_plaquette_lift
    {Gc H : Type*} [Group Gc] [Group H]
    (π : Gc →* H) (hπ_surj : Function.Surjective π)
    (hker_cent : π.ker ≤ Subgroup.center Gc)
    {V₁ V₆ : Set Gc} {locLift : H → Gc}
    (h1V₁ : (1 : Gc) ∈ V₁)
    (hV₁_symm : ∀ x ∈ V₁, x⁻¹ ∈ V₁)
    (hV₁_conj : ∀ (g : Gc) {x : Gc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁)
    (hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆)
    (hV₆_ker : ∀ z ∈ π.ker, z ∈ V₆ → z = 1)
    (hloc_1 : locLift 1 = 1)
    (hloc_uniq : ∀ u ∈ π '' V₁, ∀ w ∈ V₁, π w = u ↔ w = locLift u)
    {M N : ℕ} [NeZero N] (hMN : M < N)
    (x₀ : Site4D (cube4 N))
    (U : Link4D (cube4 N) → H)
    (hsmall : ∀ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
      (y μ).val < M → (y ν).val < M →
      orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν ∈ π '' V₁) :
    ∃ U_lift : Link4D (cube4 N) → Gc,
      (∀ e : Link4D (cube4 N), π (U_lift e) = U e) ∧
      ∀ (y : Fin 4 → Fin M) (μ ν : Fin 4),
        orientedPlaqHolonomy4D U_lift (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν ∈ V₁ ∧
        orientedPlaqHolonomy4D U_lift (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν =
          locLift (orientedPlaqHolonomy4D U
            (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν) := by
  obtain ⟨U_lift, hπ, hbox⟩ := cq2_torus_subBox_small_plaquette_lift
    (N := cube4 N) (L := fun _ : Fin 4 ↦ M)
    π hπ_surj hker_cent h1V₁ hV₁_symm hV₁_conj hprod6 hV₆_ker hloc_1 hloc_uniq
    (fun _ ↦ hMN) x₀ U hsmall
  refine ⟨U_lift, hπ, fun y μ ν ↦ ?_⟩
  let yb : BoxSite (fun _ : Fin 4 ↦ M) := fun κ ↦ ⟨(y κ).val, Nat.lt_succ_of_lt (y κ).isLt⟩
  have hyb : subBoxSite x₀ yb = fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ)) := rfl
  have hb := hbox yb μ ν (y μ).isLt (y ν).isLt
  rwa [hyb] at hb

end SubBoxLift

end CentralCoverBianchiAndLift

/-!
## Section 4 (`CQ3`): Faithful Carrier Lie-Algebra Isomorphism and Dimension Equality (`CP-9`)

For a compact connected simple Lie group `(G, L)`, the defining representation `L.carrier.rep`
need not be faithful (for instance when `G = Spin(2r + 1)` is equipped with its vector quotient
carrier, or conversely when `G = Spin(4k)` requires a reducible faithful chiral direct sum
`F : FaithfulGaugeCarrier G d` under `CP-9` because `Z(Spin(4k)) ≅ ℤ_2 × ℤ_2` is non-cyclic).
Nevertheless, `carrierOnto L : G →* carrierRange L` has finite central kernel, while any faithful
carrier `F : FaithfulGaugeCarrier G d` embeds `G` topologically and algebraically onto the compact
matrix subgroup `faithfulRange F ≤ U(d)` with `F.lieAlg = lieTangent (faithfulRange F)`.

Using `exists_ball_subset_exp_lieTangent`, `exp_biLipschitz_tenth`, `unitary_lie_trotter`, and
Section 3's local continuous section `locLift` on `π '' V₁`, we prove that ANY continuous
surjective homomorphism `π : H₁ →* H₂` with finite kernel between compact closed matrix subgroups
`H₁ ≤ U(d₁)` and `H₂ ≤ U(d₂)` induces an explicit `ℝ`-linear isomorphism
  `lieTangent H₁ hClosed₁ ≃ₗ[ℝ] lieTangent H₂ hClosed₂`,
establishing `Module.finrank ℝ F.lieAlg = Module.finrank ℝ (lieTangent (carrierRange L)
(isClosed_carrierRange L))`
for every `(G, L)` and every `F : FaithfulGaugeCarrier G d`.
-/

section FaithfulCarrierLieDim

private lemma skew_eq_of_exp_eq_small {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    {t : ℝ} (ht_ne : t ≠ 0)
    (htX : frobNorm (t • X) ≤ 1 / 10)
    (htY : frobNorm (t • Y) ≤ 1 / 10)
    (hexp : NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) :
    X = Y := by
  have hlip := (exp_biLipschitz_tenth htX htY).1
  rw [hexp, sub_self, frobNorm_zero, ← smul_sub, frobNorm_smul] at hlip
  have h0 : |t| * frobNorm (X - Y) = 0 :=
    le_antisymm (by linarith) (mul_nonneg (abs_nonneg t) (frobNorm_nonneg _))
  have hXY0 : X - Y = 0 :=
    frobNorm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (abs_ne_zero.mpr ht_ne))
  exact sub_eq_zero.mp hXY0

private lemma skew_eq_of_forall_exp_eq {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hall : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) :
    X = Y := by
  let t : ℝ := 1 / (10 * (frobNorm X + frobNorm Y + 1))
  have hden : 0 < 10 * (frobNorm X + frobNorm Y + 1) := by
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have ht_pos : 0 < t := one_div_pos.mpr hden
  have htX : frobNorm (t • X) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have htY : frobNorm (t • Y) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  exact skew_eq_of_exp_eq_small ht_pos.ne' htX htY (hall t)

/-- Dyadic halving extraction of a tangent generator `Y ∈ lieTangent H hClosed` from any continuous
    local curve `γ : ℝ → H` on `[0, t₀]` (`t₀ > 0`) satisfying `γ 0 = 1` and `γ (2 s) = γ s * γ
    s`. -/
private lemma exists_lieTangent_of_local_dyadic_hom {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    {γ : ℝ → H}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 t₀))
    (hγ_zero : γ 0 = 1)
    (hγ_double : ∀ s : ℝ, 0 ≤ s → 2 * s ≤ t₀ → γ (2 * s) = γ s * γ s) :
    ∃ (Y : Matrix (Fin d) (Fin d) ℂ) (_ : Y ∈ lieTangent H hClosed) (δ : ℝ),
      0 < δ ∧ δ ≤ t₀ ∧
      ∀ k : ℕ, ((γ (δ / (2 : ℝ) ^ k)).1 : Matrix (Fin d) (Fin d) ℂ) =
        NormedSpace.exp ((δ / (2 : ℝ) ^ k) • Y) := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ := exists_ball_subset_exp_lieTangent H hClosed
  set r₀ : ℝ := min δ₀ (1 / 40)
  have hr₀_pos : 0 < r₀ := lt_min hδ₀_pos (by norm_num)
  have hnorm_cont : ContinuousOn
      (fun s : ℝ ↦ frobNorm ((((γ s).1 : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) - 1))
      (Set.Icc 0 t₀) :=
    continuous_frobNorm.comp_continuousOn
      (((continuous_subtype_val.comp continuous_subtype_val).comp_continuousOn hγ_cont).sub
        continuousOn_const)
  have hnorm0 : frobNorm ((((γ 0).1 : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) - 1) = 0 := by
    rw [hγ_zero]
    change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) = 0
    simp
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hnorm_cont 0 ⟨le_rfl, ht₀.le⟩) r₀ hr₀_pos
  set δ : ℝ := min t₀ (η / 2)
  have hδ_pos : 0 < δ := lt_min ht₀ (half_pos hη_pos)
  have hδ_le_t₀ : δ ≤ t₀ := min_le_left _ _
  have hsmall_Icc : ∀ s ∈ Set.Icc 0 δ,
      frobNorm ((((γ s).1 : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) - 1) < r₀ := by
    intro s hs
    have hs_t₀ : s ∈ Set.Icc 0 t₀ := ⟨hs.1, hs.2.trans hδ_le_t₀⟩
    have hdist : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (half_lt_self hη_pos)
    have h := hη_ball hs_t₀ hdist
    rwa [Real.dist_eq, hnorm0, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at h
  have hδ_mem : δ ∈ Set.Icc 0 δ := ⟨hδ_pos.le, le_rfl⟩
  obtain ⟨P₀, hP₀_mem, hP₀_le, hP₀_eq⟩ :=
    hsurj (γ δ).1 (γ δ).2 ((hsmall_Icc δ hδ_mem).trans_le (min_le_left _ _))
  have hP₀_20 : frobNorm P₀ ≤ 1 / 20 := by
    have hlt := (hsmall_Icc δ hδ_mem).trans_le (min_le_right _ _)
    linarith
  let Y : Matrix (Fin d) (Fin d) ℂ := δ⁻¹ • P₀
  have hY_mem : Y ∈ lieTangent H hClosed := (lieTangent H hClosed).smul_mem δ⁻¹ hP₀_mem
  refine ⟨Y, hY_mem, δ, hδ_pos, hδ_le_t₀, fun k ↦ ?_⟩
  induction k with
  | zero =>
      simp only [pow_zero, div_one]
      have hδY : δ • Y = P₀ := by
        dsimp [Y]
        rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
      rw [hδY]
      exact congrArg Subtype.val hP₀_eq
  | succ k ih =>
      set sk1 : ℝ := δ / (2 : ℝ) ^ (k + 1)
      have hsk1_pos : 0 < sk1 := by dsimp [sk1]; positivity
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hsk1_le_δ : sk1 ≤ δ := div_le_self hδ_pos.le hpow_ge1
      have h2sk1 : 2 * sk1 = δ / (2 : ℝ) ^ k := by
        dsimp [sk1]
        rw [pow_succ]
        field_simp
      obtain ⟨Q, hQ_mem, hQ_le, hQ_eq⟩ :=
        hsurj (γ sk1).1 (γ sk1).2
          ((hsmall_Icc sk1 ⟨hsk1_pos.le, hsk1_le_δ⟩).trans_le (min_le_left _ _))
      have hQ_20 : frobNorm Q ≤ 1 / 20 := by
        have hlt := (hsmall_Icc sk1 ⟨hsk1_pos.le, hsk1_le_δ⟩).trans_le (min_le_right _ _)
        linarith
      have hsq_γ : γ (δ / (2 : ℝ) ^ k) = γ sk1 * γ sk1 := by
        rw [← h2sk1]
        exact hγ_double sk1 hsk1_pos.le (by rw [h2sk1]; exact (div_le_self hδ_pos.le
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hδ_le_t₀)
      have hexp_2Q : NormedSpace.exp ((2 : ℝ) • Q) =
          NormedSpace.exp ((δ / (2 : ℝ) ^ k) • Y) := by
        have hcast : ((2 : ℝ) • Q) = (2 : ℕ) • Q := Nat.cast_smul_eq_nsmul ℝ 2 Q
        rw [hcast, Matrix.exp_nsmul, pow_two, ← ih]
        have hval := congrArg (fun u : H ↦ ((u.1 : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ)) hsq_γ
        have hQ_val : (((γ sk1).1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp Q := congrArg Subtype.val hQ_eq
        simpa [hQ_val] using hval.symm
      have hnorm_2Q : frobNorm ((2 : ℝ) • Q) ≤ 1 / 10 := by
        rw [frobNorm_smul, abs_of_pos two_pos]
        linarith
      have hnorm_Y : frobNorm ((δ / (2 : ℝ) ^ k) • Y) ≤ 1 / 10 := by
        have heq_P : (δ / (2 : ℝ) ^ k) • Y = ((1 / (2 : ℝ) ^ k) : ℝ) • P₀ := by
          dsimp [Y]
          rw [smul_smul]
          congr 1
          field_simp [hδ_pos.ne']
        rw [heq_P, frobNorm_smul, abs_of_nonneg (by positivity)]
        have hle1 : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
          div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
        have hm := mul_le_mul hle1 hP₀_20 (frobNorm_nonneg P₀) zero_le_one
        linarith
      have h1_2Q : (1 : ℝ) • ((2 : ℝ) • Q) = (2 : ℝ) • Q := one_smul _ _
      have h1_Y : (1 : ℝ) • ((δ / (2 : ℝ) ^ k) • Y) = (δ / (2 : ℝ) ^ k) • Y := one_smul _ _
      have h2Q_eq : (2 : ℝ) • Q = (δ / (2 : ℝ) ^ k) • Y :=
        skew_eq_of_exp_eq_small one_ne_zero
          (by rwa [h1_2Q]) (by rwa [h1_Y]) (by rwa [h1_2Q, h1_Y])
      have hQ_Y : Q = sk1 • Y := by
        have hhalf := congrArg ((1 / 2 : ℝ) • ·) h2Q_eq
        rw [smul_smul, smul_smul] at hhalf
        norm_num at hhalf
        rw [hhalf]
        congr 1
        dsimp [sk1]
        rw [pow_succ]
        ring
      rw [← hQ_Y]
      exact congrArg Subtype.val hQ_eq

/-- Every global continuous one-parameter subgroup `γ : ℝ → H` of a closed matrix subgroup
    `H ≤ U(d)` is generated by a unique `Y ∈ lieTangent H hClosed`. -/
private lemma exists_unique_lieTangent_of_oneParam_hom {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {γ : ℝ → H}
    (hγ_cont : Continuous γ)
    (hγ_zero : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t) :
    ∃! Y : Matrix (Fin d) (Fin d) ℂ,
      Y ∈ lieTangent H hClosed ∧
      ∀ t : ℝ, ((γ t).1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • Y) := by
  obtain ⟨Y, hY_mem, δ, hδ_pos, _, hdyad⟩ :=
    exists_lieTangent_of_local_dyadic_hom H hClosed one_pos hγ_cont.continuousOn hγ_zero
      (fun s _ _ ↦ by rw [two_mul, hγ_add])
  have hγ_neg : ∀ s : ℝ, γ (-s) = (γ s)⁻¹ := by
    intro s
    apply eq_inv_of_mul_eq_one_left
    rw [← hγ_add, neg_add_cancel, hγ_zero]
  have hγ_nsmul : ∀ (n : ℕ) (s : ℝ), γ ((n : ℝ) * s) = (γ s) ^ n := by
    intro n s
    induction n with
    | zero => simp [hγ_zero]
    | succ n ih =>
        push_cast
        rw [add_mul, one_mul, hγ_add, ih, pow_succ]
  have hγ_zsmul : ∀ (m : ℤ) (s : ℝ), γ ((m : ℝ) * s) = (γ s) ^ m := by
    intro m s
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · simp only [Int.cast_natCast, zpow_natCast]
      exact hγ_nsmul n s
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, hγ_neg, hγ_nsmul, _root_.zpow_neg, zpow_natCast]
  have hall_t : ∀ t : ℝ, ((γ t).1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • Y) := by
    intro t
    set rn : ℕ → ℝ := fun k ↦ δ / (2 : ℝ) ^ k
    have hrn_pos : ∀ k : ℕ, 0 < rn k := fun k ↦ by dsimp [rn]; positivity
    have hrn_tend : Tendsto rn atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hm := (tendsto_const_nhds (x := δ)).mul h0
      rw [mul_zero] at hm
      exact hm.congr fun k ↦ by dsimp [rn]; rw [one_div, inv_pow]; ring
    set mk : ℕ → ℤ := fun k ↦ Int.floor (t / rn k)
    have hmk_tend : Tendsto (fun k : ℕ ↦ (mk k : ℝ) * rn k) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hrn_tend.eventually (gt_mem_nhds hε))
      refine ⟨K, fun k hk ↦ ?_⟩
      have hrp := hrn_pos k
      have hm1 : (mk k : ℝ) * rn k ≤ t := (le_div_iff₀ hrp).mp (Int.floor_le (t / rn k))
      have hm2 : t - rn k < (mk k : ℝ) * rn k := by
        have := (div_lt_iff₀ hrp).mp (Int.lt_floor_add_one (t / rn k))
        linarith
      have hr_lt : rn k < ε := hK k hk
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hseq_eq : ∀ k : ℕ,
        ((γ ((mk k : ℝ) * rn k)).1 : Matrix (Fin d) (Fin d) ℂ) =
          NormedSpace.exp (((mk k : ℝ) * rn k) • Y) := by
      intro k
      have hz_γ : ((γ ((mk k : ℝ) * rn k)).1 : Matrix.unitaryGroup (Fin d) ℂ) =
          ((γ (rn k)).1) ^ (mk k) := by
        rw [hγ_zsmul]
        rfl
      have hbase_eq : ((γ (rn k)).1 : Matrix.unitaryGroup (Fin d) ℂ) =
          expUnitary (rn k • Y) (skew_real_smul _ hY_mem.1) :=
        Subtype.ext (hdyad k)
      have hz_exp := expUnitary_zsmul (mk k) (rn k • Y) (skew_real_smul _ hY_mem.1)
      have hsmul_eq : (mk k : ℝ) • (rn k • Y) = ((mk k : ℝ) * rn k) • Y := smul_smul _ _ _
      have hval := congrArg (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
        (u : Matrix (Fin d) (Fin d) ℂ)) (hz_γ.trans (hbase_eq ▸ hz_exp.symm))
      simpa [hsmul_eq] using hval
    have hL : Tendsto (fun k : ℕ ↦ ((γ ((mk k : ℝ) * rn k)).1 : Matrix (Fin d) (Fin d) ℂ))
        atTop (𝓝 ((γ t).1 : Matrix (Fin d) (Fin d) ℂ)) :=
      (((continuous_subtype_val.comp continuous_subtype_val).comp hγ_cont).tendsto t).comp hmk_tend
    have hR : Tendsto (fun k : ℕ ↦ NormedSpace.exp (((mk k : ℝ) * rn k) • Y))
        atTop (𝓝 (NormedSpace.exp (t • Y))) :=
      (continuous_matrix_exp.tendsto (t • Y)).comp (hmk_tend.smul_const Y)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hseq_eq k).symm)
  refine ⟨Y, ⟨hY_mem, hall_t⟩, ?_⟩
  rintro Y' ⟨_, hall'⟩
  exact skew_eq_of_forall_exp_eq fun t ↦ (hall' t).symm.trans (hall_t t)

/-- **`ℝ`-Linear Lie-Algebra Isomorphism Under Finite-Kernel Continuous Surjection
    (`lieTangent_linearEquiv_of_finite_ker_surjective`):**
    Let `H₁ ≤ U(d₁)` (`[CompactSpace H₁]`) and `H₂ ≤ U(d₂)` be closed unitary matrix subgroups,
    and let `π : H₁ →* H₂` be a continuous surjective group homomorphism with `(π.ker : Set
    H₁).Finite`.
    Then pushing continuous one-parameter subgroups forward along `π` defines an `ℝ`-linear
    isomorphism `lieTangent H₁ hClosed₁ ≃ₗ[ℝ] lieTangent H₂ hClosed₂`. -/
def lieTangent_linearEquiv_of_finite_ker_surjective
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ)) [CompactSpace H₁]
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hker_fin : (π.ker : Set H₁).Finite) :
    lieTangent H₁ hClosed₁ ≃ₗ[ℝ] lieTangent H₂ hClosed₂ := by
  classical
  have hcurve : ∀ X : lieTangent H₁ hClosed₁,
      ∃! Y : Matrix (Fin d₂) (Fin d₂) ℂ,
        Y ∈ lieTangent H₂ hClosed₂ ∧
        ∀ t : ℝ, ((π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩).1 :
          Matrix (Fin d₂) (Fin d₂) ℂ) = NormedSpace.exp (t • Y) := by
    intro X
    let γ : ℝ → H₂ := fun t ↦ π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩
    have hγ_cont : Continuous γ := by
      refine hπ_cont.comp (continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_))
      exact continuous_matrix_exp.comp (continuous_id.smul continuous_const)
    have hγ_zero : γ 0 = 1 := by
      have h1 : (⟨expUnitary ((0 : ℝ) • X.1) (skew_real_smul 0 X.2.1), X.2.2 0⟩ : H₁) = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        simp [NormedSpace.exp_zero]
      dsimp [γ]
      rw [h1, map_one]
    have hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t := by
      intro s t
      have hmul :
          (⟨expUnitary ((s + t) • X.1) (skew_real_smul (s + t) X.2.1), X.2.2 (s + t)⟩ : H₁) =
          ⟨expUnitary (s • X.1) (skew_real_smul s X.2.1), X.2.2 s⟩ *
            ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩ := by
        apply Subtype.ext
        apply Subtype.ext
        change NormedSpace.exp ((s + t) • X.1) =
          NormedSpace.exp (s • X.1) * NormedSpace.exp (t • X.1)
        rw [add_smul, Matrix.exp_add_of_commute]
        exact Commute.smul_left (Commute.smul_right rfl t) s
      dsimp [γ]
      rw [hmul, map_mul]
    exact exists_unique_lieTangent_of_oneParam_hom H₂ hClosed₂ hγ_cont hγ_zero hγ_add
  let dπ_val : lieTangent H₁ hClosed₁ → Matrix (Fin d₂) (Fin d₂) ℂ :=
    fun X ↦ Classical.choose (hcurve X)
  have hdπ_mem : ∀ X : lieTangent H₁ hClosed₁, dπ_val X ∈ lieTangent H₂ hClosed₂ :=
    fun X ↦ (Classical.choose_spec (hcurve X)).1.1
  have hdπ_exp : ∀ (X : lieTangent H₁ hClosed₁) (t : ℝ),
      ((π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩).1 :
        Matrix (Fin d₂) (Fin d₂) ℂ) = NormedSpace.exp (t • dπ_val X) :=
    fun X t ↦ (Classical.choose_spec (hcurve X)).1.2 t
  let dπ : lieTangent H₁ hClosed₁ → lieTangent H₂ hClosed₂ :=
    fun X ↦ ⟨dπ_val X, hdπ_mem X⟩
  -- Scalar multiplication
  have hdπ_smul : ∀ (c : ℝ) (X : lieTangent H₁ hClosed₁), dπ (c • X) = c • dπ X := by
    intro c X
    apply Subtype.ext
    refine skew_eq_of_forall_exp_eq fun t ↦ ?_
    change NormedSpace.exp (t • dπ_val (c • X)) = NormedSpace.exp (t • (c • dπ_val X))
    rw [← hdπ_exp (c • X) t, smul_smul, ← hdπ_exp X (t * c)]
    congr 3
    exact Subtype.ext (Subtype.ext (congrArg NormedSpace.exp (smul_smul t c X.1)))
  -- Addition via unitary_lie_trotter
  have hdπ_add : ∀ X₁ X₂ : lieTangent H₁ hClosed₁, dπ (X₁ + X₂) = dπ X₁ + dπ X₂ := by
    intro X₁ X₂
    apply Subtype.ext
    refine skew_eq_of_forall_exp_eq fun t ↦ ?_
    change NormedSpace.exp (t • dπ_val (X₁ + X₂)) =
      NormedSpace.exp (t • (dπ_val X₁ + dπ_val X₂))
    let a₁ : ℕ → H₁ := fun n ↦
      ⟨expUnitary ((1 / (n + 1 : ℝ)) • (t • X₁.1))
          (skew_real_smul _ (skew_real_smul t X₁.2.1)),
        by
          have heq : expUnitary ((1 / (n + 1 : ℝ)) • (t • X₁.1))
              (skew_real_smul _ (skew_real_smul t X₁.2.1)) =
              expUnitary (((1 / (n + 1 : ℝ)) * t) • X₁.1) (skew_real_smul _ X₁.2.1) :=
            Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _))
          rw [heq]; exact X₁.2.2 _⟩
    let a₂ : ℕ → H₁ := fun n ↦
      ⟨expUnitary ((1 / (n + 1 : ℝ)) • (t • X₂.1))
          (skew_real_smul _ (skew_real_smul t X₂.2.1)),
        by
          have heq : expUnitary ((1 / (n + 1 : ℝ)) • (t • X₂.1))
              (skew_real_smul _ (skew_real_smul t X₂.2.1)) =
              expUnitary (((1 / (n + 1 : ℝ)) * t) • X₂.1) (skew_real_smul _ X₂.2.1) :=
            Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _))
          rw [heq]; exact X₂.2.2 _⟩
    let seq₁ : ℕ → H₁ := fun n ↦ (a₁ n * a₂ n) ^ (n + 1)
    let lim₁ : H₁ :=
      ⟨expUnitary (t • (X₁ + X₂).1) (skew_real_smul t (X₁ + X₂).2.1), (X₁ + X₂).2.2 t⟩
    have htrot₁ : Tendsto seq₁ atTop (𝓝 lim₁) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      have ht := unitary_lie_trotter (skew_real_smul t X₁.2.1) (skew_real_smul t X₂.2.1)
      have hlim_eq : expUnitary (t • X₁.1 + t • X₂.1)
          (skew_add (skew_real_smul t X₁.2.1) (skew_real_smul t X₂.2.1)) = lim₁.1 :=
        Subtype.ext (congrArg NormedSpace.exp (smul_add t X₁.1 X₂.1).symm)
      rw [hlim_eq] at ht
      exact ht
    have hL : Tendsto (fun n : ℕ ↦ ((π (seq₁ n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        atTop (𝓝 (NormedSpace.exp (t • dπ_val (X₁ + X₂)))) := by
      have hc := (((continuous_subtype_val.comp continuous_subtype_val).comp
        hπ_cont).tendsto lim₁).comp htrot₁
      change Tendsto (fun n : ℕ ↦ ((π (seq₁ n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        atTop (𝓝 ((π lim₁).1 : Matrix (Fin d₂) (Fin d₂) ℂ)) at hc
      dsimp only [lim₁] at hc
      rwa [hdπ_exp (X₁ + X₂) t] at hc
    have htrot₂ := unitary_lie_trotter
      (skew_real_smul t (hdπ_mem X₁).1) (skew_real_smul t (hdπ_mem X₂).1)
    have hR : Tendsto (fun n : ℕ ↦ ((π (seq₁ n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        atTop (𝓝 (NormedSpace.exp (t • (dπ_val X₁ + dπ_val X₂)))) := by
      have hmat := (continuous_subtype_val.tendsto _).comp htrot₂
      have hlim2 : ((expUnitary (t • dπ_val X₁ + t • dπ_val X₂)
          (skew_add (skew_real_smul t (hdπ_mem X₁).1) (skew_real_smul t (hdπ_mem X₂).1)) :
          Matrix.unitaryGroup (Fin d₂) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ) =
          NormedSpace.exp (t • (dπ_val X₁ + dπ_val X₂)) :=
        congrArg NormedSpace.exp (smul_add t (dπ_val X₁) (dπ_val X₂)).symm
      rw [hlim2] at hmat
      refine hmat.congr fun n ↦ ?_
      dsimp only [seq₁]
      rw [map_pow, map_mul]
      change (((expUnitary ((1 / (n + 1 : ℝ)) • (t • dπ_val X₁)) _ *
        expUnitary ((1 / (n + 1 : ℝ)) • (t • dπ_val X₂)) _) ^ (n + 1) :
          Matrix.unitaryGroup (Fin d₂) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ) = _
      have he1 : expUnitary ((1 / (n + 1 : ℝ)) • (t • dπ_val X₁))
          (skew_real_smul _ (skew_real_smul t (hdπ_mem X₁).1)) = (π (a₁ n)).1 := by
        apply Subtype.ext
        change NormedSpace.exp ((1 / (n + 1 : ℝ)) • (t • dπ_val X₁)) = _
        have hsm1 : (1 / (n + 1 : ℝ)) • (t • dπ_val X₁) = ((1 / (n + 1 : ℝ)) * t) • dπ_val X₁ :=
          smul_smul _ _ _
        rw [hsm1, ← hdπ_exp X₁ ((1 / (n + 1 : ℝ)) * t)]
        congr 3
        exact Subtype.ext (Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _).symm))
      have he2 : expUnitary ((1 / (n + 1 : ℝ)) • (t • dπ_val X₂))
          (skew_real_smul _ (skew_real_smul t (hdπ_mem X₂).1)) = (π (a₂ n)).1 := by
        apply Subtype.ext
        change NormedSpace.exp ((1 / (n + 1 : ℝ)) • (t • dπ_val X₂)) = _
        have hsm2 : (1 / (n + 1 : ℝ)) • (t • dπ_val X₂) = ((1 / (n + 1 : ℝ)) * t) • dπ_val X₂ :=
          smul_smul _ _ _
        rw [hsm2, ← hdπ_exp X₂ ((1 / (n + 1 : ℝ)) * t)]
        congr 3
        exact Subtype.ext (Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _).symm))
      rw [he1, he2]
      rfl
    exact tendsto_nhds_unique hL hR
  have hbij : Function.Bijective dπ := by
    -- Obtain small-field neighborhoods & continuous local lift from CQ2a inside Prop
    obtain ⟨V₁, _V₆, locLift, hV₁_open, h1V₁, _, _, _, _, _, _, _, hinj2,
      hπV₁_open, _, hloc_cont, hloc_1, hloc_props⟩ :=
      exists_finite_ker_small_field_neighborhoods π hπ_cont hπ_surj hker_fin
    refine ⟨?_, ?_⟩
    · -- Injectivity of dπ
      intro X₁ X₂ heq
      have hsub : dπ (X₁ - X₂) = 0 := by
        have h0 : dπ (X₁ - X₂) + dπ X₂ = 0 + dπ X₂ := by
          rw [zero_add, ← hdπ_add, sub_add_cancel, heq]
        exact add_right_cancel h0
      let D : lieTangent H₁ hClosed₁ := X₁ - X₂
      have hD_val : dπ_val D = 0 := congrArg Subtype.val hsub
      let γD : ℝ → H₁ := fun t ↦ ⟨expUnitary (t • D.1) (skew_real_smul t D.2.1), D.2.2 t⟩
      have hγD_cont : Continuous γD := by
        refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
        exact continuous_matrix_exp.comp (continuous_id.smul continuous_const)
      have hγD_0 : γD 0 = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        dsimp [γD, expUnitary]
        simp [NormedSpace.exp_zero]
      have hD_ker : ∀ t : ℝ, γD t ∈ π.ker := by
        intro t
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        apply Subtype.ext
        have h := hdπ_exp D t
        rw [hD_val, smul_zero, NormedSpace.exp_zero] at h
        exact h
      have hmem0 : (0 : ℝ) ∈ γD ⁻¹' V₁ := by
        change γD 0 ∈ V₁
        rw [hγD_0]
        exact h1V₁
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp (hV₁_open.preimage hγD_cont) 0 hmem0
      set t₁ : ℝ := min (ε / 2) (1 / (10 * (frobNorm D.1 + 1)))
      have hden : 0 < 10 * (frobNorm D.1 + 1) := by linarith [frobNorm_nonneg D.1]
      have ht₁_pos : 0 < t₁ := lt_min (half_pos hε_pos) (one_div_pos.mpr hden)
      have ht₁_V₁ : γD t₁ ∈ V₁ := by
        apply hε_ball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
      have ht₁_eq1 : γD t₁ = 1 := by
        have hπ1 : π (γD t₁ * 1) = π ((1 : H₁) * 1) := by
          rw [mul_one, mul_one, MonoidHom.mem_ker.mp (hD_ker t₁), map_one]
        have hmul := hinj2 (γD t₁) ht₁_V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁ hπ1
        simpa using hmul
      have hexp_D0 : NormedSpace.exp (t₁ • D.1) =
          NormedSpace.exp (t₁ • (0 : Matrix (Fin d₁) (Fin d₁) ℂ)) := by
        rw [smul_zero, NormedSpace.exp_zero]
        exact congrArg (fun u : H₁ ↦ ((u.1 : Matrix.unitaryGroup (Fin d₁) ℂ) :
          Matrix (Fin d₁) (Fin d₁) ℂ)) ht₁_eq1
      have ht₁_norm : frobNorm (t₁ • D.1) ≤ 1 / 10 := by
        rw [frobNorm_smul, abs_of_pos ht₁_pos]
        have hle : t₁ ≤ 1 / (10 * (frobNorm D.1 + 1)) := min_le_right _ _
        calc t₁ * frobNorm D.1
            ≤ (1 / (10 * (frobNorm D.1 + 1))) * frobNorm D.1 :=
              mul_le_mul_of_nonneg_right hle (frobNorm_nonneg _)
          _ ≤ 1 / 10 := by
              rw [one_div_mul_eq_div, div_le_iff₀ hden]
              linarith [frobNorm_nonneg D.1]
      have hD0 : D.1 = 0 := skew_eq_of_exp_eq_small ht₁_pos.ne' ht₁_norm
        (by simp) hexp_D0
      exact sub_eq_zero.mp (Subtype.ext hD0)
    · -- Surjectivity of dπ via local lift of one-parameter subgroup + dyadic halving
      intro Y
      let γ₂ : ℝ → H₂ := fun t ↦ ⟨expUnitary (t • Y.1) (skew_real_smul t Y.2.1), Y.2.2 t⟩
      have hγ₂_cont : Continuous γ₂ := by
        refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
        exact continuous_matrix_exp.comp (continuous_id.smul continuous_const)
      have hγ₂_0 : γ₂ 0 = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        dsimp [γ₂, expUnitary]
        simp [NormedSpace.exp_zero]
      have hγ₂_add : ∀ a b : ℝ, γ₂ (a + b) = γ₂ a * γ₂ b := by
        intro a b
        apply Subtype.ext
        apply Subtype.ext
        change NormedSpace.exp ((a + b) • Y.1) =
          NormedSpace.exp (a • Y.1) * NormedSpace.exp (b • Y.1)
        rw [add_smul, Matrix.exp_add_of_commute]
        exact Commute.smul_left (Commute.smul_right rfl b) a
      have h0_mem : (0 : ℝ) ∈ γ₂ ⁻¹' (π '' V₁) := by
        change γ₂ 0 ∈ π '' V₁
        rw [hγ₂_0]
        exact ⟨1, h1V₁, map_one π⟩
      obtain ⟨r_t, hr_t_pos, hr_t_ball⟩ :=
        Metric.isOpen_iff.mp (hπV₁_open.preimage hγ₂_cont) 0 h0_mem
      set t₀ : ℝ := r_t / 2
      have ht₀_pos : 0 < t₀ := half_pos hr_t_pos
      have hγ₂_in : ∀ s ∈ Set.Icc 0 t₀, γ₂ s ∈ π '' V₁ := by
        intro s hs
        apply hr_t_ball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 (half_lt_self hr_t_pos)
      let γ₁ : ℝ → H₁ := fun s ↦ locLift (γ₂ s)
      have hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 t₀) :=
        hloc_cont.comp hγ₂_cont.continuousOn hγ₂_in
      have hγ₁_0 : γ₁ 0 = 1 := by
        dsimp [γ₁]
        rw [hγ₂_0, hloc_1]
      have hγ₁_double : ∀ s : ℝ, 0 ≤ s → 2 * s ≤ t₀ → γ₁ (2 * s) = γ₁ s * γ₁ s := by
        intro s hs0 h2s
        have hs_mem : γ₂ s ∈ π '' V₁ := hγ₂_in s ⟨hs0, by linarith⟩
        have h2s_mem : γ₂ (2 * s) ∈ π '' V₁ := hγ₂_in (2 * s) ⟨by linarith, h2s⟩
        have h1_V₁ : γ₁ s ∈ V₁ := (hloc_props (γ₂ s) hs_mem).1
        have h2_V₁ : γ₁ (2 * s) ∈ V₁ := (hloc_props (γ₂ (2 * s)) h2s_mem).1
        have hπ_eq : π (γ₁ (2 * s) * 1) = π (γ₁ s * γ₁ s) := by
          rw [mul_one, (hloc_props _ h2s_mem).2.1, two_mul, hγ₂_add, map_mul,
            (hloc_props _ hs_mem).2.1]
        have hmul := hinj2 (γ₁ (2 * s)) h2_V₁ 1 h1V₁ (γ₁ s) h1_V₁ (γ₁ s) h1_V₁ hπ_eq
        simpa using hmul
      obtain ⟨X_mat, hX_mem, δ, hδ_pos, hδ_le_t₀, hdyad⟩ :=
        exists_lieTangent_of_local_dyadic_hom H₁ hClosed₁ ht₀_pos hγ₁_cont hγ₁_0 hγ₁_double
      let X : lieTangent H₁ hClosed₁ := ⟨X_mat, hX_mem⟩
      have hexp_match : ∀ k : ℕ,
          NormedSpace.exp ((δ / (2 : ℝ) ^ k) • dπ_val X) =
            NormedSpace.exp ((δ / (2 : ℝ) ^ k) • Y.1) := by
        intro k
        set sk : ℝ := δ / (2 : ℝ) ^ k
        have hsk_pos : 0 < sk := by dsimp [sk]; positivity
        have hsk_le_t₀ : sk ≤ t₀ :=
          (div_le_self hδ_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hδ_le_t₀
        have hγ₁_eq : γ₁ sk = ⟨expUnitary (sk • X.1) (skew_real_smul sk X.2.1), X.2.2 sk⟩ :=
          Subtype.ext (Subtype.ext (hdyad k))
        have hπ_γ₁ : π (γ₁ sk) = γ₂ sk :=
          (hloc_props (γ₂ sk) (hγ₂_in sk ⟨hsk_pos.le, hsk_le_t₀⟩)).2.1
        rw [← hdπ_exp X sk, ← hγ₁_eq, hπ_γ₁]
        rfl
      have hrn_tend : Tendsto (fun k : ℕ ↦ δ / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hm := (tendsto_const_nhds (x := δ)).mul h0
        rw [mul_zero] at hm
        exact hm.congr fun k ↦ by rw [one_div, inv_pow]; ring
      set rad : ℝ := 1 / (10 * (frobNorm (dπ_val X) + frobNorm Y.1 + 1))
      have hden_rad : 0 < 10 * (frobNorm (dπ_val X) + frobNorm Y.1 + 1) := by
        linarith [frobNorm_nonneg (dπ_val X), frobNorm_nonneg Y.1]
      have hrad_pos : 0 < rad := one_div_pos.mpr hden_rad
      obtain ⟨k₀, hk₀⟩ := (hrn_tend.eventually (gt_mem_nhds hrad_pos)).exists
      set sk₀ : ℝ := δ / (2 : ℝ) ^ k₀
      have hsk₀_pos : 0 < sk₀ := by dsimp [sk₀]; positivity
      have hsk₀_lt : sk₀ < rad := hk₀
      have hn1 : frobNorm (sk₀ • dπ_val X) ≤ 1 / 10 := by
        rw [frobNorm_smul, abs_of_pos hsk₀_pos]
        calc sk₀ * frobNorm (dπ_val X)
            ≤ rad * frobNorm (dπ_val X) := mul_le_mul_of_nonneg_right hsk₀_lt.le (frobNorm_nonneg _)
          _ ≤ 1 / 10 := by
              dsimp [rad]
              rw [one_div_mul_eq_div, div_le_iff₀ hden_rad]
              linarith [frobNorm_nonneg (dπ_val X), frobNorm_nonneg Y.1]
      have hn2 : frobNorm (sk₀ • Y.1) ≤ 1 / 10 := by
        rw [frobNorm_smul, abs_of_pos hsk₀_pos]
        calc sk₀ * frobNorm Y.1
            ≤ rad * frobNorm Y.1 := mul_le_mul_of_nonneg_right hsk₀_lt.le (frobNorm_nonneg _)
          _ ≤ 1 / 10 := by
              dsimp [rad]
              rw [one_div_mul_eq_div, div_le_iff₀ hden_rad]
              linarith [frobNorm_nonneg (dπ_val X), frobNorm_nonneg Y.1]
      refine ⟨X, Subtype.ext ?_⟩
      exact skew_eq_of_exp_eq_small hsk₀_pos.ne' hn1 hn2 (hexp_match k₀)
  exact LinearEquiv.ofBijective
    { toFun := dπ
      map_add' := hdπ_add
      map_smul' := hdπ_smul }
    hbij

/-- Dimension equality corollary of `lieTangent_linearEquiv_of_finite_ker_surjective`. -/
theorem lieTangent_finrank_eq_of_finite_ker_surjective
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ)) [CompactSpace H₁]
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hker_fin : (π.ker : Set H₁).Finite) :
    Module.finrank ℝ (lieTangent H₁ hClosed₁) =
      Module.finrank ℝ (lieTangent H₂ hClosed₂) :=
  (lieTangent_linearEquiv_of_finite_ker_surjective H₁ hClosed₁ H₂ hClosed₂
    π hπ_cont hπ_surj hker_fin).finrank_eq

/-- Unitary matrix image `(repToUnitaryHom F.rep).range ≤ U(d)` of a `CP-9`
    `FaithfulGaugeCarrier`. -/
def faithfulRange {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
  (repToUnitaryHom F.rep).range

lemma isCompact_faithfulRange_set {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    IsCompact (faithfulRange F : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
  isCompact_range (continuous_repToUnitaryHom F.rep)

lemma isClosed_faithfulRange {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    IsClosed (faithfulRange F : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
  (isCompact_faithfulRange_set F).isClosed

instance instCompactSpaceFaithfulRange {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : CompactSpace (faithfulRange F) :=
  isCompact_iff_compactSpace.mp (isCompact_faithfulRange_set F)

/-- Exact equality `F.lieAlg = lieTangent (faithfulRange F) (isClosed_faithfulRange F)` as
    `ℝ`-submodules of `Matrix (Fin d) (Fin d) ℂ`. -/
theorem faithfulGaugeCarrier_lieAlg_eq_lieTangent
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    F.lieAlg = lieTangent (faithfulRange F) (isClosed_faithfulRange F) := by
  ext X
  constructor
  · intro hX
    refine ⟨F.hLie_skew X hX, fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := F.hLie_exp X hX t
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨hskew, hexp⟩
    refine F.hLie_maximal X hskew fun t ↦ ?_
    obtain ⟨g, hg⟩ := hexp t
    exact ⟨g, congrArg Subtype.val hg⟩

/-- **CQ3a (`faithfulGaugeCarrier_lieAlg_linearEquiv`):**
    Explicit `ℝ`-linear isomorphism `F.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L)
    (isClosed_carrierRange L)`
    for any `(G, L : IsCompactConnectedSimpleLieGroup G)` and any `CP-9` `F :
    FaithfulGaugeCarrier G d`. -/
def faithfulGaugeCarrier_lieAlg_linearEquiv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    F.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L) := by
  let ontoF : G →* faithfulRange F := (repToUnitaryHom F.rep).rangeRestrict
  have hontoF_cont : Continuous ontoF := (continuous_repToUnitaryHom F.rep).subtype_mk _
  have hontoF_bij : Function.Bijective ontoF := by
    refine ⟨fun g₁ g₂ h ↦ ?_, (repToUnitaryHom F.rep).rangeRestrict_surjective⟩
    have hmat : F.rep.ρ g₁ = F.rep.ρ g₂ :=
      congrArg (fun u : faithfulRange F ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) h
    exact F.faithful hmat
  let mulEquivF : G ≃* faithfulRange F := MulEquiv.ofBijective ontoF hontoF_bij
  have hsymm_cont : Continuous (mulEquivF.symm : faithfulRange F → G) := by
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : (mulEquivF.symm : faithfulRange F → G) ⁻¹' C = mulEquivF '' C := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hu
        exact ⟨mulEquivF.symm u, hu, mulEquivF.apply_symm_apply u⟩
      · rintro ⟨g, hg, rfl⟩
        simpa using hg
    rw [heq]
    exact (hC.isCompact.image hontoF_cont).isClosed
  let π_FL : faithfulRange F →* carrierRange L :=
    (carrierOnto L).comp mulEquivF.symm.toMonoidHom
  have hπ_cont : Continuous π_FL := (continuous_carrierOnto L).comp hsymm_cont
  have hπ_surj : Function.Surjective π_FL :=
    (surjective_carrierOnto L).comp mulEquivF.symm.surjective
  have hπ_ker_fin : (π_FL.ker : Set (faithfulRange F)).Finite := by
    have hsub : (π_FL.ker : Set (faithfulRange F)) ⊆
        mulEquivF '' ((carrierOnto L).ker : Set G) := by
      intro u hu
      refine ⟨mulEquivF.symm u, ?_, mulEquivF.apply_symm_apply u⟩
      exact hu
    exact ((finite_ker_carrierOnto L).image mulEquivF).subset hsub
  exact (LinearEquiv.ofEq F.lieAlg
      (lieTangent (faithfulRange F) (isClosed_faithfulRange F))
      (faithfulGaugeCarrier_lieAlg_eq_lieTangent F)).trans
    (lieTangent_linearEquiv_of_finite_ker_surjective
      (faithfulRange F) (isClosed_faithfulRange F)
      (carrierRange L) (isClosed_carrierRange L)
      π_FL hπ_cont hπ_surj hπ_ker_fin)

/-- **CQ3 (`faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange`, discharging `CP-9`'s
    `hLieDim_eq`):**
    For every compact connected simple Lie group `(G, L)` and every `CP-9` faithful gauge carrier
    `F : FaithfulGaugeCarrier G d` (irreducible or reducible, including `Spin(4k)`'s Dirac carrier
    `S_+ ⊕ S_-`), the real Lie-algebra dimension of `F.lieAlg` equals the real tangent Lie-algebra
    dimension of `carrierRange L`:
      `Module.finrank ℝ F.lieAlg = Module.finrank ℝ (lieTangent (carrierRange L)
      (isClosed_carrierRange L))`. -/
theorem faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    Module.finrank ℝ F.lieAlg =
      Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
  (faithfulGaugeCarrier_lieAlg_linearEquiv L F).finrank_eq

end FaithfulCarrierLieDim

end

end CoreCoverPart

section UVTransferPart

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CarrierSmallBallRate4D Aperanton.PlaquetteChessboard4D
open Aperanton.PlaquetteLargeFieldRate4D Aperanton.EvenSideChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D Aperanton.ClaySpecFieldChecks4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh Aperanton.CubeMeshContraction4D
open Aperanton.LatticeChainForm4D Aperanton.CubeFieldWindow4D

noncomputable section

/-!
## Step 1 (`CQ4a`): Haar Covering Pullback, `FaithfulGaugeCarrier` Laws, and Sharp Peierls
Suppression

For any continuous surjective homomorphism `π : G₁ →* G₂` between compact Hausdorff second-countable
topological groups, left-translation invariance and uniqueness of normalized Haar probability
measure
guarantee `Measure.map π (probHaar G₁) = probHaar G₂`. On a `FaithfulGaugeCarrier G d` (including
reducible carriers such as the chiral spinor sum `S_+ ⊕ S_-` of `Spin(4k)`), we establish the
complete
plaquette identity package, zero-mean rescaled cube observables, and the sharp `β^(8 dim 𝔤)
exp(-β δ)`
even-box Peierls large-field estimate.
-/

section HaarPullbackAndFaithfulLaws

/-- **Normalized Haar Pushforward Along Any Continuous Surjection
    (`probHaar_map_of_continuous_surjective`):**
    If `π : G₁ →* G₂` is continuous and surjective between compact second-countable Hausdorff Borel
    topological groups, then `Measure.map π (probHaar G₁) = probHaar G₂`. -/
theorem probHaar_map_of_continuous_surjective
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (π : G₁ →* G₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    Measure.map π (probHaar G₁) = probHaar G₂ := by
  set μM : Measure G₂ := Measure.map π (probHaar G₁)
  have hm : Measurable π := hπ_cont.measurable
  have hprob : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
    obtain ⟨ga, rfl⟩ := hπ_surj a
    dsimp only [μM]
    rw [Measure.map_map (measurable_const_mul (π ga)) hm]
    have hcomp : (fun x : G₂ ↦ π ga * x) ∘ π = π ∘ (fun g : G₁ ↦ ga * g) := by
      funext g
      exact (π.map_mul ga g).symm
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul ga), probHaar_mul_left G₁ ga]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob G₂ _ _ _ _ _ _ μM hleft hprob

/-- Product link-Haar pushforward along `π : G₁ →* G₂` on any positive 4D torus `N`. -/
theorem linkHaar4D_map_of_continuous_surjective
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (π : G₁ →* G₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Measure.map (fun (U : Link4D N → G₁) (e : Link4D N) ↦ π (U e)) (linkHaar4D G₁ N) =
      linkHaar4D G₂ N := by
  unfold linkHaar4D
  have hmp : ∀ _e : Link4D N, MeasurePreserving π (probHaar G₁) (probHaar G₂) :=
    fun _ ↦ ⟨hπ_cont.measurable, probHaar_map_of_continuous_surjective π hπ_cont hπ_surj⟩
  exact (MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G₁)
    (fun _ : Link4D N ↦ probHaar G₂) hmp).map_eq

/-- **Exact Periodic Partition & Expectation Pullback
    (`ymExpect4D_pullback_of_continuous_surjective`):**
    Pulling a continuous class weight `s : G₂ → ℝ` and any continuous observable `Φ : (Link4D N →
    G₂) → ℝ`
    back to `G₁` along a continuous surjective homomorphism `π : G₁ →* G₂` preserves both
    `wilsonPartition4D` and `ymExpect4D` identically on every periodic 4D torus `N`. -/
theorem ymExpect4D_pullback_of_continuous_surjective
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (π : G₁ →* G₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {s : G₂ → ℝ} (hs_cont : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G₂ s β N = wilsonPartition4D G₁ (s ∘ π) β N ∧
    ∀ (Φ : (Link4D N → G₂) → ℝ), Continuous Φ →
      ymExpect4D G₂ s β N Φ =
        ymExpect4D G₁ (s ∘ π) β N (fun U₁ ↦ Φ (fun e ↦ π (U₁ e))) := by
  let mapLink : (Link4D N → G₁) → (Link4D N → G₂) := fun U e ↦ π (U e)
  have hmap_cont : Continuous mapLink :=
    continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e)
  have hlink_eq := linkHaar4D_map_of_continuous_surjective π hπ_cont hπ_surj N
  have hboltz : ∀ U₁ : Link4D N → G₁,
      wilsonBoltzmann4D s β (mapLink U₁) = wilsonBoltzmann4D (s ∘ π) β U₁ := by
    intro U₁
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold plaquetteHolonomy4D
    simp only [Function.comp_apply, mapLink, map_mul, map_inv]
  have hZ : wilsonPartition4D G₂ s β N = wilsonPartition4D G₁ (s ∘ π) β N := by
    unfold wilsonPartition4D
    rw [← hlink_eq]
    have hc : Continuous (wilsonBoltzmann4D s β : (Link4D N → G₂) → ℝ) :=
      continuous_wilsonBoltzmann4D G₂ hs_cont β
    rw [MeasureTheory.integral_map hmap_cont.measurable.aemeasurable
      (by rw [hlink_eq]; exact hc.aestronglyMeasurable)]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall hboltz)
  refine ⟨hZ, fun Φ hΦ ↦ ?_⟩
  unfold ymExpect4D
  rw [hZ, ← hlink_eq]
  have hc_num : Continuous (fun U₂ : Link4D N → G₂ ↦ wilsonBoltzmann4D s β U₂ * Φ U₂) :=
    (continuous_wilsonBoltzmann4D G₂ hs_cont β).mul hΦ
  rw [MeasureTheory.integral_map hmap_cont.measurable.aemeasurable
    (by rw [hlink_eq]; exact hc_num.aestronglyMeasurable)]
  congr 1
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun U₁ ↦ by
    dsimp only
    rw [hboltz U₁])

/-- Complete single-plaquette character and Frobenius-deficit laws for `FaithfulGaugeCarrier G d`,
    including exact identity isolation `F.wilsonPlaq g = d ↔ g = 1` from faithfulness. -/
theorem faithful_wilsonPlaq_laws
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) :
    F.wilsonPlaq = charPlaq G F.rep ∧
    Continuous F.wilsonPlaq ∧
    (∀ h g : G, F.wilsonPlaq (h * g * h⁻¹) = F.wilsonPlaq g) ∧
    (∀ g : G, F.wilsonPlaq g⁻¹ = F.wilsonPlaq g) ∧
    F.wilsonPlaq 1 = (d : ℝ) ∧
    (∀ g : G, |F.wilsonPlaq g| ≤ (d : ℝ)) ∧
    (∀ g : G, 2 * ((d : ℝ) - F.wilsonPlaq g) = frobNorm (F.rep.ρ g - 1) ^ 2) ∧
    (∀ g : G, F.wilsonPlaq g = (d : ℝ) ↔ g = 1) := by
  have heq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hdef : ∀ g : G, 2 * ((d : ℝ) - F.wilsonPlaq g) = frobNorm (F.rep.ρ g - 1) ^ 2 := by
    intro g
    have h2 := two_deficit_eq F.rep (1 : G) g
    rw [inv_one, one_mul, ← heq] at h2
    rw [h2, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hone : F.rep.ρ (1 : G) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by rw [F.rep.ρ_one]
    rw [Complex.normSq_apply, Matrix.sub_apply, hone, Complex.sub_re, Complex.sub_im]
  refine ⟨heq,
    by rw [heq]; exact continuous_charPlaq G F.rep,
    by rw [heq]; exact charPlaq_conj G F.rep,
    by rw [heq]; exact charPlaq_inv G F.rep,
    by rw [heq]; exact charPlaq_one_dim F.rep,
    by rw [heq]; exact abs_charPlaq_le_dim G F.rep,
    hdef,
    fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, heq]; exact charPlaq_one_dim F.rep⟩⟩
  have hsq0 : frobNorm (F.rep.ρ g - 1) ^ 2 = 0 := by
    have hd := hdef g
    linarith
  have hmat : F.rep.ρ g = F.rep.ρ 1 := by
    rw [F.rep.ρ_one]
    exact sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  exact F.faithful hmat

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)

/-- Gauge invariance, shift covariance, `1`-locality, continuity, and exact 1-point Schwinger
    vanishing for `faithfulRescaledCubeField`. -/
theorem faithfulRescaledCubeField_laws_and_one_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β a : ℝ) (M : ℕ) [NeZero M] :
    let φ := faithfulRescaledCubeField F Z β (cube4 M)
    (∀ (x : Site4D (cube4 M)) (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      φ x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ x U) ∧
    (∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      φ (x + v) (shiftConfig v U) = φ x U) ∧
    (∀ (x : Site4D (cube4 M)) (U V : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) 1 x e.1 → U e = V e) → φ x U = φ x V) ∧
    (∀ x : Site4D (cube4 M), Continuous (φ x)) ∧
    (∀ H : SchwartzMap (SpacetimeN 1) ℂ,
      latticeSchwinger F.wilsonPlaq β (cube4 M) a φ 1 H = 0) := by
  intro φ
  have hlaws := faithful_wilsonPlaq_laws F
  have hcont_s : Continuous F.wilsonPlaq := hlaws.2.1
  have hconj_s := hlaws.2.2.1
  have hcont_cube : ∀ y : Site4D (cube4 M), Continuous (plaqCubeCellField F.wilsonPlaq y) :=
    fun y ↦ continuous_plaqCubeCellField hcont_s y
  have hshift_φ : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      φ (x + v) (shiftConfig v U) = φ x U :=
    cov_aff Z _ (plaqCubeCellField_shift F.wilsonPlaq)
  refine ⟨fun x g U ↦ ?_, hshift_φ, fun x U V hUV ↦ ?_, fun x ↦ cont_aff Z _ hcont_cube x,
    fun H ↦ ?_⟩
  · unfold φ faithfulRescaledCubeField aff
    congr 2
    have hgt : (fun e : Link4D (cube4 M) ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        gaugeTransform4D g U := by
      funext e
      simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
    rw [hgt]
    unfold plaqCubeCellField
    simp only [plaquetteHolonomy4D_gaugeTransform, hconj_s]
  · unfold φ faithfulRescaledCubeField aff
    congr 2
    exact plaqCubeCellField_local F.wilsonPlaq x U V hUV
  · rw [latticeSchwinger_apply_siteCorr]
    have hmean0 : fieldMean F.wilsonPlaq β (cube4 M) φ = 0 := by
      unfold φ faithfulRescaledCubeField
      rw [fieldMean_aff hcont_s β _ _ hcont_cube, sub_self, mul_zero]
    have hcorr0 : ∀ x : SpacetimeN 1, siteCorr F.wilsonPlaq β (cube4 M) a φ 1 x = 0 := by
      intro x
      let site0 : Site4D (cube4 M) := idxSite (cube4 M) (cellIdx a 1 x 0)
      unfold siteCorr siteCorrSites
      have hprod : (fun U : Link4D (cube4 M) → G ↦
          ∏ i : Fin 1, φ (idxSite (cube4 M) (cellIdx a 1 x i)) U) =
          fun U ↦ φ site0 U := by
        funext U; rw [Fin.prod_univ_one]
      rw [hprod]
      have hsh : ymExpect4D G F.wilsonPlaq β (cube4 M) (φ site0) =
          fieldMean F.wilsonPlaq β (cube4 M) φ := by
        unfold fieldMean
        have heq : φ site0 = fun U ↦ φ 0 (shiftConfig (-site0) U) := by
          funext U
          have h := hshift_φ site0 (-site0) U
          rw [add_neg_cancel] at h
          exact h.symm
        rw [heq]
        exact Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) F.wilsonPlaq β (-site0) (φ 0)
      rw [hsh, hmean0]
    simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]

/-- Unitary matrix subgroup `(repToUnitaryHom F.rep).range ≤ U(d)` of `F : FaithfulGaugeCarrier G
    d`. -/
def faithfulCarrierRange {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
  (repToUnitaryHom F.rep).range

private lemma isClosed_faithfulCarrierRange
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    IsClosed (faithfulCarrierRange F : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
  (isCompact_range (continuous_repToUnitaryHom F.rep)).isClosed

private instance instCompactFaithfulCarrierRange
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    CompactSpace (faithfulCarrierRange F) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_repToUnitaryHom F.rep))

private lemma faithfulCarrier_lieAlg_eq_lieTangent
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    F.lieAlg = lieTangent (faithfulCarrierRange F) (isClosed_faithfulCarrierRange F) := by
  ext X
  constructor
  · intro hX
    refine ⟨F.hLie_skew X hX, fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := F.hLie_exp X hX t
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨hskew, hexp⟩
    refine F.hLie_maximal X hskew fun t ↦ ?_
    obtain ⟨g, hg⟩ := hexp t
    exact ⟨g, congrArg Subtype.val hg⟩

/-- Intrinsic Haar small-ball lower bound of exponent `Module.finrank ℝ F.lieAlg` on any
    `FaithfulGaugeCarrier G d`. -/
theorem faithful_ball_mass_ge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_ball : ℝ, 0 < C_ball ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_ball * r ^ (Module.finrank ℝ F.lieAlg) ≤
        ((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal := by
  have : SecondCountableTopology (faithfulCarrierRange F) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  obtain ⟨C_lo, hClo_pos, hlo⟩ :=
    haarBall_lower_regular (faithfulCarrierRange F) (isClosed_faithfulCarrierRange F)
  have hdim :
      Module.finrank ℝ (lieTangent (faithfulCarrierRange F) (isClosed_faithfulCarrierRange F)) =
      Module.finrank ℝ F.lieAlg := by
    rw [faithfulCarrier_lieAlg_eq_lieTangent F]
  rw [hdim] at hlo
  let ontoF : G →* faithfulCarrierRange F := (repToUnitaryHom F.rep).rangeRestrict
  have honto_cont : Continuous ontoF := (continuous_repToUnitaryHom F.rep).subtype_mk _
  have honto_surj : Function.Surjective ontoF := (repToUnitaryHom F.rep).rangeRestrict_surjective
  have hhaar_eq := probHaar_map_of_continuous_surjective ontoF honto_cont honto_surj
  have hdef := (faithful_wilsonPlaq_laws F).2.2.2.2.2.2.1
  refine ⟨C_lo / (2 : ℝ) ^ (Module.finrank ℝ F.lieAlg), div_pos hClo_pos (by positivity),
    fun r hr0 hr1 ↦ ?_⟩
  have hr_half0 : 0 < r / 2 := by linarith
  have hr_half1 : r / 2 ≤ 1 := by linarith
  have hball := hlo (r / 2) hr_half0 hr_half1
  have hsub : ontoF ⁻¹' haarBall (faithfulCarrierRange F) (r / 2) ⊆
      {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2} := by
    intro g hg
    change (d : ℝ) - F.wilsonPlaq g < r ^ 2
    change frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ r / 2 at hg
    have hval : ((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ g := rfl
    rw [hval] at hg
    have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 ≤ (r / 2) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hg 2
    have hr4 : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
    rw [hr4] at hsq
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
    linarith [hdef g]
  have hmap_eq :
      (probHaar (faithfulCarrierRange F)).real (haarBall (faithfulCarrierRange F) (r / 2)) =
      ((probHaar G) (ontoF ⁻¹' haarBall (faithfulCarrierRange F) (r / 2))).toReal := by
    rw [MeasureTheory.measureReal_def, ← hhaar_eq,
      Measure.map_apply honto_cont.measurable
        (measurableSet_haarBall (faithfulCarrierRange F) (r / 2))]
  have hmono : ((probHaar G) (ontoF ⁻¹' haarBall (faithfulCarrierRange F) (r / 2))).toReal ≤
      ((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top (probHaar G) _) (measure_mono hsub)
  have halg : C_lo / (2 : ℝ) ^ (Module.finrank ℝ F.lieAlg) * r ^ (Module.finrank ℝ F.lieAlg) =
      C_lo * (r / 2) ^ (Module.finrank ℝ F.lieAlg) := by
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
  rw [halg]
  exact (hball.trans_eq hmap_eq).trans hmono

/-- **Sharp Peierls Single-Plaquette Large-Field Suppression on `FaithfulGaugeCarrier`
    (`faithful_plaquette_largeField_evenBox`):**
    For every `F : FaithfulGaugeCarrier G d` (irreducible or reducible, including `Spin(4k)` Dirac
    `S_+ ⊕ S_-`), there exists `C_rate > 0` such that on every periodic 4D box of four even sides
    `N μ = 2 * n μ` and at every coupling `1 ≤ β`,
      `wilsonProb4D G F.wilsonPlaq β N {U | δ ≤ d - F.wilsonPlaq (U_p)} ≤ C_rate * β^(8 dim 𝔤) *
      exp(-β δ)`. -/
theorem faithful_plaquette_largeField_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G F.wilsonPlaq β N
            {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) := by
  obtain ⟨C_ball, hC_pos, hball⟩ := faithful_ball_mass_ge F
  set k_dim : ℕ := Module.finrank ℝ F.lieAlg
  refine ⟨C_ball⁻¹ ^ 16 * Real.exp 384, by positivity,
    fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  set r : ℝ := 1 / Real.sqrt β
  have hr0 : 0 < r := div_pos zero_lt_one hsqrt
  have hr1 : r ≤ 1 := (div_le_one hsqrt).mpr hsqrt1
  have hr2 : r ^ 2 = 1 / β := by
    dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hplaq_eq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hW : IsOpen {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G F.rep)) continuous_const
  have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} := by
    change (d : ℝ) - charPlaq G F.rep 1 < r ^ 2
    rw [charPlaq_one_dim, sub_self]
    exact sq_pos_of_pos hr0
  have hmax : ∀ g : G, charPlaq G F.rep g ≤ charPlaq G F.rep 1 := fun g ↦ by
    rw [charPlaq_one_dim]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep g)
  have hPC := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN
    (continuous_charPlaq G F.rep) (charPlaq_conj G F.rep)
    (charPlaq_inv G F.rep) hmax hW h1W
    (m := (d : ℝ) - 16 * r ^ 2)
    (fun a ha b hb c hc e he ↦ carrier_plaquette_floor F.rep ha hb hc he) hβ0.le le_rfl p
  rw [charPlaq_one_dim, ← hplaq_eq] at hPC
  have hexp384 : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 := by
    have h1 : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 * (β * r ^ 2) := by ring
    rw [h1, hr2, mul_one_div, div_self hβ0.ne', mul_one]
  rw [hexp384] at hPC
  have hv := hball r hr0 hr1
  have hv0 : 0 < C_ball * r ^ k_dim := mul_pos hC_pos (pow_pos hr0 _)
  have hinv : (((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ≤
      (C_ball * r ^ k_dim)⁻¹ := inv_anti₀ hv0 hv
  have hpow16 : (((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ^ 16 ≤
      ((C_ball * r ^ k_dim)⁻¹) ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hinv 16
  have hr_pow : ((r ^ k_dim)⁻¹) ^ 16 = β ^ (8 * k_dim) := by
    have hk16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
    rw [← inv_pow, ← pow_mul, hk16,
      pow_mul, inv_pow, hr2, one_div, inv_inv]
  have halg : ((C_ball * r ^ k_dim)⁻¹) ^ 16 * Real.exp 384 =
      (C_ball⁻¹ ^ 16 * Real.exp 384) * β ^ (8 * k_dim) := by
    rw [mul_inv, mul_pow, hr_pow]
    ring
  have hmom : ymExpect4D G F.wilsonPlaq β N
      (fun U ↦ Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      (C_ball⁻¹ ^ 16 * Real.exp 384) * β ^ (8 * k_dim) :=
    hPC.trans ((mul_le_mul_of_nonneg_right hpow16 (Real.exp_pos _).le).trans_eq halg)
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq G F.rep)
    β p (θ := β) (δ := δ) (K := (C_ball⁻¹ ^ 16 * Real.exp 384) * β ^ (8 * k_dim)) hβ0.le
    (by rw [charPlaq_one_dim, ← hplaq_eq]; exact hmom)
  rw [charPlaq_one_dim, ← hplaq_eq] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

end HaarPullbackAndFaithfulLaws

/-!
## Step 2 (`CQ4b`): Skew-Hermitian Exponential Series and Quartic Trace Remainder

For any skew-Hermitian matrix `A ∈ M_d(ℂ)` (`Aᴴ = -A`), both `A` and `A³` are skew-Hermitian so
their
traces have zero real part, while `Re Tr(A²) = -‖A‖_F²`. Bounding the degree-`≥ 4` exponential tail
`∑_{k ≥ 0} A^{k+4} / (k+4)!` in Frobenius norm yields an explicit `O(‖A‖_F⁴)` bound on the deviation
between the Wilson plaquette deficit `d - Re Tr(exp A)` and `(1 / 2) ‖A‖_F²`.
-/

section SkewExponentialQuartic

private lemma re_trace_zero_of_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (Matrix.trace A).re = 0 := by
  have h1 : (Matrix.trace (Aᴴ)).re = (Matrix.trace A).re := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.conj_re]
  have h2 : (Matrix.trace (Aᴴ)).re = -(Matrix.trace A).re := by
    rw [hA, Matrix.trace_neg, Complex.neg_re]
  linarith

private lemma re_trace_sq_of_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (Matrix.trace (A ^ 2)).re = -frobNorm A ^ 2 := by
  have hsq : A ^ 2 = -(Aᴴ * A) := by
    rw [pow_two, hA, Matrix.neg_mul, neg_neg]
  rw [hsq, Matrix.trace_neg, Complex.neg_re]
  change -frobInner A A = -frobNorm A ^ 2
  rw [frobInner_self_eq_frobNorm_sq]

private lemma skew_pow_three {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (A ^ 3)ᴴ = -(A ^ 3) := by
  have h3 : A ^ 3 = A * A * A := by rw [pow_succ, pow_two]
  rw [h3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA]
  noncomm_ring

private lemma abs_re_trace_le_dim_frob {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace M).re| ≤ (d : ℝ) * frobNorm M := by
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  calc |∑ i : Fin d, (M i i).re|
      ≤ ∑ i : Fin d, |(M i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, frobNorm M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (Complex.abs_re_le_norm (M i i)).trans (matrix_entry_norm_le_frobNorm M i i)
    _ = (d : ℝ) * frobNorm M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma factorial_mul_24_le (k : ℕ) : 24 * Nat.factorial k ≤ Nat.factorial (k + 4) := by
  rw [Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2),
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  have h24 : 24 ≤ (k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * (k + 1))) := by
    calc 24 = 4 * (3 * (2 * 1)) := by norm_num
      _ ≤ (k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * (k + 1))) :=
          Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  calc 24 * Nat.factorial k
      ≤ ((k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * (k + 1)))) * Nat.factorial k :=
        Nat.mul_le_mul_right _ h24
    _ = (k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * ((k + 1) * Nat.factorial k))) := by ring

private lemma frobNorm_exp_sub_cubic_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A -
      (1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3)) ≤
      (1 / 24 : ℝ) * Real.exp (frobNorm A) * frobNorm A ^ 4 := by
  have hshift := (hasSum_nat_add_iff' 4).mpr (matrix_exp_hasSum A)
  have hfirst4 : (∑ i ∈ Finset.range 4, ((Nat.factorial i : ℚ)⁻¹) • A ^ i) =
      1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [rat_inv_factorial_smul_eq_real 0, rat_inv_factorial_smul_eq_real 1,
      rat_inv_factorial_smul_eq_real 2, rat_inv_factorial_smul_eq_real 3]
    norm_num [Nat.factorial]
  rw [hfirst4] at hshift
  let b : ℕ → ℝ := fun k ↦
    ((Nat.factorial k : ℝ)⁻¹ * frobNorm A ^ k) * ((1 / 24 : ℝ) * frobNorm A ^ 4)
  have hb_has : HasSum b (Real.exp (frobNorm A) * ((1 / 24 : ℝ) * frobNorm A ^ 4)) :=
    (real_exp_hasSum (frobNorm A)).mul_right ((1 / 24 : ℝ) * frobNorm A ^ 4)
  have hterm : ∀ k : ℕ, frobNorm (((Nat.factorial (k + 4) : ℚ)⁻¹) • A ^ (k + 4)) ≤ b k := by
    intro k
    rw [rat_inv_factorial_smul_eq_real, frobNorm_smul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : frobNorm (A ^ (k + 4)) ≤ frobNorm A ^ (k + 4) :=
      frobNorm_pow_le_of_pos (by omega) A
    have hfac_pos : (0 : ℝ) < 24 * (Nat.factorial k : ℝ) := by
      have hk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      linarith
    have hfac_inv : (((Nat.factorial (k + 4) : ℝ))⁻¹) ≤ (24 * (Nat.factorial k : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos (by exact_mod_cast factorial_mul_24_le k)
    calc (((Nat.factorial (k + 4) : ℝ))⁻¹) * frobNorm (A ^ (k + 4))
        ≤ ((24 * (Nat.factorial k : ℝ))⁻¹) * frobNorm A ^ (k + 4) :=
          mul_le_mul hfac_inv hpow (frobNorm_nonneg _) (by positivity)
      _ = b k := by
          dsimp [b]
          rw [mul_inv, pow_add]
          ring
  have htsum := (hasSum_matrix_and_frobNorm_le hb_has.summable hterm).2
  rw [hshift.tsum_eq, hb_has.tsum_eq] at htsum
  calc frobNorm (NormedSpace.exp A - (1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3))
      ≤ Real.exp (frobNorm A) * ((1 / 24 : ℝ) * frobNorm A ^ 4) := htsum
    _ = (1 / 24 : ℝ) * Real.exp (frobNorm A) * frobNorm A ^ 4 := by ring

private lemma re_trace_exp_deficit_quartic {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) :
    |((d : ℝ) - (Matrix.trace (NormedSpace.exp A)).re) - (1 / 2 : ℝ) * frobNorm A ^ 2| ≤
      ((d : ℝ) / 24) * Real.exp (frobNorm A) * frobNorm A ^ 4 := by
  set P : Matrix (Fin d) (Fin d) ℂ :=
    1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3
  set R : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp A - P
  have hexp_eq : NormedSpace.exp A = P + R := by dsimp [R]; abel
  have htr_one : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ) := by
    simp [Matrix.trace_one]
  have htr_smul : ∀ (c : ℝ) (M : Matrix (Fin d) (Fin d) ℂ),
      (Matrix.trace (c • M)).re = c * (Matrix.trace M).re := by
    intro c M
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have htr_P : (Matrix.trace P).re = (d : ℝ) - (1 / 2 : ℝ) * frobNorm A ^ 2 := by
    dsimp [P]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re,
      htr_one, re_trace_zero_of_skew hA, htr_smul, re_trace_sq_of_skew hA,
      htr_smul, re_trace_zero_of_skew (skew_pow_three hA)]
    ring
  have hdiff_eq : ((d : ℝ) - (Matrix.trace (NormedSpace.exp A)).re) - (1 / 2 : ℝ) * frobNorm A ^ 2 =
      -(Matrix.trace R).re := by
    rw [hexp_eq, Matrix.trace_add, Complex.add_re, htr_P]
    ring
  rw [hdiff_eq, abs_neg]
  calc |(Matrix.trace R).re|
      ≤ (d : ℝ) * frobNorm R := abs_re_trace_le_dim_frob R
    _ ≤ (d : ℝ) * ((1 / 24 : ℝ) * Real.exp (frobNorm A) * frobNorm A ^ 4) :=
        mul_le_mul_of_nonneg_left (frobNorm_exp_sub_cubic_le A) (Nat.cast_nonneg d)
    _ = ((d : ℝ) / 24) * Real.exp (frobNorm A) * frobNorm A ^ 4 := by ring

/-- **Quartic Trace Remainder on `FaithfulGaugeCarrier` (`faithful_exp_plaq_deficit_quartic_bound`,
    `CQ4b`):**
    For every `F : FaithfulGaugeCarrier G d`, every Lie algebra element `X ∈ F.lieAlg`, and every
    `g : G` with `F.rep.ρ g = NormedSpace.exp X`,
      `|((d : ℝ) - F.wilsonPlaq g) - (1 / 2) * frobNorm X ^ 2| ≤ (d / 24) * exp(frobNorm X) *
      frobNorm X ^ 4`. -/
theorem faithful_exp_plaq_deficit_quartic_bound
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ F.lieAlg)
    {g : G} (hg : F.rep.ρ g = NormedSpace.exp X) :
    |((d : ℝ) - F.wilsonPlaq g) - (1 / 2 : ℝ) * frobNorm X ^ 2| ≤
      ((d : ℝ) / 24) * Real.exp (frobNorm X) * frobNorm X ^ 4 := by
  have hplaq : F.wilsonPlaq g = (Matrix.trace (NormedSpace.exp X)).re := by
    unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [hg]
  rw [hplaq]
  exact re_trace_exp_deficit_quartic (F.hLie_skew X hX)

/-- Companion quartic trace remainder on `carrierRange L` for `Y ∈ lieTangent (carrierRange L)`. -/
theorem carrierRange_exp_plaq_deficit_quartic_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hY : Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {u : carrierRange L}
    (hu : ((u.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      NormedSpace.exp Y) :
    |((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm Y ^ 2| ≤
      ((L.repDim : ℝ) / 24) * Real.exp (frobNorm Y) * frobNorm Y ^ 4 := by
  have hplaq : matrixPlaq L u = (Matrix.trace (NormedSpace.exp Y)).re := by
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    rw [← hu]
  rw [hplaq]
  exact re_trace_exp_deficit_quartic (lieTangent_skew hY)

end SkewExponentialQuartic

/-!
## Step 3 (`CQ4c`): Lie-Bracket Preservation Under Tangent Pushforward and Killing-Ratio Action
Matching

Any `ℝ`-linear isomorphism `Φ : V₁ ≃ₗ[ℝ] V₂` between skew-Hermitian bracket-closed matrix submodules
that preserves the matrix commutator `[A, B] = A * B - B * A` intertwines the adjoint matrices
`P * adMat e₁ X = adMat e₂ (Φ X) * P` via the Frobenius Parseval transition matrix `P`, leaving
`killingBilinear` invariant. We prove that every exponential-intertwining tangent isomorphism
`Φ : lieTangent H₁ ≃ₗ[ℝ] lieTangent H₂` induced by a group homomorphism `π : H₁ →* H₂` preserves the
matrix commutator, establishing exact quadratic action cancellation under `β̃ = (killingRatio L /
F̃.c_R) * β`.
-/

section KillingRatioMatching

private lemma frobInner_linComb_right {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (A : Matrix (Fin d) (Fin d) ℂ) (e : Fin k → V) (w : Fin k → ℝ) :
    frobInner A (linComb e w) = ∑ i : Fin k, w i * frobInner A (e i).1 := by
  rw [frobInner_symm]
  unfold linComb
  rw [frobInner_sum_left_general]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_smul_left, frobInner_symm]

private lemma frobOrthonormal_inner_eq_ite {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (he : IsFrobOrthonormal e) (i j : Fin k) :
    frobInner (e i).1 (e j).1 = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, frobInner_self_eq_frobNorm_sq, he.1 i, one_pow]
  · simp only [hij, ↓reduceIte]
    exact he.2 i j hij

private lemma coe_finset_sum_submodule {d ι : ℕ}
    (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (s : Finset (Fin ι)) (f : Fin ι → V) :
    ((∑ i ∈ s, f i : V) : Matrix (Fin d) (Fin d) ℂ) = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih]

private lemma map_finset_sum_linearEquiv {d₁ d₂ ι : ℕ}
    {V₁ : Submodule ℝ (Matrix (Fin d₁) (Fin d₁) ℂ)}
    {V₂ : Submodule ℝ (Matrix (Fin d₂) (Fin d₂) ℂ)}
    (Φ : V₁ ≃ₗ[ℝ] V₂) (s : Finset (Fin ι)) (f : Fin ι → V₁) :
    Φ (∑ i ∈ s, f i) = ∑ i ∈ s, Φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Φ.map_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Φ.map_add, ih]

/-- Invariance of `killingBilinear` under any `ℝ`-linear isomorphism `Φ : V₁ ≃ₗ[ℝ] V₂` preserving
    matrix commutators between skew-Hermitian bracket-closed submodules. -/
private theorem killingBilinear_eq_of_commutator_equiv
    {d₁ d₂ k₁ k₂ : ℕ}
    {V₁ : Submodule ℝ (Matrix (Fin d₁) (Fin d₁) ℂ)}
    {V₂ : Submodule ℝ (Matrix (Fin d₂) (Fin d₂) ℂ)}
    (hV₁_skew : ∀ W ∈ V₁, Wᴴ = -W)
    (hV₁_brack : ∀ A ∈ V₁, ∀ B ∈ V₁, A * B - B * A ∈ V₁)
    (hV₂_skew : ∀ W ∈ V₂, Wᴴ = -W)
    (hV₂_brack : ∀ A ∈ V₂, ∀ B ∈ V₂, A * B - B * A ∈ V₂)
    (e₁ : Fin k₁ → V₁) (he₁ : IsFrobOrthonormal e₁)
    (hspan₁ : ∀ w : V₁, w.1 = linComb e₁ (fun i ↦ frobInner (e₁ i).1 w.1))
    (e₂ : Fin k₂ → V₂) (he₂ : IsFrobOrthonormal e₂)
    (hspan₂ : ∀ w : V₂, w.1 = linComb e₂ (fun a ↦ frobInner (e₂ a).1 w.1))
    (Φ : V₁ ≃ₗ[ℝ] V₂)
    (hΦ_brack : ∀ A B : V₁,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, hV₁_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1)
    (X Y : V₁) :
    killingBilinear e₁ X.1 Y.1 = killingBilinear e₂ (Φ X).1 (Φ Y).1 := by
  let P : Matrix (Fin k₂) (Fin k₁) ℝ := fun a i ↦ frobInner (e₂ a).1 (Φ (e₁ i)).1
  let Q : Matrix (Fin k₁) (Fin k₂) ℝ := fun i a ↦ frobInner (e₁ i).1 (Φ.symm (e₂ a)).1
  have hΦ_linComb : ∀ w : Fin k₁ → ℝ,
      (Φ ⟨linComb e₁ w, linComb_mem e₁ w⟩).1 = ∑ i : Fin k₁, w i • (Φ (e₁ i)).1 := by
    intro w
    have hsub : (⟨linComb e₁ w, linComb_mem e₁ w⟩ : V₁) = ∑ i : Fin k₁, w i • e₁ i := by
      apply Subtype.ext
      rw [coe_finset_sum_submodule V₁ Finset.univ]
      rfl
    rw [hsub, map_finset_sum_linearEquiv Φ Finset.univ, coe_finset_sum_submodule V₂ Finset.univ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Φ.map_smul]; rfl
  have hΦsymm_linComb : ∀ w : Fin k₂ → ℝ,
      (Φ.symm ⟨linComb e₂ w, linComb_mem e₂ w⟩).1 = ∑ a : Fin k₂, w a • (Φ.symm (e₂ a)).1 := by
    intro w
    have hsub : (⟨linComb e₂ w, linComb_mem e₂ w⟩ : V₂) = ∑ a : Fin k₂, w a • e₂ a := by
      apply Subtype.ext
      rw [coe_finset_sum_submodule V₂ Finset.univ]
      rfl
    rw [hsub, map_finset_sum_linearEquiv Φ.symm Finset.univ,
      coe_finset_sum_submodule V₁ Finset.univ]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.symm.map_smul]; rfl
  have hPQ : P * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [P, Q]
    have h1 :
        (∑ i : Fin k₁, frobInner (e₂ a).1 (Φ (e₁ i)).1 * frobInner (e₁ i).1 (Φ.symm (e₂ b)).1) =
        frobInner (e₂ a).1 (∑ i : Fin k₁, frobInner (e₁ i).1 (Φ.symm (e₂ b)).1 • (Φ (e₁ i)).1) := by
      rw [frobInner_symm (e₂ a).1 _, frobInner_sum_left_general]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [frobInner_smul_left, frobInner_symm (Φ (e₁ i)).1 (e₂ a).1, mul_comm]
    rw [h1, ← hΦ_linComb]
    have hsp : (⟨linComb e₁ (fun i ↦ frobInner (e₁ i).1 (Φ.symm (e₂ b)).1),
        linComb_mem e₁ _⟩ : V₁) = Φ.symm (e₂ b) := Subtype.ext (hspan₁ (Φ.symm (e₂ b))).symm
    rw [hsp, Φ.apply_symm_apply, frobOrthonormal_inner_eq_ite he₂ a b]
  have hQP : Q * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [P, Q]
    have h1 :
        (∑ a : Fin k₂, frobInner (e₁ i).1 (Φ.symm (e₂ a)).1 * frobInner (e₂ a).1 (Φ (e₁ j)).1) =
        frobInner (e₁ i).1 (∑ a : Fin k₂, frobInner (e₂ a).1 (Φ (e₁ j)).1 • (Φ.symm (e₂ a)).1) := by
      rw [frobInner_symm (e₁ i).1 _, frobInner_sum_left_general]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [frobInner_smul_left, frobInner_symm (Φ.symm (e₂ a)).1 (e₁ i).1, mul_comm]
    rw [h1, ← hΦsymm_linComb]
    have hsp : (⟨linComb e₂ (fun a ↦ frobInner (e₂ a).1 (Φ (e₁ j)).1),
        linComb_mem e₂ _⟩ : V₂) = Φ (e₁ j) := Subtype.ext (hspan₂ (Φ (e₁ j))).symm
    rw [hsp, Φ.symm_apply_apply, frobOrthonormal_inner_eq_ite he₁ i j]
  have hinter : ∀ Z : V₁, P * adMat e₁ Z.1 = adMat e₂ (Φ Z).1 * P := by
    intro Z
    ext a j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [P, adMat]
    let Cj : V₁ := ⟨Z.1 * (e₁ j).1 - (e₁ j).1 * Z.1, hV₁_brack Z.1 Z.2 (e₁ j).1 (e₁ j).2⟩
    have hL : (∑ i : Fin k₁, frobInner (e₂ a).1 (Φ (e₁ i)).1 * frobInner (e₁ i).1 Cj.1) =
        frobInner (e₂ a).1 (Φ Cj).1 := by
      have hs : (∑ i : Fin k₁, frobInner (e₂ a).1 (Φ (e₁ i)).1 * frobInner (e₁ i).1 Cj.1) =
          frobInner (e₂ a).1 (∑ i : Fin k₁, frobInner (e₁ i).1 Cj.1 • (Φ (e₁ i)).1) := by
        rw [frobInner_symm (e₂ a).1 _, frobInner_sum_left_general]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [frobInner_smul_left, frobInner_symm (Φ (e₁ i)).1 (e₂ a).1, mul_comm]
      rw [hs, ← hΦ_linComb]
      have hsp : (⟨linComb e₁ (fun i ↦ frobInner (e₁ i).1 Cj.1), linComb_mem e₁ _⟩ : V₁) = Cj :=
        Subtype.ext (hspan₁ Cj).symm
      rw [hsp]
    have hR : (∑ b : Fin k₂,
        frobInner (e₂ a).1 ((Φ Z).1 * (e₂ b).1 - (e₂ b).1 * (Φ Z).1) *
          frobInner (e₂ b).1 (Φ (e₁ j)).1) =
        frobInner (e₂ a).1 ((Φ Z).1 * (Φ (e₁ j)).1 - (Φ (e₁ j)).1 * (Φ Z).1) := by
      have hej : (Φ (e₁ j)).1 = linComb e₂ (fun b ↦ frobInner (e₂ b).1 (Φ (e₁ j)).1) :=
        hspan₂ (Φ (e₁ j))
      conv_rhs => rw [hej]
      unfold linComb
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
        frobInner_symm (e₂ a).1 _, frobInner_sum_left_general]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsm : (Φ Z).1 * (frobInner (e₂ b).1 (Φ (e₁ j)).1 • (e₂ b).1) -
          (frobInner (e₂ b).1 (Φ (e₁ j)).1 • (e₂ b).1) * (Φ Z).1 =
          frobInner (e₂ b).1 (Φ (e₁ j)).1 • ((Φ Z).1 * (e₂ b).1 - (e₂ b).1 * (Φ Z).1) := by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
      rw [hsm, frobInner_smul_left, frobInner_symm _ (e₂ a).1, mul_comm]
    rw [hL, hR, hΦ_brack Z (e₁ j)]
  rw [killingBilinear_eq_neg_trace_adMat hV₁_skew hV₁_brack e₁ hspan₁ X.2,
    killingBilinear_eq_neg_trace_adMat hV₂_skew hV₂_brack e₂ hspan₂ (Φ X).2]
  congr 1
  have hprod_eq : adMat e₂ (Φ X).1 * adMat e₂ (Φ Y).1 =
      (P * (adMat e₁ X.1 * adMat e₁ Y.1)) * Q := by
    calc adMat e₂ (Φ X).1 * adMat e₂ (Φ Y).1
        = (adMat e₂ (Φ X).1 * adMat e₂ (Φ Y).1) * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = adMat e₂ (Φ X).1 * (adMat e₂ (Φ Y).1 * P) * Q := by
          simp only [Matrix.mul_assoc]
      _ = adMat e₂ (Φ X).1 * (P * adMat e₁ Y.1) * Q := by rw [← hinter Y]
      _ = ((adMat e₂ (Φ X).1 * P) * adMat e₁ Y.1) * Q := by
          simp only [Matrix.mul_assoc]
      _ = ((P * adMat e₁ X.1) * adMat e₁ Y.1) * Q := by rw [← hinter X]
      _ = (P * (adMat e₁ X.1 * adMat e₁ Y.1)) * Q := by simp only [Matrix.mul_assoc]
  rw [hprod_eq, Matrix.trace_mul_comm (P * (adMat e₁ X.1 * adMat e₁ Y.1)) Q,
    ← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]

private lemma unitary_conj_exp {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (u : Matrix (Fin d) (Fin d) ℂ) * NormedSpace.exp A * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ =
      NormedSpace.exp ((u : Matrix (Fin d) (Fin d) ℂ) * A * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
  set U : Matrix (Fin d) (Fin d) ℂ := u.1
  have hUU : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
    ⟨(Unitary.mem_iff.mp u.2).2, (Unitary.mem_iff.mp u.2).1⟩
  have hpow : ∀ n : ℕ, U * A ^ n * Uᴴ = (U * A * Uᴴ) ^ n := by
    intro n
    induction n with
    | zero => simp [hUU.1]
    | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        calc U * (A ^ n * A) * Uᴴ
            = U * A ^ n * 1 * A * Uᴴ := by simp [Matrix.mul_assoc]
          _ = U * A ^ n * (Uᴴ * U) * A * Uᴴ := by rw [hUU.2]
          _ = (U * A ^ n * Uᴴ) * (U * A * Uᴴ) := by simp [Matrix.mul_assoc]
  let conjCLM : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun M ↦ U * M * Uᴴ
      map_zero' := by simp
      map_add' := fun M N ↦ by noncomm_ring }
  have hcont : Continuous conjCLM :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hL : HasSum (fun n : ℕ ↦ conjCLM (((Nat.factorial n : ℚ)⁻¹) • A ^ n))
      (conjCLM (NormedSpace.exp A)) :=
    (matrix_exp_hasSum A).map conjCLM hcont
  have hR := matrix_exp_hasSum (U * A * Uᴴ)
  have hterm : ∀ n : ℕ, conjCLM (((Nat.factorial n : ℚ)⁻¹) • A ^ n) =
      ((Nat.factorial n : ℚ)⁻¹) • (U * A * Uᴴ) ^ n := by
    intro n
    change U * (((Nat.factorial n : ℚ)⁻¹) • A ^ n) * Uᴴ =
      ((Nat.factorial n : ℚ)⁻¹) • (U * A * Uᴴ) ^ n
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hpow n]
  exact tendsto_nhds_unique hL.tendsto_sum_nat
    (hR.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ (hterm n).symm)

private lemma lieTangent_conj_mem {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (g : H) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) :
    (g.1 : Matrix (Fin d) (Fin d) ℂ) * X * (g.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ ∈
      lieTangent H hClosed := by
  set U : Matrix (Fin d) (Fin d) ℂ := g.1.1
  have hUXU : (U * X * Uᴴ)ᴴ = -(U * X * Uᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.1]
    noncomm_ring
  refine ⟨hUXU, fun t ↦ ?_⟩
  have hsmul : t • (U * X * Uᴴ) = U * (t • X) * Uᴴ := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hginv : (g⁻¹.1 : Matrix (Fin d) (Fin d) ℂ) = Uᴴ := by
    have h1 : (g⁻¹.1 : Matrix (Fin d) (Fin d) ℂ) * U = 1 :=
      congrArg Subtype.val (inv_mul_cancel g.1)
    exact left_inv_eq_right_inv h1 (Unitary.mem_iff.mp g.1.2).2
  have hu : expUnitary (t • (U * X * Uᴴ)) (skew_real_smul t hUXU) =
      g.1 * expUnitary (t • X) (skew_real_smul t hX.1) * g⁻¹.1 := by
    apply Subtype.ext
    change NormedSpace.exp (t • (U * X * Uᴴ)) = U * NormedSpace.exp (t • X) * (g⁻¹.1 : Matrix _ _ _)
    rw [hginv, hsmul, (unitary_conj_exp g.1 (t • X)).symm]
  rw [hu]
  exact H.mul_mem (H.mul_mem g.2 (hX.2 t)) (H.inv_mem g.2)

private lemma tendsto_nsmul_exp_conj_commutator {d : ℕ}
    (Z X : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℝ)) •
        (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) * X *
          NormedSpace.exp ((-1 / (n + 1 : ℝ)) • Z) - X))
      atTop (𝓝 (Z * X - X * Z)) := by
  apply tendsto_matrix_of_tendsto_frobNorm
  let s : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_le1 : ∀ n : ℕ, s n ≤ 1 := fun n ↦ by
    dsimp [s]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    simpa [s] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let M₁ : ℝ := frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)
  let C_rem : ℝ := frobNorm Z ^ 2 * frobNorm X +
    frobNorm Z ^ 2 * Real.exp (frobNorm Z) * frobNorm X *
      (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z))) +
    (M₁ + frobNorm Z) * frobNorm X * (frobNorm Z ^ 2 * Real.exp (frobNorm Z))
  have hzero : Tendsto (fun n : ℕ ↦ s n * C_rem) atTop (𝓝 0) := by
    have h := hs_zero.mul_const C_rem
    rwa [zero_mul] at h
  refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun n ↦ ?_) hzero
  set t := s n
  have ht_pos : 0 < t := hs_pos n
  have ht_le1 : t ≤ 1 := hs_le1 n
  have ht_inv : ((n + 1 : ℝ)) * t = 1 := by
    dsimp [t, s]; field_simp
  set R₁ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (t • Z) - 1 - t • Z
  set R₂ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp ((-t) • Z) - 1 - (-t) • Z
  have hneg_div : (-1 / (n + 1 : ℝ)) = -t := by dsimp [t, s]; ring
  rw [hneg_div]
  have hE1 : NormedSpace.exp (t • Z) = 1 + t • Z + R₁ := by dsimp [R₁]; abel
  have hE2 : NormedSpace.exp ((-t) • Z) = 1 - t • Z + R₂ := by
    dsimp [R₂]; rw [neg_smul]; abel
  have hid : ((n + 1 : ℝ)) • (NormedSpace.exp (t • Z) * X * NormedSpace.exp ((-t) • Z) - X) -
      (Z * X - X * Z) =
      (-t) • (Z * X * Z) +
      ((n + 1 : ℝ)) • (R₁ * X * NormedSpace.exp ((-t) • Z)) +
      ((n + 1 : ℝ)) • ((1 + t • Z) * X * R₂) := by
    rw [hE1, hE2]
    have hlin : (1 + t • Z + R₁) * X * (1 - t • Z + R₂) - X =
        t • (Z * X - X * Z) + (-t ^ 2) • (Z * X * Z) +
        R₁ * X * (1 - t • Z + R₂) + (1 + t • Z) * X * R₂ := by
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        neg_smul, Complex.real_smul]
      push_cast
      ring
    rw [hlin, ← hE2, smul_add, smul_add, smul_add, smul_smul, smul_smul, ht_inv, one_smul]
    have ht2 : ((n + 1 : ℝ)) * -(t ^ 2) = -t := by
      calc ((n + 1 : ℝ)) * -(t ^ 2) = -(((n + 1 : ℝ) * t) * t) := by ring
        _ = -t := by rw [ht_inv, one_mul]
    rw [ht2]
    abel
  rw [hid]
  have hR₁_le : frobNorm R₁ ≤ t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) := by
    have h := exp_sub_one_sub_self_bound (t • Z)
    rw [frobNorm_smul, abs_of_pos ht_pos] at h
    have hexp_le : Real.exp (t * frobNorm Z) ≤ Real.exp (frobNorm Z) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg Z) ht_le1)
    calc frobNorm R₁
        ≤ (t * frobNorm Z) ^ 2 * Real.exp (t * frobNorm Z) := h
      _ ≤ (t * frobNorm Z) ^ 2 * Real.exp (frobNorm Z) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) := by ring
  have hR₂_le : frobNorm R₂ ≤ t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) := by
    have h := exp_sub_one_sub_self_bound ((-t) • Z)
    rw [frobNorm_smul, abs_neg, abs_of_pos ht_pos] at h
    have hexp_le : Real.exp (t * frobNorm Z) ≤ Real.exp (frobNorm Z) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg Z) ht_le1)
    calc frobNorm R₂
        ≤ (t * frobNorm Z) ^ 2 * Real.exp (t * frobNorm Z) := h
      _ ≤ (t * frobNorm Z) ^ 2 * Real.exp (frobNorm Z) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) := by ring
  have hE2_norm : frobNorm (NormedSpace.exp ((-t) • Z)) ≤
      M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z)) := by
    have hsub := exp_sub_one_bound ((-t) • Z)
    rw [frobNorm_smul, abs_neg, abs_of_pos ht_pos] at hsub
    have hsplit : NormedSpace.exp ((-t) • Z) = 1 + (NormedSpace.exp ((-t) • Z) - 1) := by abel
    have htri := frobNorm_add_le 1 (NormedSpace.exp ((-t) • Z) - 1)
    rw [← hsplit] at htri
    have hexp_le : Real.exp (t * frobNorm Z) ≤ Real.exp (frobNorm Z) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg Z) ht_le1)
    have ha : t * frobNorm Z ≤ frobNorm Z := mul_le_of_le_one_left (frobNorm_nonneg Z) ht_le1
    have hb : t * frobNorm Z * Real.exp (t * frobNorm Z) ≤ frobNorm Z * Real.exp (frobNorm Z) :=
      mul_le_mul ha hexp_le (Real.exp_pos _).le (frobNorm_nonneg Z)
    have h1 : t * frobNorm Z * (1 + t * frobNorm Z * Real.exp (t * frobNorm Z)) ≤
        frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z)) :=
      mul_le_mul ha (by linarith) (by have := frobNorm_nonneg Z; positivity) (frobNorm_nonneg Z)
    dsimp [M₁]; linarith
  have h1Z_norm : frobNorm (1 + t • Z) ≤ M₁ + frobNorm Z := by
    have htri := frobNorm_add_le 1 (t • Z)
    rw [frobNorm_smul, abs_of_pos ht_pos] at htri
    have ha : t * frobNorm Z ≤ frobNorm Z := mul_le_of_le_one_left (frobNorm_nonneg Z) ht_le1
    dsimp [M₁]; linarith
  have hb1 : frobNorm ((-t) • (Z * X * Z)) ≤ t * (frobNorm Z ^ 2 * frobNorm X) := by
    rw [frobNorm_smul, abs_neg, abs_of_pos ht_pos]
    have hm1 := frobNorm_mul_le (Z * X) Z
    have hm2 := frobNorm_mul_le Z X
    have hm3 : frobNorm (Z * X * Z) ≤ frobNorm Z ^ 2 * frobNorm X := by
      calc frobNorm (Z * X * Z)
          ≤ frobNorm (Z * X) * frobNorm Z := hm1
        _ ≤ (frobNorm Z * frobNorm X) * frobNorm Z :=
            mul_le_mul_of_nonneg_right hm2 (frobNorm_nonneg Z)
        _ = frobNorm Z ^ 2 * frobNorm X := by ring
    exact mul_le_mul_of_nonneg_left hm3 ht_pos.le
  have hb2 : frobNorm (((n + 1 : ℝ)) • (R₁ * X * NormedSpace.exp ((-t) • Z))) ≤
      t * (frobNorm Z ^ 2 * Real.exp (frobNorm Z) * frobNorm X *
        (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z)))) := by
    rw [frobNorm_smul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
    have hm1 := frobNorm_mul_le (R₁ * X) (NormedSpace.exp ((-t) • Z))
    have hm2 := frobNorm_mul_le R₁ X
    have hRX : frobNorm (R₁ * X) ≤ t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) * frobNorm X :=
      hm2.trans (mul_le_mul_of_nonneg_right hR₁_le (frobNorm_nonneg X))
    have hRXE : frobNorm (R₁ * X * NormedSpace.exp ((-t) • Z)) ≤
        t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) * frobNorm X *
          (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z))) :=
      hm1.trans (mul_le_mul hRX hE2_norm (frobNorm_nonneg _)
        (by
          have hZ := frobNorm_nonneg Z
          have hX := frobNorm_nonneg X
          positivity))
    calc ((n + 1 : ℝ)) * frobNorm (R₁ * X * NormedSpace.exp ((-t) • Z))
        ≤ ((n + 1 : ℝ)) * (t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)) * frobNorm X *
            (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z)))) :=
          mul_le_mul_of_nonneg_left hRXE (by positivity)
      _ = (((n + 1 : ℝ)) * t) * (t * (frobNorm Z ^ 2 * Real.exp (frobNorm Z) * frobNorm X *
            (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z))))) := by ring
      _ = t * (frobNorm Z ^ 2 * Real.exp (frobNorm Z) * frobNorm X *
            (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z)))) := by rw [ht_inv, one_mul]
  have hb3 : frobNorm (((n + 1 : ℝ)) • ((1 + t • Z) * X * R₂)) ≤
      t * ((M₁ + frobNorm Z) * frobNorm X * (frobNorm Z ^ 2 * Real.exp (frobNorm Z))) := by
    rw [frobNorm_smul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
    have hm1 := frobNorm_mul_le ((1 + t • Z) * X) R₂
    have hm2 := frobNorm_mul_le (1 + t • Z) X
    have h1ZX : frobNorm ((1 + t • Z) * X) ≤ (M₁ + frobNorm Z) * frobNorm X :=
      hm2.trans (mul_le_mul_of_nonneg_right h1Z_norm (frobNorm_nonneg X))
    have htot : frobNorm ((1 + t • Z) * X * R₂) ≤
        (M₁ + frobNorm Z) * frobNorm X * (t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z))) :=
      hm1.trans (mul_le_mul h1ZX hR₂_le (frobNorm_nonneg _)
        (mul_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _)))
    calc ((n + 1 : ℝ)) * frobNorm ((1 + t • Z) * X * R₂)
        ≤ ((n + 1 : ℝ)) * ((M₁ + frobNorm Z) * frobNorm X *
            (t ^ 2 * (frobNorm Z ^ 2 * Real.exp (frobNorm Z)))) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (((n + 1 : ℝ)) * t) * (t * ((M₁ + frobNorm Z) * frobNorm X *
            (frobNorm Z ^ 2 * Real.exp (frobNorm Z)))) := by ring
      _ = t * ((M₁ + frobNorm Z) * frobNorm X * (frobNorm Z ^ 2 * Real.exp (frobNorm Z))) := by
          rw [ht_inv, one_mul]
  have htri1 := frobNorm_add_le
    ((-t) • (Z * X * Z) + ((n + 1 : ℝ)) • (R₁ * X * NormedSpace.exp ((-t) • Z)))
    (((n + 1 : ℝ)) • ((1 + t • Z) * X * R₂))
  have htri2 := frobNorm_add_le
    ((-t) • (Z * X * Z))
    (((n + 1 : ℝ)) • (R₁ * X * NormedSpace.exp ((-t) • Z)))
  have hsum_eq : t * (frobNorm Z ^ 2 * frobNorm X) +
      t * (frobNorm Z ^ 2 * Real.exp (frobNorm Z) * frobNorm X *
        (M₁ + frobNorm Z * (1 + frobNorm Z * Real.exp (frobNorm Z)))) +
      t * ((M₁ + frobNorm Z) * frobNorm X * (frobNorm Z ^ 2 * Real.exp (frobNorm Z))) =
      t * C_rem := by dsimp [C_rem]; ring
  linarith

private lemma mat_eq_of_forall_exp_eq {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hall : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) :
    X = Y := by
  let t : ℝ := 1 / (10 * (frobNorm X + frobNorm Y + 1))
  have hden : 0 < 10 * (frobNorm X + frobNorm Y + 1) := by
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have ht_pos : 0 < t := one_div_pos.mpr hden
  have htX : frobNorm (t • X) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have htY : frobNorm (t • Y) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have hlip := (exp_biLipschitz_tenth htX htY).1
  rw [hall t, sub_self, frobNorm_zero, ← smul_sub, frobNorm_smul] at hlip
  have h0 : |t| * frobNorm (X - Y) = 0 :=
    le_antisymm (by linarith) (mul_nonneg (abs_nonneg t) (frobNorm_nonneg _))
  exact sub_eq_zero.mp
    (frobNorm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (abs_ne_zero.mpr ht_pos.ne')))

/-- **Lie-Bracket Preservation Under Tangent Pushforward (`lieTangentEquiv_map_commutator`):**
    Any `ℝ`-linear map `Φ : lieTangent H₁ hClosed₁ →ₗ[ℝ] lieTangent H₂ hClosed₂` intertwining
    one-parameter matrix exponentials along a group homomorphism `π : H₁ →* H₂` preserves the
    matrix commutator `[Z, X] = Z * X - X * Z`. -/
theorem lieTangentEquiv_map_commutator
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂)
    (Φ : lieTangent H₁ hClosed₁ →ₗ[ℝ] lieTangent H₂ hClosed₂)
    (hΦ_exp : ∀ (X : lieTangent H₁ hClosed₁) (t : ℝ),
      ((π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩).1 :
        Matrix (Fin d₂) (Fin d₂) ℂ) = NormedSpace.exp (t • (Φ X).1))
    (Z X : lieTangent H₁ hClosed₁) :
    (Φ ⟨Z.1 * X.1 - X.1 * Z.1, lieTangent_commutator_mem Z.2 X.2⟩).1 =
      (Φ Z).1 * (Φ X).1 - (Φ X).1 * (Φ Z).1 := by
  have hconj : ∀ g : H₁,
      (Φ ⟨(g.1 : Matrix (Fin d₁) (Fin d₁) ℂ) * X.1 * (g.1 : Matrix (Fin d₁) (Fin d₁) ℂ)ᴴ,
        lieTangent_conj_mem H₁ hClosed₁ g X.2⟩).1 =
      ((π g).1 : Matrix (Fin d₂) (Fin d₂) ℂ) * (Φ X).1 *
        ((π g).1 : Matrix (Fin d₂) (Fin d₂) ℂ)ᴴ := by
    intro g
    let Xg : lieTangent H₁ hClosed₁ :=
      ⟨(g.1 : Matrix (Fin d₁) (Fin d₁) ℂ) * X.1 * (g.1 : Matrix (Fin d₁) (Fin d₁) ℂ)ᴴ,
        lieTangent_conj_mem H₁ hClosed₁ g X.2⟩
    refine mat_eq_of_forall_exp_eq fun t ↦ ?_
    rw [← hΦ_exp Xg t]
    have hginv₁ : (g⁻¹.1 : Matrix (Fin d₁) (Fin d₁) ℂ) = (g.1 : Matrix (Fin d₁) (Fin d₁) ℂ)ᴴ := by
      have h1 : (g⁻¹.1 : Matrix (Fin d₁) (Fin d₁) ℂ) * (g.1 : Matrix (Fin d₁) (Fin d₁) ℂ) = 1 :=
        congrArg Subtype.val (inv_mul_cancel g.1)
      exact left_inv_eq_right_inv h1 (Unitary.mem_iff.mp g.1.2).2
    have hginv₂ : (((π g)⁻¹).1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
        ((π g).1 : Matrix (Fin d₂) (Fin d₂) ℂ)ᴴ := by
      have h1 : (((π g)⁻¹).1 : Matrix (Fin d₂) (Fin d₂) ℂ) *
          ((π g).1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 :=
        congrArg Subtype.val (inv_mul_cancel (π g).1)
      exact left_inv_eq_right_inv h1 (Unitary.mem_iff.mp (π g).1.2).2
    have hH₁_eq : (⟨expUnitary (t • Xg.1) (skew_real_smul t Xg.2.1), Xg.2.2 t⟩ : H₁) =
        g * ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩ * g⁻¹ := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp (t • ((g.1 : Matrix _ _ _) * X.1 * (g.1 : Matrix _ _ _)ᴴ)) =
        (g.1 : Matrix _ _ _) * NormedSpace.exp (t • X.1) * (g⁻¹.1 : Matrix _ _ _)
      have hsm1 : t • ((g.1 : Matrix _ _ _) * X.1 * (g.1 : Matrix _ _ _)ᴴ) =
          (g.1 : Matrix _ _ _) * (t • X.1) * (g.1 : Matrix _ _ _)ᴴ := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul, Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hginv₁, hsm1]
      exact (unitary_conj_exp g.1 (t • X.1)).symm
    rw [hH₁_eq, map_mul, map_mul, map_inv]
    change ((π g).1.1 : Matrix (Fin d₂) (Fin d₂) ℂ) *
        ((π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩).1.1 :
          Matrix (Fin d₂) (Fin d₂) ℂ) *
        (((π g)⁻¹).1.1 : Matrix (Fin d₂) (Fin d₂) ℂ) = _
    have hsm2 : ((π g).1.1 : Matrix (Fin d₂) (Fin d₂) ℂ) * (t • (Φ X).1) *
          (((π g).1.1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ =
        t • (((π g).1.1 : Matrix (Fin d₂) (Fin d₂) ℂ) * (Φ X).1 *
          (((π g).1.1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hΦ_exp X t, hginv₂, unitary_conj_exp (π g).1 (t • (Φ X).1), hsm2]
  let gn : ℕ → H₁ := fun n ↦
    ⟨expUnitary ((1 / (n + 1 : ℝ)) • Z.1) (skew_real_smul _ Z.2.1), Z.2.2 _⟩
  let seq₁ : ℕ → lieTangent H₁ hClosed₁ := fun n ↦
    ((n + 1 : ℝ)) •
      (⟨((gn n).1 : Matrix (Fin d₁) (Fin d₁) ℂ) * X.1 *
          ((gn n).1 : Matrix (Fin d₁) (Fin d₁) ℂ)ᴴ,
        lieTangent_conj_mem H₁ hClosed₁ (gn n) X.2⟩ - X)
  have hgn_adj : ∀ n : ℕ,
      (((gn n).1 : Matrix (Fin d₁) (Fin d₁) ℂ))ᴴ =
        NormedSpace.exp ((-1 / (n + 1 : ℝ)) • Z.1) := by
    intro n
    have hmul : NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z.1) *
        NormedSpace.exp ((-1 / (n + 1 : ℝ)) • Z.1) = 1 := by
      rw [← Matrix.exp_add_of_commute, ← add_smul]
      · have h0 : (1 / (n + 1 : ℝ)) + (-1 / (n + 1 : ℝ)) = 0 := by ring
        rw [h0, zero_smul, NormedSpace.exp_zero]
      · exact Commute.smul_left (Commute.smul_right rfl _) _
    exact left_inv_eq_right_inv (Unitary.mem_iff.mp (gn n).1.2).1 hmul
  have hπgn_adj : ∀ n : ℕ,
      (((π (gn n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ =
        NormedSpace.exp ((-1 / (n + 1 : ℝ)) • (Φ Z).1) := by
    intro n
    have hval : ((π (gn n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
        NormedSpace.exp ((1 / (n + 1 : ℝ)) • (Φ Z).1) := hΦ_exp Z (1 / (n + 1 : ℝ))
    have hmul : ((π (gn n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ) *
        NormedSpace.exp ((-1 / (n + 1 : ℝ)) • (Φ Z).1) = 1 := by
      rw [hval, ← Matrix.exp_add_of_commute, ← add_smul]
      · have h0 : (1 / (n + 1 : ℝ)) + (-1 / (n + 1 : ℝ)) = 0 := by ring
        rw [h0, zero_smul, NormedSpace.exp_zero]
      · exact Commute.smul_left (Commute.smul_right rfl _) _
    exact left_inv_eq_right_inv (Unitary.mem_iff.mp (π (gn n)).1.2).1 hmul
  have hseq₁_tend : Tendsto seq₁ atTop
      (𝓝 ⟨Z.1 * X.1 - X.1 * Z.1, lieTangent_commutator_mem Z.2 X.2⟩) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine (tendsto_nsmul_exp_conj_commutator Z.1 X.1).congr fun n ↦ ?_
    change ((n + 1 : ℝ)) • (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z.1) * X.1 *
      NormedSpace.exp ((-1 / (n + 1 : ℝ)) • Z.1) - X.1) = (seq₁ n).1
    dsimp [seq₁]
    rw [hgn_adj n]
    rfl
  have hΦ_cont : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hL : Tendsto (fun n : ℕ ↦ (Φ (seq₁ n)).1) atTop
      (𝓝 (Φ ⟨Z.1 * X.1 - X.1 * Z.1, lieTangent_commutator_mem Z.2 X.2⟩).1) :=
    (continuous_subtype_val.comp hΦ_cont).tendsto _ |>.comp hseq₁_tend
  have hR : Tendsto (fun n : ℕ ↦ (Φ (seq₁ n)).1) atTop
      (𝓝 ((Φ Z).1 * (Φ X).1 - (Φ X).1 * (Φ Z).1)) := by
    refine (tendsto_nsmul_exp_conj_commutator (Φ Z).1 (Φ X).1).congr fun n ↦ ?_
    dsimp [seq₁]
    rw [map_smul, map_sub, Submodule.coe_smul_of_tower, Submodule.coe_sub,
      hconj (gn n), hπgn_adj n, hΦ_exp Z (1 / (n + 1 : ℝ))]
  exact tendsto_nhds_unique hL hR

/-- **Exact Killing-Ratio Frobenius Norm Matching (`killingMatched_frobNorm_sq_eq`, `CQ4c`):**
    For any `F_sc : FaithfulGaugeCarrier G_sc d_sc`, any `(G, L :
    IsCompactConnectedSimpleLieGroup G)`,
    and any commutator-preserving `ℝ`-linear isomorphism
      `Φ : F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L)`,
    every `X : F_sc.lieAlg` satisfies the exact identity
      `F_sc.c_R * frobNorm X.1 ^ 2 = killingRatio L * frobNorm (Φ X).1 ^ 2`. -/
theorem killingMatched_frobNorm_sq_eq
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (Φ : F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hΦ_brack : ∀ A B : F_sc.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1)
    (X : F_sc.lieAlg) :
    F_sc.c_R * frobNorm X.1 ^ 2 = killingRatio L * frobNorm (Φ X).1 ^ 2 := by
  obtain ⟨e₁, he₁, hspan₁⟩ := exists_frobOrthonormal_basis F_sc.lieAlg
  obtain ⟨e₂, he₂, hspan₂⟩ :=
    exists_frobOrthonormal_basis (lieTangent (carrierRange L) (isClosed_carrierRange L))
  have hk_eq := killingBilinear_eq_of_commutator_equiv
    F_sc.hLie_skew F_sc.hLie_brack
    (fun _ hW ↦ lieTangent_skew hW) (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB)
    e₁ he₁ hspan₁ e₂ he₂ hspan₂ Φ hΦ_brack X X
  have hk₁ : killingBilinear e₁ X.1 X.1 = F_sc.c_R * frobNorm X.1 ^ 2 := by
    rw [F_sc.hKilling_prop e₁ hspan₁ X.1 X.2 X.1 X.2, frobInner_self_eq_frobNorm_sq]
  have hk₂ : killingBilinear e₂ (Φ X).1 (Φ X).1 = killingRatio L * frobNorm (Φ X).1 ^ 2 := by
    rw [killingBilinear_eq_killingRatio L e₂ hspan₂ (Φ X).2 (Φ X).2,
      frobInner_self_eq_frobNorm_sq]
  linarith

/-- **Killing-Matched Plaquette Action Quartic Cancellation
    (`killingMatched_plaq_deficit_quartic_diff`):**
    Under `beta_sc = (F_sc.c_R / killingRatio L) * β`, the quadratic `O(‖X‖_F²)` terms in
    `beta_sc * (d_sc - F_sc.wilsonPlaq g_sc)` and `β * (L.repDim - matrixPlaq L (π g_sc))` cancel
    **identically**, leaving a pure quartic `O(|β| * frobNorm X.1 ^ 4)` remainder for every
    `X : F_sc.lieAlg` with `frobNorm X.1 ≤ 1`. -/
theorem killingMatched_plaq_deficit_quartic_diff
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (Φ : F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hΦ_brack : ∀ A B : F_sc.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1)
    (β : ℝ) (X : F_sc.lieAlg) (hX1 : frobNorm X.1 ≤ 1)
    {g_sc : G_sc} (hg_sc : F_sc.rep.ρ g_sc = NormedSpace.exp X.1)
    {u : carrierRange L}
    (hu : ((u.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      NormedSpace.exp (Φ X).1) :
    let r : ℝ := F_sc.c_R / killingRatio L
    let beta_sc : ℝ := r * β
    |beta_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - β * ((L.repDim : ℝ) - matrixPlaq L u)| ≤
      |β| * ((r * ((d_sc : ℝ) / 24) * Real.exp 1 +
        ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * r ^ 2)) * frobNorm X.1 ^ 4 := by
  intro r beta_sc
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hr_pos : 0 < r := div_pos hcR hkL
  have hmatch := killingMatched_frobNorm_sq_eq F_sc L Φ hΦ_brack X
  have hΦ_sq : frobNorm (Φ X).1 ^ 2 = r * frobNorm X.1 ^ 2 := by
    dsimp [r]
    field_simp [hkL.ne']
    linarith
  have hΦ_norm_le : frobNorm (Φ X).1 ≤ Real.sqrt r := by
    have hle_sq : frobNorm (Φ X).1 ^ 2 ≤ r := by
      have h1 : frobNorm X.1 ^ 2 ≤ 1 := by
        nlinarith [frobNorm_nonneg X.1]
      rw [hΦ_sq]
      exact mul_le_of_le_one_right hr_pos.le h1
    rw [← Real.sqrt_sq (frobNorm_nonneg (Φ X).1)]
    exact Real.sqrt_le_sqrt hle_sq
  have hΦ_pow4 : frobNorm (Φ X).1 ^ 4 = r ^ 2 * frobNorm X.1 ^ 4 := by
    calc frobNorm (Φ X).1 ^ 4
        = (frobNorm (Φ X).1 ^ 2) ^ 2 := by ring
      _ = (r * frobNorm X.1 ^ 2) ^ 2 := by rw [hΦ_sq]
      _ = r ^ 2 * frobNorm X.1 ^ 4 := by ring
  have hquad_eq : beta_sc * ((1 / 2 : ℝ) * frobNorm X.1 ^ 2) =
      β * ((1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2) := by
    dsimp [beta_sc]
    rw [hΦ_sq]
    ring
  have hb₁ := faithful_exp_plaq_deficit_quartic_bound F_sc X.2 hg_sc
  have hb₂ := carrierRange_exp_plaq_deficit_quartic_bound L (Φ X).2 hu
  have hb₁' : |((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2| ≤
      ((d_sc : ℝ) / 24) * Real.exp 1 * frobNorm X.1 ^ 4 :=
    hb₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hX1) (by positivity)) (by positivity))
  have hb₂' : |((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2| ≤
      ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * r ^ 2 * frobNorm X.1 ^ 4 := by
    rw [hΦ_pow4] at hb₂
    calc |((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2|
        ≤ ((L.repDim : ℝ) / 24) * Real.exp (frobNorm (Φ X).1) * (r ^ 2 * frobNorm X.1 ^ 4) := hb₂
      _ ≤ ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * (r ^ 2 * frobNorm X.1 ^ 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΦ_norm_le) (by positivity))
            (by positivity)
      _ = ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * r ^ 2 * frobNorm X.1 ^ 4 := by ring
  have hsplit :
      beta_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - β * ((L.repDim : ℝ) - matrixPlaq L u) =
      beta_sc * (((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2) -
      β * (((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2) := by
    linear_combination hquad_eq
  rw [hsplit]
  have habs_beta_sc : |beta_sc| = r * |β| := by
    dsimp [beta_sc]
    rw [abs_mul, abs_of_pos hr_pos]
  calc |beta_sc * (((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2) -
        β * (((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2)|
      ≤ |beta_sc * (((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2)| +
        |β * (((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2)| :=
        abs_sub _ _
    _ = |beta_sc| * |((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2| +
        |β| * |((L.repDim : ℝ) - matrixPlaq L u) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2| := by
        rw [abs_mul beta_sc, abs_mul β]
    _ ≤ (r * |β|) * (((d_sc : ℝ) / 24) * Real.exp 1 * frobNorm X.1 ^ 4) +
        |β| * (((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * r ^ 2 * frobNorm X.1 ^ 4) := by
        rw [habs_beta_sc]
        exact add_le_add (mul_le_mul_of_nonneg_left hb₁' (by positivity))
          (mul_le_mul_of_nonneg_left hb₂' (abs_nonneg β))
    _ = |β| * ((r * ((d_sc : ℝ) / 24) * Real.exp 1 +
          ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * r ^ 2)) * frobNorm X.1 ^ 4 := by ring

end KillingRatioMatching

/-!
## Step 4 (`CQ4d`): `FaithfulGaugeCarrier` `MeshContraction` Without `subspace_irred`

For chiral spinor groups `Spin(4k)` (`k ≥ 2`) with Klein-four center `ℤ₂ × ℤ₂`, no irreducible
representation is faithful (`spin4k_no_faithful_irred_rep`), so the universal cover is equipped
with the reducible Dirac carrier `F : FaithfulGaugeCarrier G d` (`S_+ ⊕ S_-`). Because the slab
polynomial reflection-contraction engine `CubeMeshContraction4D.cons_rung_contraction` depends only
on `F.rep : ContUnitaryRep G d` (`F.wilsonPlaq = charPlaq G F.rep`), `MeshContraction` holds on
every `FaithfulGaugeCarrier G d` whenever the confinement reference cells are cold.
-/

section FaithfulMeshContraction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma abs_fieldMean_faithful_cube_le {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    |fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq)| ≤ 1 := by
  have hlaws := faithful_wilsonPlaq_laws F
  have hpos1 : 0 < F.wilsonPlaq 1 := by
    rw [hlaws.2.2.2.2.1]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs_le : ∀ g : G, |F.wilsonPlaq g| ≤ F.wilsonPlaq 1 := fun g ↦ by
    rw [hlaws.2.2.2.2.1]
    exact hlaws.2.2.2.2.2.1 g
  unfold fieldMean
  exact Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hlaws.2.1 β N
    (continuous_plaqCubeCellField hlaws.2.1 0)
    (fun U ↦ abs_plaqCubeCellField_le F.wilsonPlaq habs_le hpos1 0 U)

/-- Single-rung slab contraction on `cube4 (2 * M)` (`M = 2^k * N₀`) for any `FaithfulGaugeCarrier`
    (irreducible or reducible). -/
theorem faithful_cube_rung_contraction {d : ℕ} (F : FaithfulGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G F.wilsonPlaq β N₀ ≤ 1 / 80) (k : ℕ) (M : ℕ) [NeZero M]
    (hM : M = 2 ^ k * N₀) {a : ℝ} (ha : 0 < a) (c κ : ℝ) (x : PChain →₀ ℝ) {R₁ t₁ : ℝ}
    (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (ha1 : a ≤ t₁) (hroom : 2 * R₁ + 4 * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    0 ≤ form (latS F.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField F.wilsonPlaq))) x x -
        (form (latS F.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField F.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2 ∧
    |form (latS F.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField F.wilsonPlaq))) x (shiftLin (a * (j : ℝ)) x) -
        (form (latS F.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField F.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          (form (latS F.wilsonPlaq β (cube4 (2 * M)) a
              (aff c κ (plaqCubeCellField F.wilsonPlaq))) x x -
            (form (latS F.wilsonPlaq β (cube4 (2 * M)) a
              (aff c κ (plaqCubeCellField F.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2) +
        12 * winConst d c κ x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  rw [latS_congr_sides F.wilsonPlaq β (cube4_eq_cons4 (2 * M)) a c κ, hplaq]
  rw [hplaq] at hcold
  exact cons_rung_contraction F.rep hβ hN₀ hcold k M hM ha c κ x hR₁ hbd j ha1 hroom

/-- **`FaithfulGaugeCarrier` `MeshContraction` (`faithful_rescaled_cube_meshContraction_of_cold`):**
    `MeshContraction` for `faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat` at physical mass gap
    `Real.log (20 / 17) / ℓ` and mesh `δ`, valid for ALL `F : FaithfulGaugeCarrier G d` (including
    `Spin(4k)` Dirac `S_+ ⊕ S_-`) with zero `subspace_irred` and zero `latVar` hypothesis. -/
theorem faithful_rescaled_cube_meshContraction_of_cold
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (Z_lat : ℕ → ℝ)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ,
      Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * |Z_lat m| ^ p) atTop (𝓝 0)) :
    MeshContraction (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ) δ := by
  intro x n
  obtain ⟨R₁, t₁, hR₁, ht₁, hbd⟩ := exists_chain_bounds x
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ P ∈ x.support, |x P| * ∏ i : Fin P.r,
      ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = ∑ P ∈ x.support, P.r := ⟨_, rfl⟩
  refine ⟨fun m ↦ 12 * (B * (1 + |Z_lat m|) ^ n₁) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k m), ?_, ?_⟩
  · have h := (tendsto_one_add_pow_mul hdecay (2 * n₁) 0).const_mul (12 * B ^ 2)
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have e1 := pow_mul' (1 + |Z_lat m|) 2 n₁
    rw [pow_zero, mul_one, e1]
    ring
  · have hE1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ t₁ := ha_zero.eventually (eventually_le_nhds ht₁)
    have hE2 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 := ha_zero.eventually (eventually_le_nhds one_pos)
    have hE3 : ∀ᶠ m : ℕ in atTop,
        2 * (2 * R₁ + 4 + (n : ℝ) * δ) < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop _)
    filter_upwards [hE1, hE2, hE3] with m h1 h2 h3
    obtain ⟨q, hq⟩ := hmesh m
    have ha := ha_pos m
    have : NeZero (2 ^ k m * N₀ m) := ⟨(Nat.mul_pos (Nat.two_pow_pos (k m)) (hN₀ m)).ne'⟩
    have hT : (n : ℝ) * δ = a_lat m * ((n * q : ℕ) : ℝ) := by
      rw [hq]; push_cast; ring
    let κ : ℝ := fieldMean F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (plaqCubeCellField F.wilsonPlaq)
    have hS : faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
        latS F.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k m * N₀ m))) (a_lat m)
          (aff (Z_lat m) κ (plaqCubeCellField F.wilsonPlaq)) := by
      have h0 : faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
          latS F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (aff (Z_lat m) κ (plaqCubeCellField F.wilsonPlaq)) := rfl
      exact h0.trans (latS_congr_sides F.wilsonPlaq (β_lat m) (congrArg cube4 (hNlat m))
        (a_lat m) (Z_lat m) κ)
    have hroom : 2 * R₁ + 4 * a_lat m + ((n * q : ℕ) : ℝ) * a_lat m ≤
        ((2 ^ k m * N₀ m : ℕ) : ℝ) * a_lat m := by
      have hNc : (N_lat m : ℝ) = 2 * ((2 ^ k m * N₀ m : ℕ) : ℝ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (hNlat m)
      rw [hNc, hT] at h3
      nlinarith [h3, h2, ha]
    obtain ⟨hD0, hmain⟩ := faithful_cube_rung_contraction F (hβ m) (hN₀ m) (hcold m) (k m)
      (2 ^ k m * N₀ m) rfl ha (Z_lat m) κ x hR₁ hbd (n * q) h1 hroom
    have hκabs : |κ| ≤ 1 := abs_fieldMean_faithful_cube_le F (β_lat m) (cube4 (N_lat m))
    have hcabs : |Z_lat m| ≤ 1 + |Z_lat m| := by linarith
    have hK := winConst_le d (abs_nonneg (Z_lat m)) hcabs hκabs x
    rw [← hB, ← hn₁] at hK
    have hrate := rate_le_exp (hN₀ m) ha (hℓ m) (n * q)
    rw [hS, hT]
    exact rung_to_mesh hD0 hmain hrate (winConst_nonneg d (Z_lat m) κ x) hK (by positivity)

end FaithfulMeshContraction

end

end UVTransferPart

end Aperanton.QuotientCoverAndUVEquiv4D
