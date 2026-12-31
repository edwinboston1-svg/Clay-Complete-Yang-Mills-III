/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IndependentFamiliesOfChannelsFromOneDeterminantOfTheirOverlapsAtTheLattice4D

/-!
# The floors of the word channels and of the loop channels from the scalar channel

Namespace `Aperanton.AlignedRows4D`.

The end theorem of SU(2) of root 2725 asks, for the channel of every proper word of displaced
plaquettes and of every closed loop monomial that is not constant, a family of channels at the
lattice that contains it and has a floor of its determinant. Here these floors are PROVED for every
word and for every loop monomial that is no head, on a tower whose rows carry one finite
renormalization more: a coefficient that is zero or one times the scalar field.

## What it proves

1. `sum_word_orbit`, `sum_loop_orbit`: THE IMAGES OF ONE PLAQUETTE. The sum over the 384 signed
   permutations of the four axes of the images of the word of one plaquette, and of the loop
   around one plaquette, is `384 s(1)` times the cube field: the images are the 24 faces of the
   cell, sixteen times each (`card_orbitFace_eq`, `plaq_path_corner`).
2. `displacedPlaqCombo_append_plaq`, `closedLoopPolyCombo_append_plaq`: one plaquette entry more, at
   the coefficient `κ`, in the list of a row adds `κ · 384 s(1)` times the cube field to the row.
   This entry is a valid subtraction of the tower of root 2650 at every word that is not empty and
   at every loop monomial that is not constant (`tunedPlaqSubValid_plaqWord`,
   `tunedLoopSubValid_plaqLoop`), since a loop monomial that is not constant has radius at least
   five, the radius of the plaquette loop (`five_le_loopPolyRadius`).
3. `exists_zero_or_one`: for two complex numbers `A`, `B`, one of `A`, `A + B` has at least half the
   absolute value of `B`.
4. `channel_floor_of_aligned`: THE FLOOR OF AN ALIGNED ROW. Let the pair of the scalar field with
   itself at a time-positive test function `f` stay at or above `v₀ > 0` at all large rungs. A
   channel whose scaled field is `X + c φ`, `φ` the scalar field and `c` the number of 3 at each
   rung, has an overlap of at least `v₀ / 2` with the scalar channel at `f`.
   `exists_scalar_floor`: such an `f` and such a `v₀` come from the second premise of the end
   theorems.
5. `su2_word_floor`, `su2_loop_floor`: the floors of the word channels and of the loop channels that
   are no heads, for the tower of SU(2) of root 2650 with one plaquette entry more in the
   subtraction list of every word and of every loop monomial (`withPlaqEntry`, `withLoopEntry`).
   `polyBounds_withEntries`: the lists keep their polynomial bounds in the inverse spacing.
6. `su2_complete_of_cold_schedule_frequent_steps_on_aligned_rows`: THE END THEOREM OF SU(2) WITH
   THESE STATES PROVED. On the data of root 2725 there are coefficients `cw`, `cl`, each zero or
   one at every rung, such that on the tower with these entries the end theorem holds with a floor
   asked for the heads alone. Its other hypotheses are asked of this tower: the joint excess
   variance, the rotation conjunct, the Ward conjunct, the independent families, the charge
   relation and the conjuncts of the expansion; and of the schedule: the cold boxes, the second
   premise with the midpoint clause and the steps of the pairs, as in root 2725.

## The row

Root 2725 takes the floor of every word channel and of every loop channel as a hypothesis. The
row of a channel may contain any multiple of an operator of lower or equal dimension, and the
lowest scalar operator is the cube field, whose two-point function has a floor by the second
premise. Of the two rows with the coefficients zero and one, one overlaps with the scalar field.

## The constants at the values the hypotheses force

One constant, `v₀ > 0`, the floor of the scalar field; the floor of an aligned row is `v₀ / 2`. The
coefficient of the entry in the list is `c` times the scale of the scalar field over the
multiplier of the row times `384 s(1)` (`entryCoefficient`): the entry adds `c φ` to the scaled
field, `c` zero or one, at every rung.

## The controls

For the row `X = -φ` the coefficient one gives the zero field and the coefficient zero a field with
the floor `v₀`: no fixed coefficient serves every row, and the coefficient is chosen at each rung.
The heads (`IsLoopHead`: the figure eight of two spatial plaquettes and the electric-magnetic
lollipop at spatial directions) carry no subtraction in the tower of root 2650, and their floors
stay a hypothesis. With eight in the place of sixteen the sum of 1 is false at the unit field:
that is the forged claim.

## The field it works towards

The members on the channel states of the tower statement at the reduced surface,
`ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp`, for the third premise of the end theorems
of SU(2).
-/

set_option autoImplicit false

namespace Aperanton.AlignedRows4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.QuotientCoverAndUVEquiv4D
  (continuous_displacedPlaqCombo continuous_closedLoopPolyCombo)
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
  (iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D

/-! ## Section 1. The images of one plaquette are the faces of the cell, sixteen times each -/

/-- The transverse corner of the face that a signed permutation gives to the plaquette `(0, 1)` at
the corner of the cell: the negated axes that are not in its plane. -/
def orbitCorner (g : SignedPerm4) : Fin 4 → Bool :=
  fun α ↦ g.neg α && !decide (g.perm α = 0 ∨ g.perm α = 1)

/-- The two axes of the image of the plane `(0, 1)` are different. -/
theorem perm_inv_zero_ne_one (g : SignedPerm4) : g.perm⁻¹ 0 ≠ g.perm⁻¹ 1 :=
  fun h ↦ absurd (g.perm⁻¹.injective h) (by decide)

/-- The plane of the face that a signed permutation gives to the plaquette `(0, 1)`. -/
def orbitPlane (g : SignedPerm4) : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : g.perm⁻¹ 0 < g.perm⁻¹ 1 then ⟨(g.perm⁻¹ 0, g.perm⁻¹ 1), h⟩
  else ⟨(g.perm⁻¹ 1, g.perm⁻¹ 0), lt_of_le_of_ne (not_lt.1 h) (perm_inv_zero_ne_one g).symm⟩

/-- The transverse corner vanishes on the two axes of the plane. -/
theorem orbitCorner_plane (g : SignedPerm4) :
    orbitCorner g (g.perm⁻¹ 0) = false ∧ orbitCorner g (g.perm⁻¹ 1) = false := by
  constructor <;> simp [orbitCorner]

/-- The face of the cell that a signed permutation gives to the plaquette `(0, 1)` at its
corner. -/
def orbitFace (g : SignedPerm4) : CubeFace4D :=
  ⟨(orbitCorner g, orbitPlane g), by
    by_cases h : g.perm⁻¹ 0 < g.perm⁻¹ 1
    · simp only [orbitPlane, h, ↓reduceDIte]
      exact orbitCorner_plane g
    · simp only [orbitPlane, h, ↓reduceDIte]
      exact (orbitCorner_plane g).symm⟩

/-- **EVERY FACE OF THE CELL IS THE IMAGE OF THE PLAQUETTE UNDER SIXTEEN SIGNED PERMUTATIONS.** -/
theorem card_orbitFace_eq (f : CubeFace4D) :
    (Finset.univ.filter fun g : SignedPerm4 ↦ orbitFace g = f).card = 16 := by
  revert f
  decide +kernel

/-- A sum over the signed permutations of a function of the face is sixteen times the sum over
the faces. -/
theorem sum_orbitFace (F : CubeFace4D → ℝ) :
    ∑ g : SignedPerm4, F (orbitFace g) = 16 * ∑ f : CubeFace4D, F f := by
  have h1 : ∀ f : CubeFace4D,
      ∑ g ∈ Finset.univ.filter (fun g : SignedPerm4 ↦ orbitFace g = f), F (orbitFace g) =
        16 * F f := by
    intro f
    have h0 : ∑ g ∈ Finset.univ.filter (fun g : SignedPerm4 ↦ orbitFace g = f),
        F (orbitFace g) =
        ∑ _g ∈ Finset.univ.filter (fun g : SignedPerm4 ↦ orbitFace g = f), F f :=
      Finset.sum_congr rfl fun g hg ↦ congrArg F (Finset.mem_filter.1 hg).2
    rw [h0, Finset.sum_const, card_orbitFace_eq f, nsmul_eq_mul]
    norm_num
  rw [← Finset.sum_fiberwise Finset.univ orbitFace fun g ↦ F (orbitFace g), Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ ↦ h1 f

section Faces

variable {G : Type*} [Group G]

/-- The plaquette function on the image of the plane `(0, 1)`, read at the face. -/
theorem plaq_orbitFace {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ}
    (g : SignedPerm4) (x : Site4D N) (U : Link4D N → G) :
    s (orientedPlaqHolonomy4D U (cubeShiftSite x (orbitCorner g)) (g.perm⁻¹ 0) (g.perm⁻¹ 1)) =
      s (plaquetteHolonomy4D U (cubeShiftSite x (orbitFace g).1.1, (orbitFace g).1.2)) := by
  by_cases h : g.perm⁻¹ 0 < g.perm⁻¹ 1
  · have hpl : (orbitFace g).1.2 = ⟨(g.perm⁻¹ 0, g.perm⁻¹ 1), h⟩ := by
      simp only [orbitFace, orbitPlane, h, ↓reduceDIte]
    rw [hpl]
    rfl
  · have hpl : (orbitFace g).1.2 = ⟨(g.perm⁻¹ 1, g.perm⁻¹ 0),
        lt_of_le_of_ne (not_lt.1 h) (perm_inv_zero_ne_one g).symm⟩ := by
      simp only [orbitFace, orbitPlane, h, ↓reduceDIte]
    rw [hpl, orientedPlaqHolonomy4D_swap_inv U _ (g.perm⁻¹ 1) (g.perm⁻¹ 0), hs_inv]
    rfl

/-- The image of the one-plaquette word under a signed permutation is the plaquette function at
the face. -/
theorem word_orbit_term {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ}
    (g : SignedPerm4) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqMonomial s (actCellPlaqWord g [(0, 0, 1)]) x U =
      s (plaquetteHolonomy4D U (cubeShiftSite x (orbitFace g).1.1, (orbitFace g).1.2)) := by
  have hsite : x + idxSite N (actCellPlaqItem g ((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))).1 =
      cubeShiftSite x (orbitCorner g) := by
    funext ν
    change x ν + (((if g.neg ν then
        (if g.perm ν = 0 ∨ g.perm ν = 1 then -(0 : Fin 4 → ℤ) (g.perm ν)
          else 1 - (0 : Fin 4 → ℤ) (g.perm ν))
        else (0 : Fin 4 → ℤ) (g.perm ν)) : ℤ) : ZMod (N ν)) =
      x ν + if orbitCorner g ν then 1 else 0
    unfold orbitCorner
    by_cases hp : g.perm ν = 0 ∨ g.perm ν = 1 <;> cases g.neg ν <;> simp [hp]
  have h1 : displacedPlaqMonomial s (actCellPlaqWord g [(0, 0, 1)]) x U =
      s (orientedPlaqHolonomy4D U
        (x + idxSite N (actCellPlaqItem g ((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))).1)
        (g.perm⁻¹ 0) (g.perm⁻¹ 1)) * 1 := rfl
  rw [h1, mul_one, hsite]
  exact plaq_orbitFace hs_inv g x U

/-- The sum over the faces in terms of the cube field. -/
theorem sixteen_sum_faces {s : G → ℝ} (hs1 : s 1 ≠ 0) {N : Fin 4 → ℕ} (x : Site4D N)
    (U : Link4D N → G) :
    16 * ∑ f : CubeFace4D, s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) =
      384 * s 1 * plaqCubeCellField s x U := by
  have h24 : (24 : ℝ) * s 1 ≠ 0 := mul_ne_zero (by norm_num) hs1
  unfold plaqCubeCellField
  calc 16 * ∑ f : CubeFace4D, s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))
      = 16 * ((∑ f : CubeFace4D, s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) /
          (24 * s 1) * (24 * s 1)) := by rw [div_mul_cancel₀ _ h24]
    _ = 384 * s 1 * ((∑ f : CubeFace4D,
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1)) := by ring

/-- **THE SUM OF THE IMAGES OF THE ONE-PLAQUETTE WORD IS A MULTIPLE OF THE CUBE FIELD.** -/
theorem sum_word_orbit {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (hs1 : s 1 ≠ 0)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    ∑ g : SignedPerm4, displacedPlaqMonomial s (actCellPlaqWord g [(0, 0, 1)]) x U =
      384 * s 1 * plaqCubeCellField s x U := by
  rw [Finset.sum_congr rfl fun g _ ↦ word_orbit_term hs_inv g x U]
  exact (sum_orbitFace fun f ↦ s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))).trans
    (sixteen_sum_faces hs1 x U)

/-- **THE TRACE AROUND A PLAQUETTE, STARTED AT ANY OF ITS FOUR CORNERS** and in the directions of
that corner, is the trace of the plaquette. -/
theorem plaq_path_corner {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ} (U : Link4D N → G) (y : Site4D N)
    (μ ν : Fin 4) (σ τ : Bool) :
    s (pathHolonomy4D U
        (y + (if σ then Pi.single μ 1 else 0) + (if τ then Pi.single ν 1 else 0))
        [(μ, !σ), (ν, !τ), (μ, σ), (ν, τ)]) = s (orientedPlaqHolonomy4D U y μ ν) := by
  let a := U (y, μ)
  let b := U (y + Pi.single μ 1, ν)
  let c := U (y + Pi.single ν 1, μ)
  let d := U (y, ν)
  have hP : orientedPlaqHolonomy4D U y μ ν = a * b * c⁻¹ * d⁻¹ := by
    simp only [orientedPlaqHolonomy4D, shiftSite4D_eq_add_single, a, b, c, d]
  rw [hP]
  cases σ <;> cases τ
  · have h : pathHolonomy4D U (y + 0 + 0) [(μ, true), (ν, true), (μ, false), (ν, false)] =
        a * b * c⁻¹ * d⁻¹ := by
      have e0 : y + 0 + 0 = y := by abel
      have e1 : y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 = y + Pi.single ν 1 := by abel
      have e2 : y + Pi.single ν 1 - Pi.single ν 1 = y := by abel
      rw [e0]
      change U (y, μ) * (U (y + Pi.single μ 1, ν) *
        ((U (y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1, μ))⁻¹ *
          ((U (y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 - Pi.single ν 1, ν))⁻¹ * 1))) = _
      rw [e1, e2, mul_one]
      change a * (b * (c⁻¹ * d⁻¹)) = _
      group
    exact congrArg s h
  · have h : pathHolonomy4D U (y + 0 + Pi.single ν 1)
        [(μ, true), (ν, false), (μ, false), (ν, true)] =
        d⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (d⁻¹)⁻¹ := by
      have e0 : y + 0 + Pi.single ν 1 = y + Pi.single ν 1 := by abel
      have e1 : y + Pi.single ν 1 + Pi.single μ 1 - Pi.single ν 1 = y + Pi.single μ 1 := by abel
      have e2 : y + Pi.single μ 1 - Pi.single μ 1 = y := by abel
      rw [e0]
      change U (y + Pi.single ν 1, μ) *
        ((U (y + Pi.single ν 1 + Pi.single μ 1 - Pi.single ν 1, ν))⁻¹ *
        ((U (y + Pi.single ν 1 + Pi.single μ 1 - Pi.single ν 1 - Pi.single μ 1, μ))⁻¹ *
          (U (y + Pi.single ν 1 + Pi.single μ 1 - Pi.single ν 1 - Pi.single μ 1, ν) * 1))) = _
      rw [e1, e2, mul_one]
      change c * (b⁻¹ * (a⁻¹ * d)) = _
      group
    exact (congrArg s h).trans ((hs_conj _ _).trans (hs_inv _))
  · have h : pathHolonomy4D U (y + Pi.single μ 1 + 0)
        [(μ, false), (ν, true), (μ, true), (ν, false)] =
        a⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (a⁻¹)⁻¹ := by
      have e0 : y + Pi.single μ 1 + 0 = y + Pi.single μ 1 := by abel
      have e1 : y + Pi.single μ 1 - Pi.single μ 1 = y := by abel
      have e2 : y + Pi.single ν 1 + Pi.single μ 1 - Pi.single ν 1 = y + Pi.single μ 1 := by abel
      rw [e0]
      change (U (y + Pi.single μ 1 - Pi.single μ 1, μ))⁻¹ *
        (U (y + Pi.single μ 1 - Pi.single μ 1, ν) *
        (U (y + Pi.single μ 1 - Pi.single μ 1 + Pi.single ν 1, μ) *
          ((U (y + Pi.single μ 1 - Pi.single μ 1 + Pi.single ν 1 + Pi.single μ 1 -
            Pi.single ν 1, ν))⁻¹ * 1))) = _
      rw [e1, e2, mul_one]
      change a⁻¹ * (d * (c * b⁻¹)) = _
      group
    exact (congrArg s h).trans ((hs_conj _ _).trans (hs_inv _))
  · have h : pathHolonomy4D U (y + Pi.single μ 1 + Pi.single ν 1)
        [(μ, false), (ν, false), (μ, true), (ν, true)] =
        (a * b)⁻¹ * (a * b * c⁻¹ * d⁻¹) * ((a * b)⁻¹)⁻¹ := by
      have e1 : y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 = y + Pi.single ν 1 := by abel
      have e2 : y + Pi.single ν 1 - Pi.single ν 1 = y := by abel
      change (U (y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1, μ))⁻¹ *
        ((U (y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 - Pi.single ν 1, ν))⁻¹ *
        (U (y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 - Pi.single ν 1, μ) *
          (U (y + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 - Pi.single ν 1 +
            Pi.single μ 1, ν) * 1))) = _
      rw [e1, e2, mul_one]
      change c⁻¹ * (d⁻¹ * (a * b)) = _
      group
    exact (congrArg s h).trans (hs_conj _ _)

/-- The corner of the cell at which the image of the plaquette loop starts. -/
theorem corner_site {N : Fin 4 → ℕ} (g : SignedPerm4) (x : Site4D N) :
    x + idxSite N (fun α ↦ if g.neg α then 1 - (0 : Fin 4 → ℤ) (g.perm α)
        else (0 : Fin 4 → ℤ) (g.perm α)) =
      cubeShiftSite x (orbitCorner g) +
        (if g.neg (g.perm⁻¹ 0) then Pi.single (g.perm⁻¹ 0) 1 else 0) +
        (if g.neg (g.perm⁻¹ 1) then Pi.single (g.perm⁻¹ 1) 1 else 0) := by
  have hs : ∀ (b : Bool) (κ α : Fin 4), ((if b then Pi.single κ 1 else 0 : Site4D N) α) =
      if b = true ∧ α = κ then 1 else 0 := by
    intro b κ α
    cases b
    · simp
    · by_cases h : α = κ
      · subst h; simp
      · simp [h]
  funext α
  change x α + (((if g.neg α then 1 - (0 : Fin 4 → ℤ) (g.perm α)
        else (0 : Fin 4 → ℤ) (g.perm α)) : ℤ) : ZMod (N α)) =
      x α + (if orbitCorner g α then 1 else 0) +
        (if g.neg (g.perm⁻¹ 0) then Pi.single (g.perm⁻¹ 0) 1 else 0 : Site4D N) α +
        (if g.neg (g.perm⁻¹ 1) then Pi.single (g.perm⁻¹ 1) 1 else 0 : Site4D N) α
  have hc : ∀ i : Fin 4, (g.neg (g.perm⁻¹ i) = true ∧ α = g.perm⁻¹ i) ↔
      (g.neg α = true ∧ g.perm α = i) := by
    intro i
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h2]; exact h1, ?_⟩
      rw [h2]
      exact Equiv.apply_symm_apply g.perm i
    · rintro ⟨h1, h2⟩
      have h3 : g.perm⁻¹ i = α := by
        rw [← h2]
        exact Equiv.symm_apply_apply g.perm α
      rw [h3]
      exact ⟨h1, rfl⟩
  rw [hs, hs]
  simp only [hc, orbitCorner]
  by_cases hn : g.neg α = true
  · rcases eq_or_ne (g.perm α) 0 with h0 | h0
    · simp [hn, h0]
    · rcases eq_or_ne (g.perm α) 1 with h1 | h1
      · simp [hn, h1]
      · simp [hn, h0, h1]
  · simp [hn]

end Faces

section Loops

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The loop monomial of one plaquette: the trace around the plaquette `(0, 1)` at the corner of
the cell. -/
def plaqLoop : ClosedLoopPoly4D := [(0, icnrPlaqSteps 0 1, false)]

/-- The image of the plaquette loop under a signed permutation is the plaquette function at the
face. -/
theorem loop_orbit_term {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {N : Fin 4 → ℕ}
    (g : SignedPerm4) (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial C.rep (actCellClosedLoopPoly g plaqLoop) x U =
      C.wilsonPlaq
        (plaquetteHolonomy4D U (cubeShiftSite x (orbitFace g).1.1, (orbitFace g).1.2)) := by
  have hdisp : ∀ (μ ν : Fin 4) (σ τ : Bool),
      netLoopDisp4D [(μ, !σ), (ν, !τ), (μ, σ), (ν, τ)] = 0 := by
    intro μ ν σ τ
    cases σ <;> cases τ <;> simp only [netLoopDisp4D, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true] <;> abel
  have h1 : closedLoopMonomial C.rep (actCellClosedLoopPoly g plaqLoop) x U =
      closedLoopTraceObs C.rep (fun α ↦ if g.neg α then 1 - (0 : Fin 4 → ℤ) (g.perm α)
          else (0 : Fin 4 → ℤ) (g.perm α))
        [(g.perm⁻¹ 0, Bool.xor true (g.neg (g.perm⁻¹ 0))),
          (g.perm⁻¹ 1, Bool.xor true (g.neg (g.perm⁻¹ 1))),
          (g.perm⁻¹ 0, Bool.xor false (g.neg (g.perm⁻¹ 0))),
          (g.perm⁻¹ 1, Bool.xor false (g.neg (g.perm⁻¹ 1)))] false x U * 1 := rfl
  have h2 : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)), netLoopDisp4D steps = 0 →
      closedLoopTraceObs C.rep δ steps false x U =
        C.wilsonPlaq (pathHolonomy4D U (x + idxSite N δ) steps) := by
    intro δ steps h
    unfold closedLoopTraceObs
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    rfl
  rw [h1, mul_one]
  simp only [Bool.true_xor, Bool.false_xor]
  rw [h2 _ _ (hdisp _ _ _ _), corner_site]
  exact (plaq_path_corner C.wilsonPlaq_conj C.wilsonPlaq_inv U _ _ _ _ _).trans
    (plaq_orbitFace C.wilsonPlaq_inv g x U)

/-- **THE SUM OF THE IMAGES OF THE PLAQUETTE LOOP IS A MULTIPLE OF THE CUBE FIELD.** -/
theorem sum_loop_orbit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hs1 : C.wilsonPlaq 1 ≠ 0) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    ∑ g : SignedPerm4, closedLoopMonomial C.rep (actCellClosedLoopPoly g plaqLoop) x U =
      384 * C.wilsonPlaq 1 * plaqCubeCellField C.wilsonPlaq x U := by
  rw [Finset.sum_congr rfl fun g _ ↦ loop_orbit_term C g x U]
  exact (sum_orbitFace fun f ↦
    C.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))).trans
    (sixteen_sum_faces hs1 x U)

end Loops

/-! ## Section 2. One plaquette more in the subtraction list of a row -/

/-- The word of one plaquette. -/
def plaqWord : DisplacedPlaqMonomial4D := [(0, 0, 1)]

/-- The largest entry of a list of numbers, and at least one, is at least one. -/
theorem one_le_foldr_max {α : Type*} (f : α → ℕ) (l : List α) :
    1 ≤ (l.map f).foldr max 1 := by
  induction l with
  | nil => exact le_rfl
  | cons a rest ih => exact ih.trans (le_max_right _ _)

/-- An entry of a list of numbers is at most the largest entry. -/
theorem le_foldr_max {α : Type*} (f : α → ℕ) {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).foldr max 1 := by
  induction l with
  | nil => cases ha
  | cons b rest ih =>
      rcases List.mem_cons.1 ha with h | h
      · subst h
        exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- The images of two lists of words joined together are the joined images. -/
theorem expandSignedPermPlaqList_append (l l' : List (ℝ × DisplacedPlaqMonomial4D)) :
    expandSignedPermPlaqList (l ++ l') =
      expandSignedPermPlaqList l ++ expandSignedPermPlaqList l' := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      rw [List.cons_append]
      simp only [expandSignedPermPlaqList, ih, List.append_assoc]

/-- The images of two lists of loop monomials joined together are the joined images. -/
theorem expandSignedPermLoopList_append (l l' : List (ℝ × ClosedLoopPoly4D)) :
    expandSignedPermLoopList (l ++ l') =
      expandSignedPermLoopList l ++ expandSignedPermLoopList l' := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      rw [List.cons_append]
      simp only [expandSignedPermLoopList, ih, List.append_assoc]

/-- The word of one plaquette is a valid subtraction at every word that is not empty. -/
theorem tunedPlaqSubValid_plaqWord {w : DisplacedPlaqMonomial4D} (hw : w ≠ []) (κ : ℝ) :
    tunedPlaqSubValid w [(κ, plaqWord)] = [(κ, plaqWord)] := by
  unfold tunedPlaqSubValid
  refine List.filter_eq_self.2 fun r hr ↦ decide_eq_true ?_
  rw [List.mem_singleton] at hr
  rw [hr]
  refine ⟨List.length_pos_iff.2 hw, ?_⟩
  have h1 : plaqWordRadius plaqWord = 1 := by decide
  rw [h1]
  exact one_le_foldr_max _ w

/-- The radius of the plaquette loop. -/
theorem loopPolyRadius_plaqLoop : loopPolyRadius plaqLoop = 5 := by decide

/-- The plaquette loop is a valid subtraction at every loop monomial that is not empty and has
radius at least five. -/
theorem tunedLoopSubValid_plaqLoop {p : ClosedLoopPoly4D} (hp : p ≠ [])
    (hr5 : 5 ≤ loopPolyRadius p) (κ : ℝ) :
    tunedLoopSubValid p [(κ, plaqLoop)] = [(κ, plaqLoop)] := by
  unfold tunedLoopSubValid
  refine List.filter_eq_self.2 fun r hr ↦ decide_eq_true ?_
  rw [List.mem_singleton] at hr
  rw [hr]
  refine ⟨List.length_pos_iff.2 hp, ?_⟩
  rw [loopPolyRadius_plaqLoop]
  exact hr5

/-- A walk of one step is not closed. -/
theorem one_step_open : ∀ s : Fin 4 × Bool, netLoopDisp4D [s] ≠ 0 := by decide +kernel

/-- A closed walk of two steps goes back on its first step. -/
theorem two_steps_back : ∀ s₁ s₂ : Fin 4 × Bool,
    netLoopDisp4D [s₁, s₂] = 0 → s₂ = (s₁.1, !s₁.2) := by decide +kernel

/-- A walk of three steps is not closed. -/
theorem three_steps_open : ∀ s₁ s₂ s₃ : Fin 4 × Bool, netLoopDisp4D [s₁, s₂, s₃] ≠ 0 := by
  decide +kernel

/-- **A CLOSED WALK OF AT MOST THREE STEPS HAS THE HOLONOMY ONE.** -/
theorem holonomy_eq_one_of_short {G : Type*} [Group G] {N : Fin 4 → ℕ} (U : Link4D N → G)
    (y : Site4D N) : ∀ {steps : List (Fin 4 × Bool)}, steps.length ≤ 3 →
      netLoopDisp4D steps = 0 → pathHolonomy4D U y steps = 1
  | [], _, _ => rfl
  | [s], _, h => absurd h (one_step_open s)
  | [s₁, s₂], _, h => by
      have h2 := two_steps_back s₁ s₂ h
      subst h2
      obtain ⟨μ, dir⟩ := s₁
      cases dir
      · change (U (y - Pi.single μ 1, μ))⁻¹ * (U (y - Pi.single μ 1, μ) * 1) = 1
        rw [mul_one, inv_mul_cancel]
      · change U (y, μ) * ((U (y + Pi.single μ 1 - Pi.single μ 1, μ))⁻¹ * 1) = 1
        rw [add_sub_cancel_right, mul_one, mul_inv_cancel]
  | [s₁, s₂, s₃], _, h => absurd h (three_steps_open s₁ s₂ s₃)
  | _ :: _ :: _ :: _ :: _, hl, _ => by
      simp only [List.length_cons] at hl
      omega

/-- **A LOOP MONOMIAL THAT IS NOT CONSTANT HAS RADIUS AT LEAST FIVE**, the radius of the plaquette
loop. -/
theorem five_le_loopPolyRadius {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {p : ClosedLoopPoly4D} (hp : IsNontrivialClosedLoopPoly4D R p) :
    5 ≤ loopPolyRadius p := by
  by_contra hlt
  obtain ⟨⟨_, hact⟩, M, U₁, U₂, hne⟩ := hp
  refine hne ?_
  unfold closedLoopMonomial
  refine congrArg List.prod (List.map_congr_left fun item hitem ↦ ?_)
  have h1 : (∑ μ : Fin 4, (item.1 μ).natAbs) + item.2.1.length + 1 ≤ loopPolyRadius p :=
    le_foldr_max (fun it : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool ↦
      (∑ μ : Fin 4, (it.1 μ).natAbs) + it.2.1.length + 1) hitem
  have hlen : item.2.1.length ≤ 3 := by omega
  have h0 := (hact item hitem).1
  unfold closedLoopTraceObs
  rw [holonomy_eq_one_of_short U₁ _ hlen h0, holonomy_eq_one_of_short U₂ _ hlen h0]

section RowSums

variable {G : Type*} [Group G]

/-- **THE WORD COMBINATION WITH ONE PLAQUETTE MORE**: the entry `(κ, one plaquette)`, taken over its
384 images, adds `κ · 384 s(1)` times the cube field. -/
theorem displacedPlaqCombo_append_plaq {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) {N : Fin 4 → ℕ} (w : DisplacedPlaqMonomial4D)
    (A : List (ℝ × DisplacedPlaqMonomial4D)) (κ : ℝ) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqCombo s w (A ++ expandSignedPermPlaqList [(κ, plaqWord)]) x U =
      displacedPlaqCombo s w A x U + κ * (384 * s 1) * plaqCubeCellField s x U := by
  have h1 : ((expandSignedPermPlaqList [(κ, plaqWord)]).map
      fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U).sum =
      κ * (384 * s 1) * plaqCubeCellField s x U := by
    have h2 : (expandSignedPermPlaqList [(κ, plaqWord)]).map
        (fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U) =
        (Finset.univ : Finset SignedPerm4).toList.map
          fun g ↦ κ * displacedPlaqMonomial s (actCellPlaqWord g plaqWord) x U := by
      simp only [expandSignedPermPlaqList, List.append_nil, List.map_map, Function.comp_def]
    rw [h2, Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
      (fun g ↦ κ * displacedPlaqMonomial s (actCellPlaqWord g plaqWord) x U), ← Finset.mul_sum,
      mul_assoc]
    exact congrArg (fun r : ℝ ↦ κ * r) (sum_word_orbit hs_inv hs1 x U)
  unfold displacedPlaqCombo
  rw [List.map_append, List.sum_append, h1, add_assoc]

/-- **THE LOOP COMBINATION WITH ONE PLAQUETTE MORE.** -/
theorem closedLoopPolyCombo_append_plaq [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (hs1 : C.wilsonPlaq 1 ≠ 0) {N : Fin 4 → ℕ}
    (p : ClosedLoopPoly4D) (A : List (ℝ × ClosedLoopPoly4D)) (κ : ℝ) (x : Site4D N)
    (U : Link4D N → G) :
    closedLoopPolyCombo C.rep p (A ++ expandSignedPermLoopList [(κ, plaqLoop)]) x U =
      closedLoopPolyCombo C.rep p A x U +
        κ * (384 * C.wilsonPlaq 1) * plaqCubeCellField C.wilsonPlaq x U := by
  have h1 : ((expandSignedPermLoopList [(κ, plaqLoop)]).map
      fun q ↦ q.1 * closedLoopMonomial C.rep q.2 x U).sum =
      κ * (384 * C.wilsonPlaq 1) * plaqCubeCellField C.wilsonPlaq x U := by
    rw [sum_expandSignedPermLoop_eq, List.map_singleton, List.sum_singleton, mul_assoc]
    exact congrArg (fun r : ℝ ↦ κ * r) (sum_loop_orbit C hs1 x U)
  unfold closedLoopPolyCombo
  rw [List.map_append, List.sum_append, h1, add_assoc]

end RowSums

/-! ## Section 3. The centred fields, and one coefficient that is zero or one -/

section Fields

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The centred scaling of a field that is a multiple of `ψ` minus a constant, with the power of
the spacing that the raw fields carry: it is the centred scaling of `ψ`. -/
theorem centredShiftScale_raw {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {ψ : Site4D N → (Link4D N → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    {a : ℝ} (ha : a ≠ 0) (p : ℕ) (A κ' : ℝ) :
    centredShiftScale s (1 * a⁻¹ ^ p) β N (fun x U ↦ a ^ p * (A * (ψ x U - κ'))) =
      centredShiftScale s A β N ψ := by
  have h1 : (fun (x : Site4D N) (U : Link4D N → G) ↦ a ^ p * (A * (ψ x U - κ'))) =
      aff (a ^ p * A) κ' ψ := by
    funext x U
    unfold aff
    ring
  have h2 : a⁻¹ ^ p * a ^ p = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero p ha)]
  funext x U
  unfold centredShiftScale
  rw [h1, fieldMean_aff hs β (a ^ p * A) κ' hψ]
  unfold aff
  linear_combination (A * (ψ x U - fieldMean s β N ψ)) * h2

/-- The centred scaling of a sum: when `Z κ = c Z'`, the field `ψ + κ χ` scaled by `Z` is the field
`ψ` scaled by `Z` plus `c` times the field `χ` scaled by `Z'`. -/
theorem centredShiftScale_add {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {ψ χ : Site4D N → (Link4D N → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    (hχ : ∀ x, Continuous (χ x)) {Z Z' κ c : ℝ} (hZ : Z * κ = c * Z') :
    centredShiftScale s Z β N (fun x U ↦ ψ x U + κ * χ x U) =
      fun x U ↦ centredShiftScale s Z β N ψ x U + c * centredShiftScale s Z' β N χ x U := by
  have hm : fieldMean s β N (fun x U ↦ ψ x U + κ * χ x U) =
      fieldMean s β N ψ + κ * fieldMean s β N χ := by
    unfold fieldMean
    exact (ymExpect4D_add G hs β N (hψ 0) (continuous_const.mul (hχ 0))).trans
      (congrArg (fun r : ℝ ↦ ymExpect4D G s β N (ψ 0) + r)
        (ymExpect4D_const_mul G s β N κ (χ 0)))
  funext x U
  unfold centredShiftScale aff
  rw [hm]
  linear_combination (χ x U - fieldMean s β N χ) * hZ

/-- **THE MIXED TWO-POINT FUNCTION OF THE LATTICE IS LINEAR IN ITS FIRST FIELD.** -/
theorem latticeMixedSchwinger_add_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (a : ℝ) {X Y W : Site4D N → (Link4D N → G) → ℝ}
    (hX : ∀ x, Continuous (X x)) (hY : ∀ x, Continuous (Y x)) (hW : ∀ x, Continuous (W x))
    (c : ℝ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    latticeMixedSchwinger s β N a 2 ![fun x U ↦ X x U + c * Y x U, W] F =
      latticeMixedSchwinger s β N a 2 ![X, W] F +
        (c : ℂ) * latticeMixedSchwinger s β N a 2 ![Y, W] F := by
  have hcorr : ∀ x : SpacetimeN 2,
      latticeMixedSiteCorr s β N a 2 ![fun x U ↦ X x U + c * Y x U, W] x =
        latticeMixedSiteCorr s β N a 2 ![X, W] x +
          c * latticeMixedSiteCorr s β N a 2 ![Y, W] x := by
    intro x
    let p := idxSite N (cellIdx a 2 x 0)
    let q := idxSite N (cellIdx a 2 x 1)
    have h2 : ∀ φ₁ φ₂ : Site4D N → (Link4D N → G) → ℝ,
        latticeMixedSiteCorr s β N a 2 ![φ₁, φ₂] x =
          ymExpect4D G s β N (fun U ↦ φ₁ p U * φ₂ q U) := by
      intro φ₁ φ₂
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
      exact Fin.prod_univ_two _
    have hF : Continuous (fun U : Link4D N → G ↦ X p U * W q U) := (hX p).mul (hW q)
    have hF' : Continuous (fun U : Link4D N → G ↦ c * (Y p U * W q U)) :=
      continuous_const.mul ((hY p).mul (hW q))
    rw [h2, h2, h2]
    refine Eq.trans ?_ ((ymExpect4D_add G hs β N hF hF').trans
      (congrArg (fun r : ℝ ↦ ymExpect4D G s β N (fun U ↦ X p U * W q U) + r)
        (ymExpect4D_const_mul G s β N c fun U ↦ Y p U * W q U)))
    refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
    ring
  have hint : ∀ φs : Fin 2 → Site4D N → (Link4D N → G) → ℝ,
      Integrable (fun x : SpacetimeN 2 ↦
        F x * ((latticeMixedSiteCorr s β N a 2 φs x : ℝ) : ℂ)) volume := fun φs ↦
    F.integrable.mul_of_top_left (memLp_latticeMixedSiteCorr s β N a 2 φs)
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul,
    ← integral_add (hint _) ((hint _).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hcorr x]
  push_cast
  ring

/-- **ZERO OR ONE.** For two complex numbers `A`, `B`: one of `A`, `A + B` has at least half the
absolute value of `B`. -/
theorem exists_zero_or_one (A B : ℂ) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ‖B‖ / 2 ≤ ‖A + (c : ℂ) * B‖ := by
  by_cases h : ‖B‖ / 2 ≤ ‖A‖
  · exact ⟨0, Or.inl rfl, by rwa [Complex.ofReal_zero, zero_mul, add_zero]⟩
  · refine ⟨1, Or.inr rfl, ?_⟩
    rw [Complex.ofReal_one, one_mul]
    have h1 : ‖B‖ ≤ ‖A + B‖ + ‖A‖ := by
      have h2 := norm_sub_le (A + B) A
      rwa [add_sub_cancel_left] at h2
    rw [not_le] at h
    linarith

end Fields

/-! ## Section 4. The rows of a tower along a two-loop schedule -/

section Rows

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A lattice field at every rung of a two-loop schedule. -/
abbrev RungField (G : Type) (M₁ : ℕ) (K : ℕ → ℕ) : Type :=
  ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
    (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ

variable (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
  (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- **THE SCALAR FIELD AT EVERY RUNG**: the centred cube field times its scale `c_R⁻¹ a⁻⁴`. -/
def scalarField : RungField G M₁ K := fun m ↦
  rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))

/-- **THE FIELD OF THE ROW OF A WORD** in a tower: its combination, centred, times its
multiplier. -/
def wordRowField (b : CurvatureRenormTower4D) (w : DisplacedPlaqMonomial4D) :
    RungField G M₁ K := fun m ↦
  centredShiftScale L.carrier.wilsonPlaq (b.Z_poly w m) (twoLoopBetaSchedule G L β_cross δβ m)
    (cube4 (twoLoopTorusSide M₁ K m))
    (displacedPlaqCombo L.carrier.wilsonPlaq w (b.polyMix w m))

/-- **THE FIELD OF THE ROW OF A LOOP MONOMIAL** in a tower. -/
def loopRowField (b : CurvatureRenormTower4D) (p : ClosedLoopPoly4D) :
    RungField G M₁ K := fun m ↦
  centredShiftScale L.carrier.wilsonPlaq (b.Z_loopPoly p m)
    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
    (closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m))

/-- The mixed two-point function of two fields at a rung, at a test function. -/
def rungPair (X Y : RungField G M₁ K) (F : SchwartzMap (SpacetimeN 2) ℂ) (m : ℕ) : ℂ :=
  latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![X m, Y m] F

/-- **AN ALIGNED COEFFICIENT.** A coefficient that is zero or one at every rung, such that the pair
of the field `X` with the scalar field, plus the coefficient times the pair of the scalar field
with itself, has at least half the absolute value of the latter. -/
def AlignedCoefficient (X : RungField G M₁ K) (F : SchwartzMap (SpacetimeN 2) ℂ)
    (c : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, (c m = 0 ∨ c m = 1) ∧
    ‖rungPair L ℓ_conf M₁ β_cross δβ K (scalarField L ℓ_conf M₁ β_cross δβ K)
        (scalarField L ℓ_conf M₁ β_cross δβ K) F m‖ / 2 ≤
      ‖rungPair L ℓ_conf M₁ β_cross δβ K X (scalarField L ℓ_conf M₁ β_cross δβ K) F m +
        (c m : ℂ) * rungPair L ℓ_conf M₁ β_cross δβ K (scalarField L ℓ_conf M₁ β_cross δβ K)
          (scalarField L ℓ_conf M₁ β_cross δβ K) F m‖

/-- **EVERY FIELD HAS AN ALIGNED COEFFICIENT.** -/
theorem exists_alignedCoefficient (X : RungField G M₁ K) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    ∃ c : ℕ → ℝ, AlignedCoefficient L ℓ_conf M₁ β_cross δβ K X F c :=
  ⟨fun _ ↦ (exists_zero_or_one _ _).choose, fun _ ↦ (exists_zero_or_one _ _).choose_spec⟩

/-- The scalar field is continuous in the links. -/
theorem continuous_scalarField (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    Continuous (scalarField L ℓ_conf M₁ β_cross δβ K m x) :=
  cont_aff _ _ (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x

/-- The field of the row of a word is continuous in the links. -/
theorem continuous_wordRowField (b : CurvatureRenormTower4D) (w : DisplacedPlaqMonomial4D)
    (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    Continuous (wordRowField L M₁ β_cross δβ K b w m x) :=
  cont_aff _ _ (fun y ↦ continuous_displacedPlaqCombo L.carrier.continuous_wilsonPlaq w _ y) x

/-- The field of the row of a loop monomial is continuous in the links. -/
theorem continuous_loopRowField (b : CurvatureRenormTower4D) (p : ClosedLoopPoly4D)
    (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    Continuous (loopRowField L M₁ β_cross δβ K b p m x) :=
  cont_aff _ _ (fun y ↦ continuous_closedLoopPolyCombo L.carrier.rep p _ y) x

/-- **THE ROW OF A WORD WITH ONE PLAQUETTE MORE IS THE ROW PLUS A MULTIPLE OF THE SCALAR FIELD.** -/
theorem wordRowField_add {b b' : CurvatureRenormTower4D} {w : DisplacedPlaqMonomial4D} {m : ℕ}
    {κ c : ℝ} (hZ : b'.Z_poly w m = b.Z_poly w m)
    (hmix : b'.polyMix w m = b.polyMix w m ++ expandSignedPermPlaqList [(κ, plaqWord)])
    (hκ : b.Z_poly w m * (κ * (384 * L.carrier.wilsonPlaq 1)) =
      c * canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m) :
    wordRowField L M₁ β_cross δβ K b' w m = fun x U ↦
      wordRowField L M₁ β_cross δβ K b w m x U +
        c * scalarField L ℓ_conf M₁ β_cross δβ K m x U := by
  have h1 : displacedPlaqCombo L.carrier.wilsonPlaq w (b'.polyMix w m) =
      fun (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) ↦
        displacedPlaqCombo L.carrier.wilsonPlaq w (b.polyMix w m) x U +
          κ * (384 * L.carrier.wilsonPlaq 1) *
            plaqCubeCellField L.carrier.wilsonPlaq x U := by
    funext x U
    rw [hmix]
    exact displacedPlaqCombo_append_plaq L.carrier.wilsonPlaq_inv
      (wilsonPlaq_one_pos L.carrier).ne' w _ κ x U
  unfold wordRowField
  rw [h1, hZ]
  exact centredShiftScale_add L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_displacedPlaqCombo L.carrier.continuous_wilsonPlaq w _ x)
    (fun x ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x) hκ

/-- **THE ROW OF A LOOP MONOMIAL WITH ONE PLAQUETTE MORE.** -/
theorem loopRowField_add {b b' : CurvatureRenormTower4D} {p : ClosedLoopPoly4D} {m : ℕ}
    {κ c : ℝ} (hZ : b'.Z_loopPoly p m = b.Z_loopPoly p m)
    (hmix : b'.loopPolyMix p m =
      b.loopPolyMix p m ++ expandSignedPermLoopList [(κ, plaqLoop)])
    (hκ : b.Z_loopPoly p m * (κ * (384 * L.carrier.wilsonPlaq 1)) =
      c * canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m) :
    loopRowField L M₁ β_cross δβ K b' p m = fun x U ↦
      loopRowField L M₁ β_cross δβ K b p m x U +
        c * scalarField L ℓ_conf M₁ β_cross δβ K m x U := by
  have h1 : closedLoopPolyCombo L.carrier.rep p (b'.loopPolyMix p m) =
      fun (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) ↦
        closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m) x U +
          κ * (384 * L.carrier.wilsonPlaq 1) *
            plaqCubeCellField L.carrier.wilsonPlaq x U := by
    funext x U
    rw [hmix]
    exact closedLoopPolyCombo_append_plaq L.carrier (wilsonPlaq_one_pos L.carrier).ne' p _ κ x U
  unfold loopRowField
  rw [h1, hZ]
  exact centredShiftScale_add L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_closedLoopPolyCombo L.carrier.rep p _ x)
    (fun x ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x) hκ

variable {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)

/-- From its switch level on, the scaled raw field of the scalar channel is the scalar field. -/
theorem raw_scalar (hℓ : 0 < ℓ_conf) (b : CurvatureRenormTower4D)
    (p_uv : FullChannelIdx4D → ℕ) {m : ℕ}
    (hm : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
      (embedTag4D .scalar0pp) ≤ m) :
    centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .scalar0pp)))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (embedTag4D .scalar0pp) m) =
      scalarField L ℓ_conf M₁ β_cross δβ K m := by
  have ha : twoLoopSpacing ℓ_conf M₁ m ≠ 0 :=
    ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).ne'
  have h1 : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (embedTag4D .scalar0pp) m =
      fun x U ↦ twoLoopSpacing ℓ_conf M₁ m ^ (p_uv (embedTag4D .scalar0pp)) *
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
          (plaqCubeCellField L.carrier.wilsonPlaq x U -
            fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField L.carrier.wilsonPlaq))) := by
    funext x U
    unfold idcRawField
    simp only [ite_eq_left hm]
    rfl
  rw [h1]
  exact centredShiftScale_raw L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x) ha _ _ _

/-- From its switch level on, the scaled raw field of the channel of a word is the field of its
row. -/
theorem raw_word (hℓ : 0 < ℓ_conf) (b : CurvatureRenormTower4D)
    (p_uv : FullChannelIdx4D → ℕ) (w : DisplacedPlaqMonomial4D) {m : ℕ}
    (hm : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) (embedPoly4D w) ≤ m) :
    centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedPoly4D w)))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (embedPoly4D w) m) =
      wordRowField L M₁ β_cross δβ K b w m := by
  have ha : twoLoopSpacing ℓ_conf M₁ m ≠ 0 :=
    ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).ne'
  have h1 : ∃ κ' : ℝ, idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (embedPoly4D w) m =
      fun x U ↦ twoLoopSpacing ℓ_conf M₁ m ^ (p_uv (embedPoly4D w)) *
        (b.Z_poly w m *
          (displacedPlaqCombo L.carrier.wilsonPlaq w (b.polyMix w m) x U - κ')) := by
    refine ⟨(mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ)
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)).c_poly w m, ?_⟩
    funext x U
    unfold idcRawField
    simp only [ite_eq_left hm]
    rfl
  obtain ⟨κ', h1⟩ := h1
  rw [h1]
  exact centredShiftScale_raw L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_displacedPlaqCombo L.carrier.continuous_wilsonPlaq w _ x) ha _ _ _

/-- From its switch level on, the scaled raw field of the channel of a loop monomial is the field
of its row. -/
theorem raw_loop (hℓ : 0 < ℓ_conf) (b : CurvatureRenormTower4D)
    (p_uv : FullChannelIdx4D → ℕ) (p : ClosedLoopPoly4D) {m : ℕ}
    (hm : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
      (embedLoopPoly4D p) ≤ m) :
    centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedLoopPoly4D p)))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (embedLoopPoly4D p) m) =
      loopRowField L M₁ β_cross δβ K b p m := by
  have ha : twoLoopSpacing ℓ_conf M₁ m ≠ 0 :=
    ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).ne'
  have h1 : ∃ κ' : ℝ, idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (embedLoopPoly4D p) m =
      fun x U ↦ twoLoopSpacing ℓ_conf M₁ m ^ (p_uv (embedLoopPoly4D p)) *
        (b.Z_loopPoly p m *
          (closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m) x U - κ')) := by
    refine ⟨(mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ)
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)).c_loopPoly p m, ?_⟩
    funext x U
    unfold idcRawField
    simp only [ite_eq_left hm]
    rfl
  obtain ⟨κ', h1⟩ := h1
  rw [h1]
  exact centredShiftScale_raw L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_closedLoopPolyCombo L.carrier.rep p _ x) ha _ _ _

/-- **THE FLOOR OF AN ALIGNED ROW.** Let `f` be a time-positive test function at which the pair of
the scalar field with itself stays at or above `v₀ > 0` at all large rungs, `X` a field at every
rung with an aligned coefficient `c` at the reflected pair of `f`, and let the scaled raw field of
the channel `α` of the tower `b'` be `X + c φ` at all large rungs, `φ` the scalar field. Then the
channel `α`, against the scalar channel at `f`, has a floor of its overlap at the lattice. -/
theorem channel_floor_of_aligned {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hℓ : 0 < ℓ_conf)
    (b' : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D)
    {R t v₀ : ℝ} (hR : 0 < R) (ht : 0 < t) {f : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) (hv₀ : 0 < v₀)
    (hfl : ∀ᶠ m : ℕ in atTop, v₀ ≤ ‖rungPair L ℓ_conf M₁ β_cross δβ K
      (scalarField L ℓ_conf M₁ β_cross δβ K) (scalarField L ℓ_conf M₁ β_cross δβ K)
      (reflPairOf hR ht hf hf).1 m‖)
    {X : RungField G M₁ K} (hX : ∀ m x, Continuous (X m x)) {c : ℕ → ℝ}
    (hc : AlignedCoefficient L ℓ_conf M₁ β_cross δβ K X (reflPairOf hR ht hf hf).1 c)
    (hadd : ∀ᶠ m : ℕ in atTop,
      centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b') p_uv α m) =
      fun x U ↦ X m x U + c m * scalarField L ℓ_conf M₁ β_cross δβ K m x U) :
    ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b' p_uv α := by
  refine ⟨1, fun _ ↦ α, 0, rfl, R, t, v₀ / 2, hR, ht, f, hf, fun _ ↦ embedTag4D .scalar0pp,
    fun _ ↦ f, fun _ ↦ hf, half_pos hv₀, ?_⟩
  filter_upwards [hfl, hadd, eventually_ge_atTop (idcSwitchLevel
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b') (embedTag4D .scalar0pp))] with m h1 h2 h3
  rw [Matrix.det_fin_one, hplaq]
  change v₀ / 2 ≤ ‖latticeMixedSchwinger L.carrier.wilsonPlaq
    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) 2
    ![centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b') p_uv α m),
      centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .scalar0pp)))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b') p_uv (embedTag4D .scalar0pp) m)]
    (reflPairOf hR ht hf hf).1‖
  rw [h2, raw_scalar L ℓ_conf M₁ β_cross δβ K F_faith hℓ b' p_uv h3,
    latticeMixedSchwinger_add_mul L.carrier.continuous_wilsonPlaq _ _ (hX m)
      (continuous_scalarField L ℓ_conf M₁ β_cross δβ K m)
      (continuous_scalarField L ℓ_conf M₁ β_cross δβ K m)]
  exact (div_le_div_of_nonneg_right h1 zero_le_two).trans (hc m).2

/-- **THE FLOOR OF THE SCALAR FIELD FROM THE SECOND PREMISE.** From the second premise with moment
bounds along the schedule, for a carrier with the plaquette function and the Killing ratio of the
group: there is a time-positive test function at which the pair of the scalar field with itself
stays away from zero at all large rungs. -/
theorem exists_scalar_floor {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    (hℓ : 0 < ℓ_conf)
    (h : CoverAnnulusOrdersLayer2AHyp L F_sc ℓ_conf M₁ K (twoLoopBetaSchedule G L β_cross δβ)) :
    ∃ (R t v₀ : ℝ) (hR : 0 < R) (ht : 0 < t) (f : SchwartzMap Spacetime4 ℂ)
      (hf : TimePositive R t f), 0 < v₀ ∧
      ∀ᶠ m : ℕ in atTop, v₀ ≤ ‖rungPair L ℓ_conf M₁ β_cross δβ K
        (scalarField L ℓ_conf M₁ β_cross δβ K) (scalarField L ℓ_conf M₁ β_cross δβ K)
        (reflPairOf hR ht hf hf).1 m‖ := by
  obtain ⟨_, _, aSeq, s₁, _, _, _, _, _, _, _, _, hcoarse, _⟩ := h
  obtain ⟨_, _, s₀, _, v₀, _, hv₀, _, hv⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L F_sc hℓ K
      (twoLoopBetaSchedule G L β_cross δβ) aSeq s₁ hcoarse
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  refine ⟨B.R, B.t₀, v₀, B.hR, B.ht₀, B.f, ⟨B.hf_bdd, B.hf_pos⟩, hv₀, ?_⟩
  filter_upwards [hv] with m hm
  refine hm.trans ?_
  rw [hplaq, hcR]
  have h1 := latVar_aff L.carrier.continuous_wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
    (twoLoopSpacing ℓ_conf M₁ m)
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
    (fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
      (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField L.carrier.wilsonPlaq))
    (fun x : Site4D (cube4 (twoLoopTorusSide M₁ K m)) ↦
      continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
    (plaqCubeCellField_shift L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
  refine h1.symm.le.trans ?_
  unfold latVar
  refine (sub_le_self _ (sq_nonneg _)).trans ((Complex.re_le_norm _).trans (le_of_eq ?_))
  have h2 : (![scalarField L ℓ_conf M₁ β_cross δβ K m, scalarField L ℓ_conf M₁ β_cross δβ K m] :
      Fin 2 → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) =
      fun _ ↦ scalarField L ℓ_conf M₁ β_cross δβ K m := by
    funext i
    fin_cases i <;> rfl
  unfold rungPair
  rw [h2]
  rfl

end Rows

/-! ## Section 5. The heads, and lists with one entry more -/

section Heads

open private ozpkDecodeFigEightSpatial ozpkDecodeEmCovDerivSpatial from
  Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D

/-- **A HEAD**: a loop monomial whose row in the hypercubic tower is a component of the product of
two curvatures or of its first difference in time: the figure eight of two plaquettes at spatial
directions, or the electric-magnetic lollipop at spatial directions. -/
def IsLoopHead (p : ClosedLoopPoly4D) : Prop :=
  (∃ a b c d' : Fin 4, p = figEightHead a b c d' ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d' ≠ 0) ∨
    ∃ j k l : Fin 4, p = emCovDerivHead j k l ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0

/-- **THE ROW OF A LOOP MONOMIAL THAT IS NO HEAD IS THE GENERIC ONE** in the hypercubic tower: its
384 images under the signed permutations. -/
theorem loopPolyMix_eq_generic {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    {p : ClosedLoopPoly4D} (hp : ¬ IsLoopHead p) (m : ℕ) :
    (hypercubicReflWiredTower4D a_lat ha_pos).loopPolyMix p m = genericLoopMix p := by
  have hf8 : ozpkDecodeFigEightSpatial p = none := by
    cases h : ozpkDecodeFigEightSpatial p with
    | none => rfl
    | some abcd =>
        obtain ⟨a, b, c, d'⟩ := abcd
        refine absurd (Or.inl ⟨a, b, c, d', ?_⟩) hp
        unfold ozpkDecodeFigEightSpatial at h
        split at h
        · next δ a₁ b₁ a₂ b₂ d₁ c₁ d₂ c₂ =>
            split_ifs at h with hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, ha, hb, hc, hd'⟩
            exact ⟨rfl, ha, hb, hc, hd'⟩
        · cases h
  have hem : ozpkDecodeEmCovDerivSpatial p = none := by
    cases h : ozpkDecodeEmCovDerivSpatial p with
    | none => rfl
    | some jkl =>
        obtain ⟨j, k, l⟩ := jkl
        refine absurd (Or.inr ⟨j, k, l, ?_⟩) hp
        unfold ozpkDecodeEmCovDerivSpatial at h
        split at h
        · next δ z1 j1 z2 j2 z3 l1 k1 l2 k2 z4 =>
            split_ifs at h with hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hj, hk, hl⟩
            exact ⟨rfl, hj, hk, hl⟩
        · cases h
  change (match ozpkDecodeFigEightSpatial p, ozpkDecodeEmCovDerivSpatial p with
    | some (a', b', c', d''), _ => figEightMix a' b' c' d''
    | none, some (j', k', l') => emCovDerivMix j' k' l'
    | none, none => _) = _
  rw [hf8, hem, genericLoopMix]

end Heads

/-- The subtraction lists `S` with one entry more at every word: the word of one plaquette, with the
coefficient `κ w m`. -/
def withPlaqEntry (κ : DisplacedPlaqMonomial4D → ℕ → ℝ)
    (S : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)) :
    DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D) :=
  fun w m ↦ S w m ++ [(κ w m, plaqWord)]

/-- The subtraction lists `S` with one entry more at every loop monomial: the plaquette loop, with
the coefficient `κ p m`. -/
def withLoopEntry (κ : ClosedLoopPoly4D → ℕ → ℝ)
    (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)) :
    ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D) :=
  fun p m ↦ S p m ++ [(κ p m, plaqLoop)]

/-- The valid part of a list with one more plaquette entry, at a word that is not empty. -/
theorem tunedPlaqSubValid_append {w : DisplacedPlaqMonomial4D} (hw : w ≠ [])
    (l : List (ℝ × DisplacedPlaqMonomial4D)) (κ : ℝ) :
    tunedPlaqSubValid w (l ++ [(κ, plaqWord)]) =
      tunedPlaqSubValid w l ++ [(κ, plaqWord)] := by
  have h := tunedPlaqSubValid_plaqWord hw κ
  unfold tunedPlaqSubValid at h ⊢
  rw [List.filter_append, h]

/-- The valid part of a list with one more plaquette loop, at a loop monomial that is not empty and
has radius at least five. -/
theorem tunedLoopSubValid_append {p : ClosedLoopPoly4D} (hp : p ≠ [])
    (hr5 : 5 ≤ loopPolyRadius p) (l : List (ℝ × ClosedLoopPoly4D)) (κ : ℝ) :
    tunedLoopSubValid p (l ++ [(κ, plaqLoop)]) =
      tunedLoopSubValid p l ++ [(κ, plaqLoop)] := by
  have h := tunedLoopSubValid_plaqLoop hp hr5 κ
  unfold tunedLoopSubValid at h ⊢
  rw [List.filter_append, h]

/-- The sum of two sequences with polynomial bounds in the inverse of a spacing that never exceeds
its first value has a polynomial bound. -/
theorem polyBound_add {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : ∀ m, a m ≤ a 0) {f g : ℕ → ℝ}
    (hf : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m, f m ≤ C * (a m)⁻¹ ^ q)
    (hg : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m, g m ≤ C * (a m)⁻¹ ^ q) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m, f m + g m ≤ C * (a m)⁻¹ ^ q := by
  obtain ⟨C₁, q₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, q₂, hC₂, h₂⟩ := hg
  have hpow : ∀ (m p q : ℕ), (a m)⁻¹ ^ p ≤ a 0 ^ q * (a m)⁻¹ ^ (p + q) := by
    intro m p q
    have h3 : (a m)⁻¹ ^ p = a m ^ q * (a m)⁻¹ ^ (p + q) := by
      rw [pow_add, mul_comm ((a m)⁻¹ ^ p), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ha m).ne',
        one_pow, one_mul]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha m).le (ha0 m) q)
      (pow_nonneg (inv_nonneg.2 (ha m).le) _)
  refine ⟨C₁ * a 0 ^ q₂ + C₂ * a 0 ^ q₁, q₁ + q₂,
    add_nonneg (mul_nonneg hC₁ (pow_nonneg (ha 0).le _))
      (mul_nonneg hC₂ (pow_nonneg (ha 0).le _)), fun m ↦ ?_⟩
  have h3 := (h₁ m).trans (mul_le_mul_of_nonneg_left (hpow m q₁ q₂) hC₁)
  have h4 := (h₂ m).trans (mul_le_mul_of_nonneg_left (hpow m q₂ q₁) hC₂)
  rw [add_comm q₂ q₁] at h4
  calc f m + g m ≤ C₁ * (a 0 ^ q₂ * (a m)⁻¹ ^ (q₁ + q₂)) +
        C₂ * (a 0 ^ q₁ * (a m)⁻¹ ^ (q₁ + q₂)) := add_le_add h3 h4
    _ = (C₁ * a 0 ^ q₂ + C₂ * a 0 ^ q₁) * (a m)⁻¹ ^ (q₁ + q₂) := by ring

section Entry

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]

/-- **THE COEFFICIENT OF THE ENTRY**: the number `κ` with `Z κ · 384 s(1) = c` times the scale of
the scalar field. -/
def entryCoefficient (Z c : ℝ) (m : ℕ) : ℝ :=
  c * canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m /
    (Z * (384 * L.carrier.wilsonPlaq 1))

omit [NeZero M₁] in
/-- The defining relation of the coefficient of the entry. -/
theorem mul_entryCoefficient {Z : ℝ} (hZ : Z ≠ 0) (c : ℝ) (m : ℕ) :
    Z * (entryCoefficient L ℓ_conf M₁ Z c m * (384 * L.carrier.wilsonPlaq 1)) =
      c * canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m := by
  have h1 : L.carrier.wilsonPlaq 1 ≠ 0 := (wilsonPlaq_one_pos L.carrier).ne'
  unfold entryCoefficient
  field_simp

/-- **THE COEFFICIENT OF THE ENTRY IS AT MOST A POWER OF THE INVERSE SPACING**, for coefficients `c`
that are zero or one, when the inverse of the multiplier is. -/
theorem entryCoefficient_poly (hℓ : 0 < ℓ_conf) {Z : ℕ → ℝ} (hZ : ∀ m, 0 < Z m)
    (hZinv : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m,
      (Z m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    {c : ℕ → ℝ} (hc : ∀ m, c m = 0 ∨ c m = 1) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m,
      |entryCoefficient L ℓ_conf M₁ (Z m) (c m) m| ≤
        C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q := by
  obtain ⟨C, q, hC, h⟩ := hZinv
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  have hk : 0 < (killingRatio L)⁻¹ := inv_pos.2 (killingRatio_pos L)
  refine ⟨(killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) * C, 4 + q, by positivity,
    fun m ↦ ?_⟩
  have hai : 0 < (twoLoopSpacing ℓ_conf M₁ m)⁻¹ := inv_pos.2 (ha m)
  have hcm : |c m| ≤ 1 := by
    rcases hc m with h0 | h0 <;> rw [h0] <;> norm_num
  have h1 : entryCoefficient L ℓ_conf M₁ (Z m) (c m) m =
      c m * ((killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) *
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 * (Z m)⁻¹) := by
    unfold entryCoefficient canonicalCubeScale
    have h2 := (hZ m).ne'
    field_simp
  have h3 : 0 ≤ (killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) *
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 := by positivity
  have h4 : 0 ≤ (killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) *
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 * (Z m)⁻¹ :=
    mul_nonneg h3 (inv_nonneg.2 (hZ m).le)
  rw [h1, abs_mul, abs_of_nonneg h4]
  refine (mul_le_of_le_one_left h4 hcm).trans ((mul_le_mul_of_nonneg_left (h m) h3).trans_eq ?_)
  rw [pow_add]
  ring

end Entry

/-- The sum of the absolute coefficients of a list with one entry more. -/
theorem sum_abs_append_single {α : Type*} (l : List (ℝ × α)) (κ : ℝ) (u : α) :
    ((l ++ [(κ, u)]).map fun r ↦ |r.1|).sum = (l.map fun r ↦ |r.1|).sum + |κ| := by
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

section EndTheorem

open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

open Aperanton.TunedTowerWithLoopSubtractions4D (su2LoopSubTower su2LoopSubTower_classLaws)

open Aperanton.ChannelFamiliesFromLatticeOverlaps4D

/-! ## Section 6. The floors of SU(2), and the end theorem -/

/-- The multiplier of the row of a word in the tower of root 2650 at a rung. -/
abbrev wordMultiplier (ℓ_conf : ℝ) (M : ℕ) (w : DisplacedPlaqMonomial4D) (m : ℕ) : ℝ :=
  (twoLoopSpacing ℓ_conf M m)⁻¹ ^ canonicalReflWiredPUV (embedPoly4D w)

/-- The multiplier of the row of a loop monomial in the tower of root 2650 at a rung. -/
abbrev loopMultiplier (ℓ_conf : ℝ) (M : ℕ) (ζL : ClosedLoopPoly4D → ℕ → ℝ)
    (p : ClosedLoopPoly4D) (m : ℕ) : ℝ :=
  ζL p m * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p)

/-- **THE COEFFICIENTS OF THE PLAQUETTE ENTRY OF THE WORD ROWS** for the coefficients `cw`. -/
def wordEntry (ℓ_conf : ℝ) (M : ℕ) [NeZero M] (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) :
    DisplacedPlaqMonomial4D → ℕ → ℝ :=
  fun w m ↦ entryCoefficient L₂ ℓ_conf M (wordMultiplier ℓ_conf M w m) (cw w m) m

/-- **THE COEFFICIENTS OF THE PLAQUETTE ENTRY OF THE LOOP ROWS** for the coefficients `cl`. -/
def loopEntry (ℓ_conf : ℝ) (M : ℕ) [NeZero M] (ζL cl : ClosedLoopPoly4D → ℕ → ℝ) :
    ClosedLoopPoly4D → ℕ → ℝ :=
  fun p m ↦ entryCoefficient L₂ ℓ_conf M (loopMultiplier ℓ_conf M ζL p m) (cl p m) m

/-- The spacing of a two-loop schedule never exceeds its first value. -/
theorem twoLoopSpacing_le_first {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M : ℕ) [NeZero M] (m : ℕ) :
    twoLoopSpacing ℓ_conf M m ≤ twoLoopSpacing ℓ_conf M 0 := by
  rw [twoLoopSpacing_eq_div_two_pow hℓ (NeZero.pos M) m]
  exact div_le_self ((twoLoopSpacing_properties hℓ (NeZero.pos M)).1 0).le
    (one_le_pow₀ one_le_two)

/-- **THE LISTS WITH THE PLAQUETTE ENTRY KEEP THEIR POLYNOMIAL BOUNDS.** For coefficients that are
zero or one, when the inverse factors of the loop multipliers have polynomial bounds. -/
theorem polyBounds_withEntries {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M : ℕ) [NeZero M]
    {polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)}
    {loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)}
    {ζL : ClosedLoopPoly4D → ℕ → ℝ} (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hζL_low : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (ζL p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {cw : DisplacedPlaqMonomial4D → ℕ → ℝ} (hcw : ∀ w m, cw w m = 0 ∨ cw w m = 1)
    {cl : ClosedLoopPoly4D → ℕ → ℝ} (hcl : ∀ p m, cl p m = 0 ∨ cl p m = 1) :
    (∀ w : DisplacedPlaqMonomial4D, ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
      (((withPlaqEntry (wordEntry ℓ_conf M cw) polySub w m).map fun r ↦ |r.1|).sum) ≤
        C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s) ∧
    (∀ p : ClosedLoopPoly4D, ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
      (((withLoopEntry (loopEntry ℓ_conf M ζL cl) loopSub p m).map fun r ↦ |r.1|).sum) ≤
        C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  have ha0 := twoLoopSpacing_le_first hℓ M
  have hpow : ∀ (k m : ℕ), ((twoLoopSpacing ℓ_conf M m)⁻¹ ^ k)⁻¹ ≤
      twoLoopSpacing ℓ_conf M 0 ^ k := by
    intro k m
    rw [inv_pow, inv_inv]
    exact pow_le_pow_left₀ (ha m).le (ha0 m) k
  refine ⟨fun w ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨C, q, hC, h⟩ := polyBound_add ha ha0 (hsub_poly w)
      (entryCoefficient_poly L₂ ℓ_conf M hℓ (Z := wordMultiplier ℓ_conf M w)
        (fun m ↦ pow_pos (inv_pos.2 (ha m)) _)
        ⟨twoLoopSpacing ℓ_conf M 0 ^ canonicalReflWiredPUV (embedPoly4D w), 0,
          pow_nonneg (ha 0).le _, fun m ↦ by
            rw [pow_zero, mul_one]
            exact hpow _ m⟩ (hcw w))
    refine ⟨C, q, hC, fun m ↦ le_trans (le_of_eq ?_) (h m)⟩
    exact sum_abs_append_single _ _ _
  · obtain ⟨C₁, q₁, hC₁, h₁⟩ := hζL_low p
    obtain ⟨C, q, hC, h⟩ := polyBound_add ha ha0 (hloopsub_poly p)
      (entryCoefficient_poly L₂ ℓ_conf M hℓ (Z := loopMultiplier ℓ_conf M ζL p)
        (fun m ↦ mul_pos (hζL p m) (pow_pos (inv_pos.2 (ha m)) _))
        ⟨C₁ * twoLoopSpacing ℓ_conf M 0 ^ canonicalReflWiredPUV (embedLoopPoly4D p), q₁,
          mul_nonneg hC₁ (pow_nonneg (ha 0).le _), fun m ↦ by
            rw [mul_inv]
            refine (mul_le_mul (h₁ m) (hpow _ m)
              (inv_nonneg.2 (pow_nonneg (inv_nonneg.2 (ha m).le) _))
              (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.2 (ha m).le) _))).trans (le_of_eq ?_)
            ring⟩ (hcl p))
    refine ⟨C, q, hC, fun m ↦ le_trans (le_of_eq ?_) (h m)⟩
    exact sum_abs_append_single _ _ _

section Floors

variable {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
  (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (z_diag z_tr : ℕ → ℝ)
  (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
  (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
  (ζL ζA : ClosedLoopPoly4D → ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
  (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
  (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m)
  (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m) (p_uv : FullChannelIdx4D → ℕ)

/-- **THE FLOOR OF THE CHANNEL OF A WORD.** On the tower of root 2650 with one plaquette entry more
in the subtraction list of every word, at the coefficients `wordEntry cw`: at a time-positive test
function at which the scalar field has a floor `v₀ > 0`, when `cw w` is an aligned coefficient of
the row of the word `w`, the channel of `w` has a floor of its overlap with the scalar channel at
the lattice. -/
theorem su2_word_floor (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (κl : ClosedLoopPoly4D → ℕ → ℝ)
    {R t v₀ : ℝ} (hR : 0 < R) (ht : 0 < t) {f : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) (hv₀ : 0 < v₀)
    (hfl : ∀ᶠ m : ℕ in atTop, v₀ ≤ ‖rungPair L₂ ℓ_conf M b e K
      (scalarField L₂ ℓ_conf M b e K) (scalarField L₂ ℓ_conf M b e K)
      (reflPairOf hR ht hf hf).1 m‖)
    {w : DisplacedPlaqMonomial4D} (hw : w ≠ [])
    (hc : AlignedCoefficient L₂ ℓ_conf M b e K
      (wordRowField L₂ M b e K (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA
        hzd_pos hζL hζA) w) (reflPairOf hR ht hf hf).1 (cw w)) :
    ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn (su2LoopSubTower hℓ hcs z_diag z_tr
        (withPlaqEntry (wordEntry ℓ_conf M cw) polySub) (withLoopEntry κl loopSub) ζL ζA
        hzd_pos hζL hζA) hℓ M ζs ζp ζT ζW hW) p_uv (embedPoly4D w) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  refine channel_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv (embedPoly4D w) hR ht hf
    hv₀ hfl (continuous_wordRowField L₂ M b e K _ w) hc ?_
  filter_upwards [eventually_ge_atTop (idcSwitchLevel (freeBaseRenorm4D L₂ F₂ M b e K
    (fourKindRowsOn (su2LoopSubTower hℓ hcs z_diag z_tr
      (withPlaqEntry (wordEntry ℓ_conf M cw) polySub) (withLoopEntry κl loopSub) ζL ζA
      hzd_pos hζL hζA) hℓ M ζs ζp ζT ζW hW)) (embedPoly4D w))] with m hm
  rw [raw_word L₂ ℓ_conf M b e K F₂ hℓ _ p_uv w hm]
  refine wordRowField_add L₂ ℓ_conf M b e K (κ := wordEntry ℓ_conf M cw w m) rfl ?_
    (mul_entryCoefficient L₂ ℓ_conf M (pow_pos (inv_pos.2 (ha m)) _).ne' (cw w m) m)
  change (hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M) ha).polyMix w m ++
      expandSignedPermPlaqList (tunedPlaqSubValid w
        (polySub w m ++ [(wordEntry ℓ_conf M cw w m, plaqWord)])) =
    ((hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M) ha).polyMix w m ++
      expandSignedPermPlaqList (tunedPlaqSubValid w (polySub w m))) ++
      expandSignedPermPlaqList [(wordEntry ℓ_conf M cw w m, plaqWord)]
  rw [tunedPlaqSubValid_append hw, expandSignedPermPlaqList_append, List.append_assoc]

/-- **THE FLOOR OF THE CHANNEL OF A LOOP MONOMIAL THAT IS NO HEAD.** The same for the loop rows, at
the coefficients `loopEntry ζL cl`, for a loop monomial that is not constant and is no head. -/
theorem su2_loop_floor (κw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ)
    {R t v₀ : ℝ} (hR : 0 < R) (ht : 0 < t) {f : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) (hv₀ : 0 < v₀)
    (hfl : ∀ᶠ m : ℕ in atTop, v₀ ≤ ‖rungPair L₂ ℓ_conf M b e K
      (scalarField L₂ ℓ_conf M b e K) (scalarField L₂ ℓ_conf M b e K)
      (reflPairOf hR ht hf hf).1 m‖)
    {p : ClosedLoopPoly4D}
    (hp : IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p)
    (hhead : ¬ IsLoopHead p)
    (hc : AlignedCoefficient L₂ ℓ_conf M b e K
      (loopRowField L₂ M b e K (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA
        hzd_pos hζL hζA) p) (reflPairOf hR ht hf hf).1 (cl p)) :
    ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn (su2LoopSubTower hℓ hcs z_diag z_tr (withPlaqEntry κw polySub)
        (withLoopEntry (loopEntry ℓ_conf M ζL cl) loopSub) ζL ζA hzd_pos hζL hζA)
        hℓ M ζs ζp ζT ζW hW) p_uv (embedLoopPoly4D p) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  refine channel_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv (embedLoopPoly4D p) hR ht
    hf hv₀ hfl (continuous_loopRowField L₂ M b e K _ p) hc ?_
  filter_upwards [eventually_ge_atTop (idcSwitchLevel (freeBaseRenorm4D L₂ F₂ M b e K
    (fourKindRowsOn (su2LoopSubTower hℓ hcs z_diag z_tr (withPlaqEntry κw polySub)
      (withLoopEntry (loopEntry ℓ_conf M ζL cl) loopSub) ζL ζA hzd_pos hζL hζA)
      hℓ M ζs ζp ζT ζW hW)) (embedLoopPoly4D p))] with m hm
  rw [raw_loop L₂ ℓ_conf M b e K F₂ hℓ _ p_uv p hm]
  refine loopRowField_add L₂ ℓ_conf M b e K (κ := loopEntry ℓ_conf M ζL cl p m) rfl ?_
    (mul_entryCoefficient L₂ ℓ_conf M
      (mul_pos (hζL p m) (pow_pos (inv_pos.2 (ha m)) _)).ne' (cl p m) m)
  have hgen := loopPolyMix_eq_generic ha hhead 0
  have hrow : ∀ (pS : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
      (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)),
      (su2LoopSubTower hℓ hcs z_diag z_tr pS S ζL ζA hzd_pos hζL hζA).loopPolyMix p m =
        (hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M) ha).loopPolyMix p m ++
          expandSignedPermLoopList (tunedLoopSubValid p (S p m)) := by
    intro pS S
    exact congrArg (fun l : List (ℝ × ClosedLoopPoly4D) ↦
      (hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M) ha).loopPolyMix p m ++ l)
      (ite_eq_left hgen)
  change (su2LoopSubTower hℓ hcs z_diag z_tr (withPlaqEntry κw polySub)
      (withLoopEntry (loopEntry ℓ_conf M ζL cl) loopSub) ζL ζA hzd_pos hζL hζA).loopPolyMix p m =
    (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA).loopPolyMix p m ++
      expandSignedPermLoopList [(loopEntry ℓ_conf M ζL cl p m, plaqLoop)]
  rw [hrow, hrow]
  unfold withLoopEntry
  rw [tunedLoopSubValid_append hp.1.1
      (five_le_loopPolyRadius su2IsCompactConnectedSimpleLieGroup.carrier.rep hp),
    expandSignedPermLoopList_append, List.append_assoc]

end Floors

/-- **THE END THEOREM OF SU(2) WITH THE STATES OF THE WORDS AND OF THE LOOPS PROVED.** On the data
of root 2650 along a cold schedule of the defining carrier of SU(2), with the second premise with
the midpoint clause, the steps of the two-point function and the steps of the smeared numbers of the
four-point member, and with factors of the loop multipliers whose inverses have polynomial
bounds: THERE ARE COEFFICIENTS `cw`, `cl`, EACH ZERO OR ONE AT EVERY RUNG, such that on the tower
with one plaquette entry more in the subtraction list of every word and of every loop monomial, at
the coefficients `wordEntry cw` and `loopEntry cl`, the end theorem needs no hypothesis on the
state of the channel of a word, and none on the state of the channel of a loop monomial that is no
head. The remaining hypotheses are asked of this tower: the joint excess variance of its raw
fields, its rotation conjunct, its Ward conjunct, a family with a floor of its overlaps for every
non-trivial head, the independent families, the charge relation and the conjuncts of the
expansion. -/
theorem su2_complete_of_cold_schedule_frequent_steps_on_aligned_rows
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ζL ζA : ClosedLoopPoly4D → ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    {ζ_lo : ℝ} (hlo : 0 < ζ_lo)
    (hfig8 : ∀ (a b c d' : Fin 4) (m : ℕ), ζ_lo ≤ ζL (figEightHead a b c d') m)
    (hem : ∀ (j k l : Fin 4) (m : ℕ), ζ_lo ≤ ζL (emCovDerivHead j k l) m)
    (hζL_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζL p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hζL_low : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (ζL p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hζA_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζA p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T : CurvatureRenormTower4D,
        T = su2LoopSubTower hℓ hcs z_diag z_tr (withPlaqEntry (wordEntry ℓ_conf M cw) polySub)
          (withLoopEntry (loopEntry ℓ_conf M ζL cl) loopSub) ζL ζA hzd_pos hζL hζA →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent canonicalReflWiredPUV q) c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K
            (freeBaseRenorm4D L₂ F₂ M b e K (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
            (withCurvExponent canonicalReflWiredPUV q)) r_UV γ_lf C_v D →
        RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
          (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q) →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
          (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) →
        (∀ p : ClosedLoopPoly4D, IsLoopHead p →
          IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
          ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
            (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
            (embedLoopPoly4D p)) →
        ChannelFamiliesOfTheTowerAtTheLatticeHyp L₂ F₂ F₂ ℓ_conf M b e K
          (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q) →
        ChargeRelationOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
          (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
          (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q) →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp
      (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
        L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
        (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
        (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
          (faithfulTwoLoopBetaSchedule F₂ b e) h2A))
  obtain ⟨R, t, v₀, hR, ht, f, hf, hv₀, hfl⟩ :=
    exists_scalar_floor L₂ ℓ_conf M b e K F₂ rfl rfl hℓ h2A'
  choose cw hcw using fun w : DisplacedPlaqMonomial4D ↦
    exists_alignedCoefficient L₂ ℓ_conf M b e K (wordRowField L₂ M b e K
      (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA) w)
      (reflPairOf hR ht hf hf).1
  choose cl hcl using fun p : ClosedLoopPoly4D ↦
    exists_alignedCoefficient L₂ ℓ_conf M b e K (loopRowField L₂ M b e K
      (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA) p)
      (reflPairOf hR ht hf hf).1
  refine ⟨cw, cl, fun w m ↦ (hcw w m).1, fun p m ↦ (hcl p m).1, ?_⟩
  intro T hT c_weib hcweib r_UV γ_lf C_v D hr hγ hCv hD hjoint hrot hward hhead hfam hcharge hexp
  obtain ⟨hsub', hloopsub'⟩ := polyBounds_withEntries hℓ M hζL hsub_poly hloopsub_poly hζL_low
    (fun w m ↦ (hcw w m).1) (fun p m ↦ (hcl p m).1)
  refine su2_complete_of_cold_schedule_frequent_steps_and_lattice_overlaps_on_loop_subtracted_tower
    hℓ hz_ne hcs K hK h2A z_diag z_tr _ _ ζL ζA hzd_pos hζL hζA hZ_tr hzd_poly hsub' hloopsub'
    hlo hfig8 hem hζL_poly hζA_poly T hT ζs ζp ζT ζW hW hrate q h0 h1 h2 hcweib hr hγ hCv hD
    hjoint hrot hward (fun w hw ↦ ?_) (fun p hp ↦ ?_) hfam hcharge hexp
  · rw [hT]
    exact su2_word_floor hℓ hcs K z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA ζs ζp ζT ζW hW
      _ cw _ hR ht hf hv₀ hfl hw.1 (hcw w)
  · by_cases hh : IsLoopHead p
    · exact hhead p hh hp
    · rw [hT]
      exact su2_loop_floor hℓ hcs K z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA ζs ζp ζT ζW
        hW _ _ cl hR ht hf hv₀ hfl hp hh (hcl p)

end EndTheorem

end

end Aperanton.AlignedRows4D
