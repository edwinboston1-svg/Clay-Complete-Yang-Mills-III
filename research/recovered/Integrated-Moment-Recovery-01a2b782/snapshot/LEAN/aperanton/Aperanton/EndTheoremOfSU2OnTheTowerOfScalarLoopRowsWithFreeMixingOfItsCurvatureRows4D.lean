/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D

/-!
# The end theorem of SU(2) on one tower, the reflection asked at its curvature channels alone

Namespace `Aperanton.CurvatureRowsWithFurtherMixing4D`.

From a cold schedule, the second premise in its form by steps, and statements on ONE tower of
lattice operators all of whose exponents may be `4`, the three forms of the complete theory of
SU(2). No row of another dimension stands in the tower, and no second tower is used.

## What it binds

`withFurtherMixing T X`: the tower `T` with the entries `X` added to the mixing of its curvature
rows; `scalarEntries κ`: entries with one number for every row with a repeated index, on the
products of a component of the curvature with itself; `IsCurvatureChannel`, `FourDifferent`: the
channels of the curvature tag, and four indices of which no two are equal; `RowsReflectionLaw`: the
law of the rows of the words, loop monomials and auxiliary loops under the reflection of a cell, up
to a sign and a fixed number of steps; `ReflectionAtCurvatureChannelsHyp`: the reflection
asymptotics at the tuples of channels with at least one channel of the curvature tag. The tower of
scalar loop rows, its channels `scaledChannel` and the statements on a tower are those of roots
2768 and 2769.

## What it proves

1. THE ROWS. Away from the curvature channels the raw fields do not read `X`
   (`idcRawField_off_curvature`); at four different indices the raw field is unchanged when `X`
   vanishes there (`idcRawField_fourDifferent`); polynomial bounds pass to the tower with `X`
   (`polyBounded_withFurtherMixing`).
2. THE REFLECTION ASYMPTOTICS AT EVERY TUPLE WITHOUT A CURVATURE CHANNEL
   (`reflectionAsymptotics_off_curvature`): for every simply connected compact simple group and
   every tower with polynomially bounded multipliers, at any exponents, from the bound of the
   annulus conditionals of the tower and the reflection law of its rows above the tags.
3. THE BOUNDS ALONG THE SCHEDULE (`reducedTowerBounds_of_furtherMixing`): the hypothesis
   `ReducedTowerBoundsAtSchedule` of the end theorems, on the tower of scalar loop rows with four
   kinds of curvature rows and the entries `X`; of the factors of the four kinds a polynomial bound
   is asked, no rate.
4. THE STATES (`su2_states_of_furtherMixing`): the states of all proper words and of all loop
   monomials that are not constant and the independent families in every number, with coefficients
   that serve all curvature rows at once.
5. THE END THEOREM (`su2_complete_of_cold_schedule_with_furtherMixing`), and the same with
   components of tensors of every rank on the auxiliary loops
   (`su2_complete_of_cold_schedule_with_furtherMixing_and_tensor_rows`).

## From which hypotheses

A cold schedule of the defining carrier; the second premise
(`CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp`) along it; the steps of the
pseudoscalar pair, of the stress pair and of the pair of the difference field
(`PairRungStepsFrequently`); and on the tower `T`: the joint excess variance of its raw fields at
the exponents `p_uv`, the reflection asymptotics at its tuples with a curvature channel, the
rotation conjunct, the Ward conjunct, the charge relation and the conjuncts of the expansion. The
rows with their lists and factors, the four kinds, `X`, the exponents and the division into tensors
are data of one's choice.

## The row

Root 2769 asks the joint excess variance of a second tower that holds, beside the channels of `T`,
the rows of two kinds of loop monomials: the product of two plaquettes, and a plaquette times the
time difference of another, the latter with the exponent one above that of the curvature rows. From
them the reflection asymptotics are proved there at every tuple. Here the tuples without a
curvature channel need none of these rows, and at the tuples with one the asymptotics are asked, a
statement of the kind of the rotation conjunct. The joint excess variance is then one of the
channels of `T` alone, the exponents of the curvature channels are free, and the rate `g ^ k a → 0`
of the multipliers is replaced by a polynomial bound.

## What the entries are for

Argued, at one loop, in `DOCS/THE_CENTRAL_FIELD_OF_THE_TWO_ELECTRIC_MAGNETIC_HEADS_2026-12-26.md`:
a row with one time index differs from its reflected partner by a plaquette times a time difference,
whose parts of the dimension four are the scalar, the stress and a part of the fourth kind; along
the schedule the last two fall against the row and the scalar part does not. One number for each
row with a repeated index, `scalarEntries κ`, takes the scalar part out; its size is the multiplier
of the row over the coupling, so the row keeps its own component. By the same count the scalar part
grows against the row like `β ^ (7 / 11)` along the schedule, so `κ` has to meet it to a relative
accuracy better than `β ^ (-7 / 11)`. The exchange of two axes leaves no
scalar part at four different indices, where the entries are zero and the row of the difference
field stays as it is.

## The proof

A raw field above the tags is, from its switch level on, a nonzero multiple of its row less a number
(`idcRawField_inr`), so continuity and the law of the shifts pass from the raw field to the row and
the reflection law of the row to the scaled channel (`scaledChannel_refl_inr`). The theorem on shift
differences (root 2544) is applied, with the growth one, to the family whose curvature channels are
replaced by zero: its bounds on shells hold there trivially, its defects are zero at the tags and
half a shift difference above them. The coefficients of the states are chosen from rows that no
curvature row enters.

## The constants at the values the hypotheses force

The exponent `4` at every channel meets all conditions on the exponents (`exponentFour_admitted`).

## The controls

With `X = 0` the tower is that of root 2769 (`withFurtherMixing_zero`). At a tuple with a curvature
channel the family of the proof has a factor zero, so 2 says nothing there: the forged claim offers
2 as a proof of the asymptotics at every tuple.

## The field it works towards

The third premise of the end theorems of SU(2), the hypotheses on the tower
(`ReducedTowerBoundsAtSchedule`).

## The names it supplies

`withFurtherMixing`; `withFurtherMixing_zero`; `IsCurvatureChannel`; `not_isCurvatureChannel_inr`;
`not_isCurvatureChannel_pseudoscalar`; `not_isCurvatureChannel_stress`; `FourDifferent`;
`FourDifferent.swap_left`; `FourDifferent.swap_right`; `FourDifferent.swap_pairs`;
`polyBounded_withFurtherMixing`; `scalarEntries`; `scalarEntries_of_fourDifferent`;
`abs_scalarEntries_le`; `scalarEntries_polyBounded`; `idcRawField_off_curvature`;
`idcRawField_curvatureChannel`; `idcRawField_fourDifferent`; `scaledChannel_off_curvature`;
`scaledChannel_fourDifferent`; `centredShiftScale_affine`; `RowsReflectionLaw`; `idcRawField_inr`;
`scaledChannel_refl_inr`; `reflectionAsymptotics_off_curvature`;
`ReflectionAtCurvatureChannelsHyp`; `reflectionAsymptotics_of_curvature_channels`;
`exponentFour_admitted`; `polyBounded_fourKindRowsOn`; `reducedTowerBounds_of_furtherMixing`;
`su2_states_of_furtherMixing`; `su2_complete_of_cold_schedule_with_furtherMixing`;
`su2_complete_of_cold_schedule_with_furtherMixing_and_tensor_rows`.

## The domain of the statements

Sections 1 to 4: every compact simple group of the library, simply connected where the bound of the
annulus conditionals enters. Section 5: SU(2) with its defining carrier.
-/

set_option autoImplicit false

namespace Aperanton.CurvatureRowsWithFurtherMixing4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (riemSymCurvZ riemSymCurvMix)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.MultiChannelLatticeUVAndCover4D (cellRefl0SymPartner)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.SubExpMGFFourLayerMasterWeld4D (mcJointWeibull_shell_and_e0prime_of_annulus_mgf)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D
  (hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth)

/-! ## Section 1. A tower with further entries in its curvature rows -/

section Rows

/-- **THE TOWER `T` WITH THE FURTHER MIXING ENTRIES `X` IN ITS CURVATURE ROWS.** The multipliers of
these rows and every other field of the tower are kept. -/
def withFurtherMixing (T : CurvatureRenormTower4D)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    CurvatureRenormTower4D :=
  { T with
    curvQuadMix := fun i j k l m a b c d' ↦
      T.curvQuadMix i j k l m a b c d' + X i j k l m a b c d' }

/-- Without further entries the tower is unchanged. -/
theorem withFurtherMixing_zero (T : CurvatureRenormTower4D) :
    withFurtherMixing T (fun _ _ _ _ _ _ _ _ _ ↦ 0) = T := by
  cases T
  simp only [withFurtherMixing, add_zero]

/-- The channels of the curvature tag. -/
def IsCurvatureChannel (α : FullChannelIdx4D) : Prop :=
  ∃ a b c d' : Fin 4, α = embedTag4D (.curvQuad a b c d')

/-- A channel above the tags is no channel of the curvature tag. -/
theorem not_isCurvatureChannel_inr (s : NonTagSummand4D) : ¬ IsCurvatureChannel (Sum.inr s) :=
  fun ⟨_, _, _, _, h⟩ ↦ Sum.inr_ne_inl h

theorem not_isCurvatureChannel_pseudoscalar :
    ¬ IsCurvatureChannel (embedTag4D .pseudoscalar0mp) := fun ⟨_, _, _, _, h⟩ ↦ by
  have h1 := embedTag4D.injective h
  cases h1

theorem not_isCurvatureChannel_stress (μ ν : Fin 4) :
    ¬ IsCurvatureChannel (embedTag4D (.stress2pp μ ν)) := fun ⟨_, _, _, _, h⟩ ↦ by
  have h1 := embedTag4D.injective h
  cases h1

/-- Four indices of which no two are equal. -/
def FourDifferent (i j k l : Fin 4) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

theorem FourDifferent.swap_left {i j k l : Fin 4} (h : FourDifferent i j k l) :
    FourDifferent j i k l :=
  ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

theorem FourDifferent.swap_right {i j k l : Fin 4} (h : FourDifferent i j k l) :
    FourDifferent i j l k :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩

theorem FourDifferent.swap_pairs {i j k l : Fin 4} (h : FourDifferent i j k l) :
    FourDifferent k l i j :=
  ⟨h.2.2.2.2.2, h.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.1.symm, h.1⟩

/-- **THE POLYNOMIAL BOUNDS PASS TO THE TOWER WITH FURTHER ENTRIES**, for entries with a polynomial
bound of their own. -/
theorem polyBounded_withFurtherMixing {s1 : ℝ} {d_rep d_aux : ℕ} {a_lat : ℕ → ℝ}
    (ha : ∀ m : ℕ, 0 < a_lat m) (ha0 : ∀ m : ℕ, a_lat m ≤ a_lat 0) {T : CurvatureRenormTower4D}
    (hp : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat T)
    {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (a_lat m)⁻¹ ^ q) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat (withFurtherMixing T X) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun i j k l ↦ ?_, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2⟩
  obtain ⟨C, q, hC, h⟩ := polyBound_add ha ha0 (hp.2.2.2.1 i j k l) (hX i j k l)
  refine ⟨C, q, hC, fun m ↦ le_trans ?_ (h m)⟩
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun d' _ ↦ abs_add_le _ _

/-- **ONE NUMBER FOR EVERY ROW WITH A REPEATED INDEX**: the entries `κ` on the products of a
component of the curvature with itself, whose sum is the scalar of dimension four; nothing on the
rows with four different indices. -/
def scalarEntries (κ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  open scoped Classical in
  fun i j k l m a b c d' ↦
    if FourDifferent i j k l then 0 else if a = c ∧ b = d' then κ i j k l m else 0

theorem scalarEntries_of_fourDifferent (κ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (i j k l : Fin 4) (h : FourDifferent i j k l) (m : ℕ) (a b c d' : Fin 4) :
    scalarEntries κ i j k l m a b c d' = 0 :=
  ite_eq_left h

theorem abs_scalarEntries_le (κ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ) (i j k l : Fin 4) (m : ℕ)
    (a b c d' : Fin 4) : |scalarEntries κ i j k l m a b c d'| ≤ |κ i j k l m| := by
  unfold scalarEntries
  split_ifs
  · rw [abs_zero]
    exact abs_nonneg _
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

/-- The polynomial bound of these entries from the bound of the numbers. -/
theorem scalarEntries_polyBounded {a_lat : ℕ → ℝ} {κ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    (hκ : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |κ i j k l m| ≤ C * (a_lat m)⁻¹ ^ q) (i j k l : Fin 4) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        |scalarEntries κ i j k l m a b c d'|) ≤ C * (a_lat m)⁻¹ ^ q := by
  obtain ⟨C, q, hC, h⟩ := hκ i j k l
  refine ⟨256 * C, q, by positivity, fun m ↦ ?_⟩
  have h1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
      |scalarEntries κ i j k l m a b c d'|) ≤
      ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _c : Fin 4, ∑ _d' : Fin 4, |κ i j k l m| :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
      Finset.sum_le_sum fun d' _ ↦ abs_scalarEntries_le κ i j k l m a b c d'
  have h2 : (∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _c : Fin 4, ∑ _d' : Fin 4, |κ i j k l m|) =
      256 * |κ i j k l m| := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  rw [h2] at h1
  linarith [h m]

end Rows

/-! ## Section 2. The raw fields of the tower with further entries -/

section Raw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
  (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- **AWAY FROM THE CURVATURE CHANNELS THE RAW FIELDS DO NOT READ THE FURTHER ENTRIES.** -/
theorem idcRawField_off_curvature (T : CurvatureRenormTower4D)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (p_uv : FullChannelIdx4D → ℕ) {α : FullChannelIdx4D} (hα : ¬ IsCurvatureChannel α) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withFurtherMixing T X)) p_uv α =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p_uv α := by
  rcases α with t | w | p | p
  · cases t with
    | curvQuad a b c d' => exact absurd ⟨a, b, c, d', rfl⟩ hα
    | scalar0pp => rfl
    | pseudoscalar0mp => rfl
    | stress2pp μ ν => rfl
  · rfl
  · rfl
  · rfl

/-- **THE RAW FIELD OF A CURVATURE CHANNEL** in the letters of its row: beyond the switch level the
power of the spacing times the row less its mean, the multipliers and the entries symmetrised over
the eight images of the four indices. -/
theorem idcRawField_curvatureChannel (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (i j k l : Fin 4) (m : ℕ) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
        p_uv (embedTag4D (.curvQuad i j k l)) m =
      fun x U ↦
        if idcSwitchLevel b (embedTag4D (.curvQuad i j k l)) ≤ m then
          twoLoopSpacing ℓ_conf M₁ m ^ p_uv (embedTag4D (.curvQuad i j k l)) *
            (riemSymCurvZ b.Z_curvQuad i j k l m * latticeCurvQuadRaw L.carrier.rep i j k l x U +
              (∑ a : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
                riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
                  latticeCurvQuadRaw L.carrier.rep a b' c d' x U) +
              0 * rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m)) x U -
              (riemSymCurvZ b.Z_curvQuad i j k l m *
                  fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (latticeCurvQuadRaw L.carrier.rep i j k l) +
                ∑ a : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
                  riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
                    fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (latticeCurvQuadRaw L.carrier.rep a b' c d')))
        else 0 := rfl

/-- **AT FOUR DIFFERENT INDICES THE RAW FIELD IS UNCHANGED** when the further entries vanish on the
rows with four different indices. -/
theorem idcRawField_fourDifferent (T : CurvatureRenormTower4D)
    {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (p_uv : FullChannelIdx4D → ℕ) {i j k l : Fin 4} (h : FourDifferent i j k l) (m : ℕ) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withFurtherMixing T X)) p_uv
        (embedTag4D (.curvQuad i j k l)) m =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p_uv
        (embedTag4D (.curvQuad i j k l)) m := by
  have e : ∀ {i' j' k' l' : Fin 4}, FourDifferent i' j' k' l' → ∀ a b c d' : Fin 4,
      (withFurtherMixing T X).curvQuadMix i' j' k' l' m a b c d' =
        T.curvQuadMix i' j' k' l' m a b c d' := by
    intro i' j' k' l' h' a b c d'
    change T.curvQuadMix i' j' k' l' m a b c d' + X i' j' k' l' m a b c d' = _
    rw [hX0 _ _ _ _ h', add_zero]
  have hM : ∀ a b c d' : Fin 4,
      riemSymCurvMix (withFurtherMixing T X).curvQuadMix i j k l m a b c d' =
        riemSymCurvMix T.curvQuadMix i j k l m a b c d' := by
    intro a b c d'
    unfold riemSymCurvMix
    rw [e h, e h.swap_left, e h.swap_right, e h.swap_left.swap_right, e h.swap_pairs,
      e h.swap_pairs.swap_left, e h.swap_pairs.swap_right, e h.swap_pairs.swap_left.swap_right]
  rw [idcRawField_curvatureChannel, idcRawField_curvatureChannel]
  simp only [hM]
  rfl

/-- The scaled channels away from the curvature channels. -/
theorem scaledChannel_off_curvature {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (T : CurvatureRenormTower4D)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (p_uv : FullChannelIdx4D → ℕ) {α : FullChannelIdx4D} (hα : ¬ IsCurvatureChannel α) (m : ℕ) :
    scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K (withFurtherMixing T X) p_uv α m =
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv α m := by
  unfold scaledChannel
  rw [idcRawField_off_curvature L F_faith ℓ_conf M₁ β_cross δβ K T X p_uv hα]

/-- The scaled channels at four different indices. -/
theorem scaledChannel_fourDifferent {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (T : CurvatureRenormTower4D)
    {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (p_uv : FullChannelIdx4D → ℕ) {i j k l : Fin 4} (h : FourDifferent i j k l) (m : ℕ) :
    scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K (withFurtherMixing T X) p_uv
        (embedTag4D (.curvQuad i j k l)) m =
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D (.curvQuad i j k l)) m := by
  unfold scaledChannel
  rw [idcRawField_fourDifferent L F_faith ℓ_conf M₁ β_cross δβ K T hX0 p_uv h m]

end Raw

/-! ## Section 3. The reflection asymptotics away from the curvature channels -/

section Reflection

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Centring takes out a factor and an additive number. -/
theorem centredShiftScale_affine {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (A β c d₀ : ℝ) (f : Site4D N → (Link4D N → G) → ℝ)
    (hf0 : Continuous (f 0)) (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ c * (f y W - d₀)) x U =
      (A * c) * centredShiftScale s 1 β N f x U := by
  unfold centredShiftScale aff fieldMean
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hf0 continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N]
  ring

/-- **THE REFLECTION LAW OF THE ROWS ABOVE THE TAGS** of a tower, at the signs `θ`: the combination
of the row of every word, of every loop monomial and of every auxiliary loop, at the reflected cell
and the reflected links, is up to the sign of its channel the combination at a cell moved by a fixed
number of steps. No row of another dimension enters. -/
def RowsReflectionLaw {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Rep : ContUnitaryRep G d_F) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (b : CurvatureRenormTower4D)
    (θ : FullChannelIdx4D → ℝ) : Prop :=
  ∀ s : NonTagSummand4D, ∃ v : Fin 4 → ℤ, ∀ᶠ m : ℕ in atTop,
    ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      θ (Sum.inr s) * icnrInrCombo C Rep b s m (cellRefl0 x) (reflLinkConfig0 U) =
        icnrInrCombo C Rep b s m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) v) U

variable (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
  {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

include hℓ in
/-- **THE RAW FIELD OF A CHANNEL ABOVE THE TAGS** is, from its switch level on, a nonzero multiple
of the combination of its row less a number. -/
theorem idcRawField_inr (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (s : NonTagSummand4D) {m : ℕ} (hm : idcSwitchLevel b (Sum.inr s) ≤ m) :
    ∃ A : ℝ, A ≠ 0 ∧ ∃ c : ℝ,
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (Sum.inr s) m =
        fun x U ↦ A * (icnrInrCombo L.carrier F_faith.rep b s m x U - c) := by
  have ha : twoLoopSpacing ℓ_conf M₁ m ≠ 0 :=
    ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).ne'
  rcases s with w | p | p
  · refine ⟨twoLoopSpacing ℓ_conf M₁ m ^ p_uv (embedPoly4D w) * b.Z_poly w m,
      mul_ne_zero (pow_ne_zero _ ha) (b.hZ_poly_pos w m).ne',
      fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (displacedPlaqCombo L.carrier.wilsonPlaq w (b.polyMix w m)), ?_⟩
    funext x U
    change (if idcSwitchLevel b (Sum.inr (Sum.inl w)) ≤ m then _ else _) = _
    rw [ite_eq_left hm]
    exact (mul_assoc _ _ _).symm
  · refine ⟨twoLoopSpacing ℓ_conf M₁ m ^ p_uv (embedLoopPoly4D p) * b.Z_loopPoly p m,
      mul_ne_zero (pow_ne_zero _ ha) (b.hZ_loopPoly_pos p m).ne',
      fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m)), ?_⟩
    funext x U
    change (if idcSwitchLevel b (Sum.inr (Sum.inr (Sum.inl p))) ≤ m then _ else _) = _
    rw [ite_eq_left hm]
    exact (mul_assoc _ _ _).symm
  · refine ⟨twoLoopSpacing ℓ_conf M₁ m ^ p_uv (embedAuxLoopPoly4D p) * b.Z_auxLoop p m,
      mul_ne_zero (pow_ne_zero _ ha) (b.hZ_auxLoop_pos p m).ne',
      fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (closedLoopPolyCombo F_faith.rep p (b.auxLoopMix p m)), ?_⟩
    funext x U
    change (if idcSwitchLevel b (Sum.inr (Sum.inr (Sum.inr p))) ≤ m then _ else _) = _
    rw [ite_eq_left hm]
    exact (mul_assoc _ _ _).symm

include hℓ in
/-- **THE EXACT REFLECTION LAW OF A CHANNEL ABOVE THE TAGS**: from the law of its row, the scaled
channel at the reflected cell and the reflected links is up to its sign the scaled channel at the
moved cell. -/
theorem scaledChannel_refl_inr {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) {θ : FullChannelIdx4D → ℝ}
    (hθ : ∀ α : FullChannelIdx4D, θ α = 1 ∨ θ α = -1) (s : NonTagSummand4D) {m : ℕ}
    (hm : idcSwitchLevel b (Sum.inr s) ≤ m) {v : Fin 4 → ℤ}
    (hlaw : ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      θ (Sum.inr s) *
          icnrInrCombo L.carrier F_faith.rep b s m (cellRefl0 x) (reflLinkConfig0 U) =
        icnrInrCombo L.carrier F_faith.rep b s m
          (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) v) U)
    (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    θ (Sum.inr s) * scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (Sum.inr s) m
        (cellRefl0 x) (reflLinkConfig0 U) =
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (Sum.inr s) m
        (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) v) U := by
  obtain ⟨A, hA, c, hψ⟩ := idcRawField_inr L F_faith hℓ M₁ β_cross δβ K b p_uv s hm
  obtain ⟨hcont, hshift, -⟩ := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (Sum.inr s) m
  rw [hψ] at hcont hshift
  have hc0 : Continuous (icnrInrCombo L.carrier F_faith.rep b s m
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
    have h1 : Continuous fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        A⁻¹ * (A * (icnrInrCombo L.carrier F_faith.rep b s m 0 W - c)) + c :=
      (continuous_const.mul (hcont 0)).add continuous_const
    refine h1.congr fun W ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul, sub_add_cancel]
  have hsh : ∀ (y w : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      icnrInrCombo L.carrier F_faith.rep b s m (y + w) (shiftConfig w W) =
        icnrInrCombo L.carrier F_faith.rep b s m y W := fun y w W ↦ by
    have h := mul_left_cancel₀ hA (hshift y w W)
    linarith
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have haff : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (Sum.inr s) m y W =
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (Sum.inr s)) * A) *
          centredShiftScale F_sc.wilsonPlaq 1 (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (icnrInrCombo L.carrier F_faith.rep b s m) y W := by
    intro y W
    unfold scaledChannel
    rw [hψ, centredShiftScale_affine hs_cont _ _ A c
      (icnrInrCombo L.carrier F_faith.rep b s m) hc0]
  have h1 := centredShiftScale_shift_cellRefl0 (charPlaq_conj G F_sc.rep)
    (charPlaq_inv G F_sc.rep) 1 (twoLoopBetaSchedule G L β_cross δβ m) (θ (Sum.inr s))
    (hθ (Sum.inr s)) (idxSite (cube4 (twoLoopTorusSide M₁ K m)) v)
    (icnrInrCombo L.carrier F_faith.rep b s m) hsh hlaw x U
  have h2 : θ (Sum.inr s) * centredShiftScale F_sc.wilsonPlaq 1
      (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (icnrInrCombo L.carrier F_faith.rep b s m) (cellRefl0 x) (reflLinkConfig0 U) =
      centredShiftScale F_sc.wilsonPlaq 1 (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (icnrInrCombo L.carrier F_faith.rep b s m)
          (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) v) U := h1
  rw [haff, haff, ← h2]
  ring

include hℓ in
/-- **THE REFLECTION ASYMPTOTICS AT EVERY TUPLE WITHOUT A CURVATURE CHANNEL.** For a tower with
polynomially bounded multipliers and a limit of its trace mixing, at any exponents, from the bound
of its annulus conditionals and the reflection law of its rows above the tags: at every tuple of
scalar, pseudoscalar, stress, word, loop and auxiliary channels the mixed Schwinger functions of the
reflected partners and those of the fields have the same limits. Nothing is asked of the curvature
rows, and no channel of another dimension is used. The abstract theorem of the shift differences is
applied to the family whose curvature channels are replaced by zero. -/
theorem reflectionAsymptotics_off_curvature [SimplyConnectedSpace G]
    (F_sc : FaithfulGaugeCarrier G L.repDim) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hK_top : Tendsto K atTop atTop) (b : CurvatureRenormTower4D) {z_tr₀ : ℝ}
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr₀))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ) {θ : FullChannelIdx4D → ℝ}
    (hθt : ∀ t : CurvatureChannelTag4D, θ (embedTag4D t) = tagThetaSign4D t)
    (hθ : ∀ α : FullChannelIdx4D, θ α = 1 ∨ θ α = -1)
    (hrows : RowsReflectionLaw L.carrier F_faith.rep M₁ K b θ)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (hαs : ∀ i : Fin n, ¬ IsCurvatureChannel (αs i))
    (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ cellRefl0SymPartner (θ (αs i))
            (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m)) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m) F_s.1)
      atTop (𝓝 0) := by
  classical
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  obtain ⟨γ, Mm, r, Lw, c, h6, h7, h8, h9, h13⟩ := hb
  have hraw := fun (α : FullChannelIdx4D) (m : ℕ) ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross
    δβ K (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m) ((hraw α m).1 0)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ h6 h7 h8 K hK_top
    (twoLoopBetaSchedule G L β_cross δβ) (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    Lw p_uv (fun _ ↦ 1) c
    (fun α m ↦ siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m)) h9 (fun α m ↦ (hsup α m).1)
    (fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ K b
      hZ_tr hpoly p_uv α hc)
    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv)
    (fun α m z ↦ (hraw α m).1 z) (fun α m x v U ↦ (hraw α m).2.1 x v U)
    (fun α m U ↦ (hsup α m).2.1 U) (fun α m z U₁ U₂ h ↦ (hraw α m).2.2 z U₁ U₂ h) h13
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ,
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |latticeMixedSiteCorr F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m) y| ≤
            M₀ n αs δ := ⟨_, huv.2.1⟩
  -- the family with its curvature channels replaced by zero
  let φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ := fun α m x U ↦
    if IsCurvatureChannel α then 0
    else scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv α m x U
  have hφ : ∀ (α : FullChannelIdx4D) (m : ℕ), ¬ IsCurvatureChannel α →
      φ α m = scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv α m :=
    fun α m h ↦ funext fun x ↦ funext fun U ↦ ite_eq_right h
  have hφ0 : ∀ (α : FullChannelIdx4D) (m : ℕ), IsCurvatureChannel α → φ α m = fun _ _ ↦ 0 :=
    fun α m h ↦ funext fun x ↦ funext fun U ↦ ite_eq_left h
  have hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (φ α m x) := by
    intro α m x
    by_cases h : IsCurvatureChannel α
    · rw [hφ0 α m h]
      exact continuous_const
    · rw [hφ α m h]
      exact continuous_const.mul (((hraw α m).1 x).sub continuous_const)
  have hshell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ φ (αs i) m) y| ≤ max 0 (M₀ n αs δ) := by
    intro n αs δ hδ
    by_cases h : ∃ i : Fin n, IsCurvatureChannel (αs i)
    · obtain ⟨i, hi⟩ := h
      refine Eventually.of_forall fun m y _ _ ↦ ?_
      have h0 : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦ ∏ j : Fin n,
          φ (αs j) m (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) U) = fun _ ↦ 0 :=
        funext fun U ↦ Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left hi)
      change |ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
          ∏ j : Fin n, φ (αs j) m (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) U)| ≤ _
      rw [h0, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont, abs_zero]
      exact le_max_left _ _
    · have h1 : ∀ m : ℕ, (fun i ↦ φ (αs i) m) = fun i ↦
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m :=
        fun m ↦ funext fun i ↦ hφ (αs i) m fun hi ↦ h ⟨i, hi⟩
      refine (hM₀ n αs hδ).mono fun m hm y hy1 hy2 ↦ ?_
      rw [h1]
      exact (hm y hy1 hy2).trans (le_max_right _ _)
  have hprim := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith hplaq ℓ_conf M₁
    β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv θ hθt).2.1
  -- the tags have no defect
  have htag : ∀ (t : CurvatureChannelTag4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      cellRefl0SymPartner (θ (embedTag4D t)) (φ (embedTag4D t) m) x U -
        φ (embedTag4D t) m x U = 0 := by
    intro t m x U
    by_cases ht : IsCurvatureChannel (embedTag4D t)
    · rw [hφ0 _ m ht]
      change (1 / 2 : ℝ) * (0 + θ (embedTag4D t) * 0) - 0 = 0
      ring
    · have h18 : IsPrimary18Tag4D t := by
        cases t with
        | curvQuad i j k l => exact absurd ⟨i, j, k, l, rfl⟩ ht
        | scalar0pp => exact trivial
        | pseudoscalar0mp => exact trivial
        | stress2pp μ ν => exact trivial
      rw [hφ _ m ht]
      exact sub_eq_zero.mpr (congrFun (congrFun (hprim t h18 m) x) U)
  have hdec : ∀ α : FullChannelIdx4D,
      ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
        (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
        (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (B_dm : Fin k_dm → ℝ)
        (γ_dm : Fin k_dm → FullChannelIdx4D),
        (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r * (1 : ℝ)) ∧
        (∀ r : Fin k_dm, ∀ᶠ m : ℕ in atTop,
          |c_dm r m| ≤ B_dm r * (1 * twoLoopSpacing ℓ_conf M₁ m)) ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
            (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            cellRefl0SymPartner (θ α) (φ α m) x U - φ α m x U =
              (∑ r : Fin k_sh, c_sh r m *
                (φ (γ_sh r) m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_sh r)) U -
                  φ (γ_sh r) m x U)) +
              (∑ r : Fin k_dm, c_dm r m * φ (γ_dm r) m x U) := by
    intro α
    rcases α with t | s
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
        Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact htag t m x U
    · obtain ⟨v, hv⟩ := hrows s
      refine ⟨1, fun _ _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ Sum.inr s, fun _ ↦ v, 0, Fin.elim0,
        Fin.elim0, Fin.elim0, fun _ ↦ Eventually.of_forall fun m ↦ ?_, fun r ↦ r.elim0, ?_⟩
      · change |(1 / 2 : ℝ)| ≤ 1 / 2 * 1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · filter_upwards [eventually_ge_atTop (idcSwitchLevel b (Sum.inr s)), hv] with m hm hlaw x U
        have h1 := scaledChannel_refl_inr L F_faith hℓ M₁ β_cross δβ K F_sc b p_uv hθ s hm hlaw x U
        simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
        unfold cellRefl0SymPartner
        rw [hφ _ m (not_isCurvatureChannel_inr s)]
        linear_combination (1 / 2 : ℝ) * h1
  have hrate : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ (1 : ℝ) ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop
      (𝓝 0) := fun k ↦ by
    simpa only [one_pow, one_mul] using hsp.2.2.2
  have h := hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth (twoLoopTorusSide M₁ K)
    (twoLoopSpacing ℓ_conf M₁) (twoLoopBetaSchedule G L β_cross δβ) hsp.1 hsp.2.2.2
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2 hs_cont φ hφ_cont θ
    (fun n αs δ ↦ max 0 (M₀ n αs δ)) hshell (fun _ ↦ 1) (fun _ ↦ le_rfl) hrate hdec n αs F_s
  have e : ∀ (m : ℕ) (i : Fin n), φ (αs i) m =
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m :=
    fun m i ↦ hφ (αs i) m (hαs i)
  simp only [e] at h
  exact h

end Reflection

/-! ## Section 4. The bounds along the schedule on the tower with further entries -/

section Reduction

open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ShortDistanceVarianceFloor4D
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
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE REFLECTION ASYMPTOTICS AT THE TUPLES WITH A CURVATURE CHANNEL**, for the signs `θ`: at
every tuple of channels of which at least one is a channel of the curvature tag, the mixed Schwinger
functions of the scaled raw fields and of their partners under the reflection of a cell have the
same limits. -/
def ReflectionAtCurvatureChannelsHyp (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ : FullChannelIdx4D → ℝ) : Prop :=
  ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), (∃ i : Fin n, IsCurvatureChannel (αs i)) →
    ∀ F_s : OffDiagSchwartzSubmodule n,
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ (αs i))
              (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m) F_s.1)
        atTop (𝓝 0)

variable (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
  {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

include hℓ in
/-- **THE REFLECTION ASYMPTOTICS OF A TOWER FROM ITS TUPLES WITH A CURVATURE CHANNEL**; at all other
tuples they are proved. -/
theorem reflectionAsymptotics_of_curvature_channels [SimplyConnectedSpace G]
    (F_sc : FaithfulGaugeCarrier G L.repDim) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hK_top : Tendsto K atTop atTop) (b : CurvatureRenormTower4D) {z_tr₀ : ℝ}
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr₀))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ) {θ : FullChannelIdx4D → ℝ}
    (hθt : ∀ t : CurvatureChannelTag4D, θ (embedTag4D t) = tagThetaSign4D t)
    (hθ : ∀ α : FullChannelIdx4D, θ α = 1 ∨ θ α = -1)
    (hrows : RowsReflectionLaw L.carrier F_faith.rep M₁ K b θ)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (hcurv : ReflectionAtCurvatureChannelsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv θ) :
    ReflectionAsymptoticsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv θ := by
  intro n αs F_s
  by_cases h : ∃ i : Fin n, IsCurvatureChannel (αs i)
  · exact hcurv n αs h F_s
  · exact reflectionAsymptotics_off_curvature L F_faith hℓ M₁ β_cross δβ K F_sc hplaq hK_top b
      hZ_tr hpoly p_uv hθt hθ hrows hb n αs (not_exists.mp h) F_s

/-- The exponent `4` at every channel is at most linear in the dimension on the loop channels. -/
theorem exponentFour_admitted (p : ClosedLoopPoly4D) :
    (fun _ : FullChannelIdx4D ↦ 4) (embedLoopPoly4D p) ≤
      4 * (fullChanDim4D (embedLoopPoly4D p) + 1) :=
  Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)

/-- **THE POLYNOMIAL BOUNDS WITH THE FOUR KINDS OF CURVATURE ROWS** ask of the four factors a
polynomial bound only, no rate. -/
theorem polyBounded_fourKindRowsOn {s1 : ℝ} {d_rep d_aux : ℕ} {T : CurvatureRenormTower4D}
    (hp : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux (twoLoopSpacing ℓ_conf M₁) T)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux (twoLoopSpacing ℓ_conf M₁)
      (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW) := by
  obtain ⟨C, q, hC, h⟩ := hgrow
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  unfold fourKindRowsOn withFourKindRows
  refine polyBounded_withCurvatureRows hp _ _ _ fun i j k l ↦
    ⟨1025 * C, 4 + q, by positivity, fun m ↦ ?_⟩
  have h4 : 0 < (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (ha m)) 4
  refine (fourKindRows_le (ζs := ζs) (ζp := ζp) (ζT := ζT) ha hW i j k l m).trans ?_
  calc (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 * (1025 * fourKindGrowth ζs ζp ζT ζW m)
      ≤ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 *
        (1025 * (C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h m) (by norm_num)) h4.le
    _ = 1025 * C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (4 + q) := by
        rw [pow_add]
        ring

/-- **THE BOUNDS ALONG THE SCHEDULE ON ONE TOWER, WITH NO ROW OF ANOTHER DIMENSION.** For a simply
connected compact simple group and a carrier with its plaquette function and its Killing ratio,
along a two-loop schedule on tori with `K → ∞`: take data `R` of rows with polynomial bounds, four
kinds of curvature rows with polynomially bounded factors, further entries `X` of the curvature
rows with a polynomial bound, a division of the channels above the tags into components of tensors
in which every word and every loop monomial has the sign `1` and the auxiliary rows have the
reflection law, and ANY exponents that are at most linear in the dimension on the loop channels.
For the tower `T` of scalar loop rows with these curvature rows, the bound of its annulus
conditionals, the reflection asymptotics at its tuples with a curvature channel, the rotation
conjunct at these tensors, the Ward conjunct, the floors of three reflected pairs, the conjuncts of
every limit and the conjuncts of the expansion give the hypothesis `ReducedTowerBoundsAtSchedule`
of the end theorem. At all other tuples the reflection asymptotics are proved, on the tower itself.
-/
theorem reducedTowerBounds_of_furtherMixing [SimplyConnectedSpace G]
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {z_tr₀ : ℝ} (hz_ne : z_tr₀ ≠ 0) (β_sc : ℕ → ℝ) (hK_top : Tendsto K atTop atTop)
    (β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |β_G m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M₁) d_F)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw F_faith.rep (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (p_uv : FullChannelIdx4D → ℕ) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (T : CurvatureRenormTower4D)
    (hT : T = withFurtherMixing
      (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) X)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv)
    (hcurv : ReflectionAtCurvatureChannelsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hrot : RotationConjunctAtRanksHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      higherRank higherEquiv)
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K T)
    (hf0 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D .pseudoscalar0mp)))
    (hf1 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D (.stress2pp 0 1))))
    (hf2 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U))
    (hlim : EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K T
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K T p_uv) :
    ReducedTowerBoundsAtSchedule L F_sc ℓ_conf M₁ β_cross δβ β_sc K F_faith := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  have hA1 : ∀ m : ℕ, 1 ≤ twoLoopSpacing ℓ_conf M₁ 0 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ :=
    fun m ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (ha m), one_mul]
      exact twoLoopSpacing_le_first hℓ M₁ m
  obtain ⟨hp0, -, -, hword⟩ := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L
    F_faith hℓ M₁ K β_G z_diag z_off z_tr R.polySub hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly
    hzd_poly hzo_poly hR.polySub_le
  have hpT := polyBounded_scalarRows (β_G := β_G) (z_diag := z_diag) (z_off := z_off)
    (z_tr := z_tr) (ha_pos := ha) (hβ_pos := hβ_pos) (hzd_pos := hzd_pos) (hzo_pos := hzo_pos)
    hp0 hR (ha 0).le hA1
  have hZT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) := by
    rw [hT]
    exact hZ_tr
  have hP : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) T := by
    rw [hT]
    exact polyBounded_withFurtherMixing ha (twoLoopSpacing_le_first hℓ M₁)
      (polyBounded_fourKindRowsOn hℓ M₁ hpT ζs ζp ζT ζW hW hgrow) hX
  have hrows : RowsReflectionLaw L.carrier F_faith.rep M₁ K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    rw [hT]
    intro s
    rcases s with w | p | p
    · refine ⟨0, Eventually.of_forall fun m x U ↦ ?_⟩
      have h1 : kroneckerThetaSign higherEquiv.toEmbedding (Sum.inr (Sum.inl w)) = 1 := hsw w
      rw [h1, one_mul, idxSite_zero', add_zero]
      exact hword w m x U
    · refine ⟨0, Eventually.of_forall fun m x U ↦ ?_⟩
      have h1 : kroneckerThetaSign higherEquiv.toEmbedding (Sum.inr (Sum.inr (Sum.inl p))) = 1 :=
        hsl p
      rw [h1, one_mul, idxSite_zero', add_zero]
      exact closedLoopPolyCombo_scalar_cellRefl0 L.carrier.rep R.loopSub p m x U
    · obtain ⟨v, hv⟩ := haux p
      exact ⟨v, Eventually.of_forall fun m x U ↦ hv m _ x U⟩
  obtain ⟨hθt, hθ, -⟩ := kroneckerSectorPackage_laws higherRank higherEquiv.toEmbedding
  intro C₀ hC₀
  exact reducedTowerBounds_of_statements_at_ranks L F_sc hcR hℓ hz_ne M₁ β_cross δβ β_sc K
    F_faith T p_uv higherRank higherEquiv hZT hP hb
    (reflectionAsymptotics_of_curvature_channels L F_faith hℓ M₁ β_cross δβ K F_sc hplaq hK_top T
      hZT hP p_uv hθt hθ hrows hb hcurv)
    hrot hward hf0 hf1 hf2 hpl hlim hexp hC₀

end Reduction

/-! ## Section 5. The end theorem of SU(2) -/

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
open Aperanton.FamiliesOfRows4D
open Aperanton.QuotientCoverAndUVEquiv4D
  (continuous_displacedPlaqCombo continuous_closedLoopPolyCombo)
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)

/-- **THE STATES ON THE TOWER WITH FURTHER ENTRIES.** Along a cold schedule of the defining carrier
of SU(2), from the second premise with moment bounds: there are coefficients `cw`, `cl`, each zero
or one at every rung, such that for ALL four kinds of curvature rows, ALL further entries `X` of
these rows and all exponents, on the tower of scalar loop rows whose lists hold the steps of the
powers of the lattice Laplacian at these coefficients: the channel of every proper word and of
every loop monomial that is not constant has a floor of its overlaps at the lattice, and in every
dimension families of words and of loop monomials have a floor of the determinant of their
overlaps. The coefficients do not depend on the curvature rows. -/
theorem su2_states_of_furtherMixing {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ)
    (h2A : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ (T : CurvatureRenormTower4D) (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
        (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        ∀ p_uv : FullChannelIdx4D → ℕ,
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedPoly4D w)) ∧
        (∀ p : ClosedLoopPoly4D,
          IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
          ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedLoopPoly4D p)) ∧
        ChannelFamiliesOfTheTowerAtTheLatticeHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv := by
  obtain ⟨ρ, t, v₀, hρ, ht, f, hf, hv₀, hfl⟩ :=
    exists_scalar_floor L₂ ℓ_conf M b e K F₂ rfl rfl hℓ h2A
  choose Rf tf vf hRf htf ff hff gs hgs hvf hflf using fun D : ℕ ↦
    exists_independent_floor L₂ ℓ_conf M b e K F₂ rfl rfl hℓ h2A D
  choose cw₀ hcw₀ using fun w : DisplacedPlaqMonomial4D ↦
    exists_alignedCoefficient L₂ ℓ_conf M b e K (wordRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) w)
      (reflPairOf hρ ht hf hf).1
  choose cl₀ hcl₀ using fun p : ClosedLoopPoly4D ↦
    exists_alignedCoefficient L₂ ℓ_conf M b e K (loopRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) p)
      (reflPairOf hρ ht hf hf).1
  choose cwf hcwf using fun D : ℕ ↦ exists_alignedFamily L₂ ℓ_conf M b e K
    (fun i : Fin D ↦ wordRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) (famWord ⟨D, i⟩))
    (fun j ↦ (reflPairOf (hRf D) (htf D) (hff D) (hgs D j)).1)
  choose clf hclf using fun D : ℕ ↦ exists_alignedFamily L₂ ℓ_conf M b e K
    (fun i : Fin D ↦ loopRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) (famLoop ⟨D, i⟩))
    (fun j ↦ (reflPairOf (hRf D) (htf D) (hff D) (hgs D j)).1)
  obtain ⟨cw, hcw, hcw'⟩ : ∃ cw : DisplacedPlaqMonomial4D → ℕ → ℝ,
      (∀ (D : ℕ) (i : Fin D) (m : ℕ), cw (famWord ⟨D, i⟩) m = cwf D m i) ∧
      ∀ w, (¬ ∃ i, famWord i = w) → cw w = cw₀ w :=
    ⟨Function.extend famWord (fun i m ↦ cwf i.1 m i.2) cw₀, fun D i m ↦
      congrFun (famWord_injective.extend_apply (fun i m ↦ cwf i.1 m i.2) cw₀ ⟨D, i⟩) m,
      fun w h ↦ Function.extend_apply' _ _ _ h⟩
  obtain ⟨cl, hcl, hcl'⟩ : ∃ cl : ClosedLoopPoly4D → ℕ → ℝ,
      (∀ (D : ℕ) (i : Fin D) (m : ℕ), cl (famLoop ⟨D, i⟩) m = clf D m i) ∧
      ∀ p, (¬ ∃ i, famLoop i = p) → cl p = cl₀ p :=
    ⟨Function.extend famLoop (fun i m ↦ clf i.1 m i.2) cl₀, fun D i m ↦
      congrFun (famLoop_injective.extend_apply (fun i m ↦ clf i.1 m i.2) cl₀ ⟨D, i⟩) m,
      fun p h ↦ Function.extend_apply' _ _ _ h⟩
  refine ⟨cw, cl, fun w m ↦ ?_, fun p m ↦ ?_, ?_⟩
  · by_cases h : ∃ i, famWord i = w
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      rw [hcw]
      exact (hcwf D m).1 i
    · rw [hcw' w h]
      exact (hcw₀ w m).1
  · by_cases h : ∃ i, famLoop i = p
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      rw [hcl]
      exact (hclf D m).1 i
    · rw [hcl' p h]
      exact (hcl₀ p m).1
  intro T ζs ζp ζT ζW hW X hT p_uv
  subst hT
  have hfw : ∀ {w : DisplacedPlaqMonomial4D}, w ≠ [] → ∀ᶠ m : ℕ in atTop,
      centredShiftScale su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (p_uv (embedPoly4D w)))
        (twoLoopBetaSchedule SU2Group L₂ b e m) (cube4 (twoLoopTorusSide M K m))
        (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K
          (withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
            (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X)) p_uv
          (embedPoly4D w) m) =
      fun x U ↦ wordRowField L₂ M b e K (su2ScalarTower hℓ hcs z_diag z_off z_tr R
          hzd_pos hzo_pos) w m x U +
        cw w m * lapRowField L₂ ℓ_conf M b e K (wordOrder w) m x U := by
    intro w hw
    filter_upwards [su2_word_field hℓ hcs K z_diag z_off z_tr R hzd_pos hzo_pos ζs ζp ζT ζW hW
      p_uv cw cl hw] with m hm
    rw [idcRawField_off_curvature L₂ F₂ ℓ_conf M b e K _ X p_uv (α := embedPoly4D w)
      (not_isCurvatureChannel_inr (Sum.inl w))]
    exact hm
  have hfl' : ∀ {p : ClosedLoopPoly4D},
      IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
      ∀ᶠ m : ℕ in atTop,
      centredShiftScale su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (p_uv (embedLoopPoly4D p)))
        (twoLoopBetaSchedule SU2Group L₂ b e m) (cube4 (twoLoopTorusSide M K m))
        (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K
          (withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
            (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X)) p_uv
          (embedLoopPoly4D p) m) =
      fun x U ↦ loopRowField L₂ M b e K (su2ScalarTower hℓ hcs z_diag z_off z_tr R
          hzd_pos hzo_pos) p m x U +
        cl p m * lapRowField L₂ ℓ_conf M b e K (loopOrder p) m x U := by
    intro p hp
    filter_upwards [su2_loop_field hℓ hcs K z_diag z_off z_tr R hzd_pos hzo_pos ζs ζp ζT ζW hW
      p_uv cw cl hp] with m hm
    rw [idcRawField_off_curvature L₂ F₂ ℓ_conf M b e K _ X p_uv (α := embedLoopPoly4D p)
      (not_isCurvatureChannel_inr (Sum.inr (Sum.inl p)))]
    exact hm
  have hwf : ∀ D : ℕ, ChannelOverlapFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
        hℓ M ζs ζp ζT ζW hW) X) p_uv (fun i : Fin D ↦ embedPoly4D (famWord ⟨D, i⟩)) := by
    intro D
    refine family_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv _ (hRf D) (htf D) (hff D)
      (hgs D) (hvf D) (hflf D) (fun i ↦ continuous_wordRowField L₂ M b e K _ _) (hcwf D)
      fun i ↦ ?_
    filter_upwards [hfw (famWord_proper ⟨D, i⟩).1] with m hm
    refine hm.trans ?_
    funext x U
    rw [hcw, wordOrder_famWord]
  have hlf : ∀ D : ℕ, ChannelOverlapFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
        hℓ M ζs ζp ζT ζW hW) X) p_uv (fun i : Fin D ↦ embedLoopPoly4D (famLoop ⟨D, i⟩)) := by
    intro D
    refine family_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv _ (hRf D) (htf D) (hff D)
      (hgs D) (hvf D) (hflf D) (fun i ↦ continuous_loopRowField L₂ M b e K _ _) (hclf D)
      fun i ↦ ?_
    filter_upwards [hfl' (famLoop_nontrivial L₂ ⟨D, i⟩)] with m hm
    refine hm.trans ?_
    funext x U
    rw [hcl, loopOrder_famLoop]
  refine ⟨fun w hw ↦ ?_, fun p hp ↦ ?_, fun D ↦ ?_⟩
  · by_cases h : ∃ i, famWord i = w
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      exact ⟨D, _, i, rfl, hwf D⟩
    · refine channel_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv (embedPoly4D w) hρ ht
        hf hv₀ hfl (continuous_wordRowField L₂ M b e K _ w) (hcw₀ w) ?_
      filter_upwards [hfw hw.1] with m hm
      refine hm.trans ?_
      funext x U
      rw [hcw' w h, wordOrder_of_ne h, lapRowField_zero]
  · by_cases h : ∃ i, famLoop i = p
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      exact ⟨D, _, i, rfl, hlf D⟩
    · refine channel_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv (embedLoopPoly4D p) hρ
        ht hf hv₀ hfl (continuous_loopRowField L₂ M b e K _ p) (hcl₀ p) ?_
      filter_upwards [hfl' hp] with m hm
      refine hm.trans ?_
      funext x U
      rw [hcl' p h, loopOrder_of_ne h, lapRowField_zero]
  · refine ⟨fun i ↦ famWord ⟨D, i⟩, fun i ↦ famLoop ⟨D, i⟩, fun i ↦ famWord_proper _,
      fun i ↦ famLoop_nontrivial L₂ _, fun i ↦ ⟨?_, ?_⟩, hwf D, hlf D⟩
    · exact ((Nat.le_succ D).trans_eq (List.length_replicate (n := D + 1)).symm).trans
        (fullChanDim4D_poly_ge_length (famWord ⟨D, i⟩)).1
    · exact ((Nat.le_succ D).trans_eq (List.length_replicate (n := D + 1)).symm).trans
        (fullChanDim4D_loop_ge_length (famLoop ⟨D, i⟩)).1

/-- **THE END THEOREM OF SU(2) ON ONE TOWER, WITH NO ROW OF ANOTHER DIMENSION.** Take a cold
schedule of the defining carrier of SU(2); the second premise with the midpoint clause, the steps
of the two-point function and the steps of the smeared numbers of the four-point member, along its
schedule of two loops on the tori of a `K` with `m ≤ K m`; stress factors, a trace mixing with a
non-zero limit and data `R` of rows, with polynomial bounds; a division of the channels above the
tags into components of tensors of any ranks, in which words and loop monomials have the sign `1`
and the auxiliary rows have the reflection law; four kinds of curvature rows and further entries
`X` of these rows, with polynomial bounds, `X` zero on the rows with four different indices;
exponents with the value `4` at the pseudoscalar tag and at the stress tag `(0, 1)`, at most linear
in the dimension on the loop channels and free elsewhere; and the steps of the pseudoscalar pair,
of the stress pair and of the pair of the difference field. THERE ARE COEFFICIENTS `cw`, `cl`, EACH
ZERO OR ONE AT EVERY RUNG, such that on the tower `T` whose lists hold the steps of the powers of
the lattice Laplacian at these coefficients, the joint excess variance of the raw fields of `T`
itself at the exponents `p_uv`, the reflection asymptotics at the tuples with a curvature channel,
the rotation conjunct at these tensors, the Ward conjunct, the charge relation and the conjuncts of
the expansion give `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
`ClayCompleteFaithfulYangMills4D` of SU(2). The states of all words and loop monomials, the
independent families in every number, the floors of the three reflected pairs and the reflection
asymptotics at every tuple without a curvature channel are proved. Every exponent may be `4`, and
the bound of the joint excess variance is asked of the channels of `T` alone. -/
theorem su2_complete_of_cold_schedule_with_furtherMixing
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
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
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv)
          r_UV γ_lf C_v D →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign higherEquiv.toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_furtherMixing hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T hT c_weib hcweib r_UV γ_lf C_v D hr hγ hCv hD hjoint hcurv hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst T ζs ζp ζT ζW hW X hT p_uv
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  obtain ⟨B0, B1, k0, k1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base_offDiag L₂ F₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M b e ζs ζp ζT ζW z_off K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hz_lo hzo_lo (fun _ ↦ rfl) (fun _ ↦ rfl)
    p_uv hp0 hp1 (by norm_num) (by norm_num) c0 c1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, kw, hkw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e)
    ζW hW (by norm_num) c2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F₂ L₂ F₂ rfl hℓ hkw M b e
    (twoLoopBetaSchedule SU2Group L₂ b e) K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    ζs ζp ζT ζW hW (kroneckerThetaSign nonTagBijectiveEmbed)
    kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      not_isCurvatureChannel_pseudoscalar m
    rw [hT, h3]
    exact ⟨B0.R, B0.t₀, _, B0.f, B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      (not_isCurvatureChannel_stress 0 1) m
    rw [hT, h3]
    exact ⟨B1.R, B1.t₀, _, B1.f, B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    have h3 := fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 1) (k := 2) (l := 3) (by unfold FourDifferent; decide) m
    have h4 := fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 2) (k := 3) (l := 1) (by unfold FourDifferent; decide) m
    rw [hT]
    simp only [h3, h4]
    exact ⟨Bw.R, Bw.t₀, _, Bw.f, Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  obtain ⟨hG, ⟨Q⟩, -⟩ := complete_of_cold_schedule_annulus_orders_and_reduced_tower L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBounds_of_furtherMixing L₂ F₂ hℓ M b e K F₂ rfl rfl hz_ne _ hKtop
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      (polyBounded_withLap hℓ M hR hlow hcw hcl) ζs ζp ζT ζW hW hgrow X hX higherRank higherEquiv
      hsw hsl haux p_uv hpl T hT
      (annulusBound_of_jointExcessVariance L₂ F₂ F₂ hℓ M b e hKtop T p_uv
        hcweib hr hγ hCv hD hjoint)
      hcurv hrot hward hg0 hg1 hg2 hlim hexp)
  exact ⟨hG, ⟨Q⟩, ⟨clayComplete_to_faithful L₂ su2_carrier_faithful Q⟩⟩

/-- **THE SAME WITH TENSORS OF EVERY RANK ON THE AUXILIARY LOOPS.** The theorem above on the data
`tensorRowData` of root 2768: free lists of the words and of the loop monomials and free factors; a
division `e₀` of the auxiliary loops into components of tensors of the ranks `r`; for every tensor a
list of seeds at every rung and one factor. The laws of these rows and of their sectors are
theorems. -/
theorem su2_complete_of_cold_schedule_with_furtherMixing_and_tensor_rows
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {H : Type} {r : H → ℕ} (e₀ : (Σ h : H, Fin (4 ^ r h)) ≃ ClosedLoopPoly4D)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (loopFactor : ClosedLoopPoly4D → ℕ → ℝ) (hloop : ∀ p m, 0 < loopFactor p m)
    (seeds : ∀ h : H, ℕ → List (TensorSeed (r h))) (ρ : H → ℕ)
    (hρ : ∀ (h : H) (m : ℕ), ∀ s ∈ seeds h m, loopPolyRadius s.2.1 ≤ ρ h)
    (blockFactor : H → ℕ → ℝ) (hblock : ∀ h m, 0 < blockFactor h m)
    (hS1 : ∀ w : DisplacedPlaqMonomial4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((polySub w m).map fun r ↦ |r.1|).sum ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS2 : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((loopSub p m).map fun r ↦ |r.1|).sum ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS3 : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      loopFactor p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS4 : ∀ h : H, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      blockFactor h m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS5 : ∀ h : H, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((seeds h m).map fun s ↦ |s.1| *
        (max 1 (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ^ s.2.1.length).sum ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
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
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          ((tensorRowData e₀ polySub loopSub loopFactor hloop seeds ρ hρ blockFactor
            hblock).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv)
          r_UV γ_lf C_v D →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign (blockEquiv e₀).toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv (blockRank r) (blockEquiv e₀) →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign ((blockEquiv e₀)).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) :=
  su2_complete_of_cold_schedule_with_furtherMixing hℓ hz_ne hcs K hK h2A z_diag z_off z_tr
    hzd_pos hzo_pos hz_lo hzo_lo hZ_tr hzd_poly hzo_poly
    (tensorRowData e₀ polySub loopSub loopFactor hloop seeds ρ hρ blockFactor hblock)
    (polyBounded_tensorRowData (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
      ((twoLoopSpacing_properties hℓ (NeZero.pos M)).1 0).le
      (fun m ↦ by
        rw [← div_eq_mul_inv,
          le_div_iff₀ ((twoLoopSpacing_properties hℓ (NeZero.pos M)).1 m), one_mul]
        exact twoLoopSpacing_le_first hℓ M m)
      _ hS1 hS2 hS3 hS4 hS5)
    hlow (blockRank r) (blockEquiv e₀) (blockSign_word e₀) (blockSign_loop e₀)
    (auxReflectionLaw_tensorRowData _) ζs ζp ζT ζW hW hgrow X hX0 hX p_uv hp0 hp1 hpl h0 h1 h2

end EndTheorem

end

end Aperanton.CurvatureRowsWithFurtherMixing4D
