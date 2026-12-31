/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D
import Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D
import Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
import Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

/-!
# The normaliser of a step with a cost of rough plaquettes reads far data through clean walls

Namespace
`Aperanton.NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D`.

## What it binds

A block step from a fine box to the coarse box of half the sides: the coarse link `ℓ` has the
density `exp (a φ (A_ℓ(U)* v)) / M_ℓ(U)` against the invariant law, `A` any average over weighted
paths of fine links (`PathAverage`, root 2876: the stapled average, its mean over the reflections
and the averages between), `a` the sharpness. A COST of the coarse plaquettes: the factor
`exp (- lam χ(D_p(V)))` for every coarse plaquette `p`, `D_p` its deficit, `χ ≥ 0` any smooth shape
that is zero up to a threshold `t` (`ChargeShape`); `powerCharge t j` is one with a free power of
growth. The normaliser of the step with the cost, `N(U) = ∫ K(U, V) exp (- lam ∑ χ(D_p V)) dV`
(`facMass` of root 2840 with the factors of root 2869), and `normFree`, minus its logarithm as
a smooth function of the fine matrix field. Concentric walls of the thickness `8 (n + 2)` about a
coarse site (`wallRadius`, `InWall`); a wall is CLEAN if each of its coarse sites has a fine ball of
the radius `8` on which the fine field is within `η` of the unit in a gauge of its own
(`LocallyFlat`). `MixedLe`, the mixed member of the class of a level (root 2727).

## What it proves

1. THE LATTICE AS HEIGHTS (`levels_linkHeight`, `collars_annuli`, `exists_growth`): distance over
   four from a link is a height in the sense of root 2885 with at most `26244` neighbours of a
   link; concentric annuli are collars in the sense of root 2895; for every charge there is a
   thickness at which the growth asked there holds.
2. CLEAN PLACES (`NearFlat.framed`, `Framed.rough_le`, `Framed.cost_eq_one`): where the fine field
   is near the unit in a gauge of its own the average is near a pure gauge, a coarse link has a
   deficit of at least `r` with at most the chance `exp (- a r / 2)` over the mass of a ball of the
   group, and a plaquette of links below this deficit is below the threshold of the cost, whose
   factor is EXACTLY one there.
3. THE NORMALISER IS A FREE ENERGY OF THE SPLIT FORM (`splitPotential_norm`, `facMass_eq_exp`,
   `normFree_zero`): minus its logarithm is the free energy of independent coarse links with local
   costs, smooth on the matrix fields; with no cost it is zero.
4. THE SCORES (`normScore_eq_sum`, `abs_normScore_le`): the derivatives of the joint potential along
   moves of fine links read the coarse links within two steps, at most `2500`, and up to the third
   order they are at most `12500` times the product of the sizes of the moves, each times
   `10 (1 + ‖φ‖ ‖1‖ a)`.
5. FAR DATA REACH THE NORMALISER THROUGH CLEAN WALLS ALONE (`abs_rightDer_normFree_sub_le`): between
   two fine fields with the same values up to the outermost of `S` clean walls the first derivative
   at a fine link inside differs by at most twice the size of its score times the product over the
   walls of the chances of a crossing. INSIDE OF THE WALLS, BETWEEN THEM AND BEYOND THEM NOTHING IS
   ASKED.
6. THE MIXED MEMBER (`mixedLe_normFree`): for four fine fields that exchange their values across an
   annulus, on which they are within `η` of the unit, with any values inside and outside, the mixed
   difference of the logarithm of the normaliser is at most the number of the fine links inside
   times the bound of a step of one link.
7. AT EVERY LARGE SHARPNESS (`exists_wallNumbers`, `exists_mixedLe_normFree`): with the sharpness
   `a₀ κ` and the cost `c₀ κ` there is ONE width `W`, a number free of `κ` and of the box, such that
   the mixed difference across every annulus of the width `W` is at most
   `C (R₁ + 1) ^ 8 κ exp (- a₀ r κ / 8)`, `R₁` the inner radius.
8. EVERY COMPACT CONNECTED SIMPLE GROUP (`traceNorm_matrixHom`, `exists_stepsOf`,
   `exists_stepsOf_matrixHom`, `exists_mixedLe_normFree_carrier`): the real trace on the matrices of
   the carrier fulfils the hypotheses, each element is reached in a bounded number of straight
   steps, and the mixed member holds with the costs of every power of growth.

## The proof

Given the fine field the coarse links are independent, up to the factors of the cost. At a clean
wall a coarse link is rough with an exponentially small chance and the factor of a plaquette of
links that are not rough is exactly one: the walls are the collars of root 2895, and root
2897 gives the first derivative. A change of one link inside is a path of straight steps in the
group; along it the derivative is integrated, link by link and step by step, with the far field held
at its two values.
The steps of a compact connected group: the elements reached in some number of steps are a set that
is both closed and open.

## The row

Root 2727 takes the mixed member as a hypothesis of the chart modulus of the weight of a level.
Root 2876 has the normaliser of a step with any average as a smooth free energy. Here the part of
the normaliser of the cost in that member is supplied, with a wall whose width is a number.

## The constants at the values the hypotheses force

`linkDegree = 26244`; the chance `exp (- a₀ r κ / 8)` with `r ≤ t / 40`; the smallest sharpness asks
`2 ^ 26246 ≤ exp (a₀ r κ / 8)`, that is `κ` above `145539 / (a₀ r)`; the thickness `n` solves
`(1 + 1 / (2 K)) ^ (n - 1) > 4 (8 n + 1) ^ 4` with `K` the number `192 c₀ Q / (a₀ r)`, `Q` the
largest charge of a plaquette. With `a₀ = 1`, `t = 1 / 10` and `c₀ Q = 1 / 10` these are
`κ ≥ 5.9 · 10 ^ 7` and `n = 997777`. AGAINST THE QUANTITY IT IS USED WITH: root 2727 asks a mixed
difference below a fixed negative power of `κ`; here it is exponentially small in `κ`.

## The controls

No cost: the normaliser is one and its logarithm zero. No wall: the bound of the first derivative is
twice the size of the score. The forged claim leaves the number of the links inside out of the bound
of the mixed difference.

## The field it works towards

The members of the class of a level for the weights of a ladder whose steps have an explicit cost of
rough plaquettes, for the chart modulus of the weight of every level, for the first clause of the
statement on annulus orders (root 2371), the second premise of the end theorem of SU(2) (root
2769).

## The names it supplies

`plaqReads`; `mem_plaqReads`; `linkHeight`; `linkHeight_le_iff`; `linkDegree`; `nearLinks`;
`mem_nearLinks`; `card_links_near`; `termsNear_plaqReads`; `levels_linkHeight`; `exists_growth`;
`rareRough_of_numbers`; `wallRadius`; `collars_annuli`; `TraceNorm`; `trDef`; `trDef_one`;
`TraceNorm.trDef_nonneg`; `TraceNorm.trDef_conj`; `TraceNorm.trDef_inv`;
`norm_hom_mul_sub_one_le`; `TraceNorm.trDef_mul_le`; `TraceNorm.trDef_plaquette_le`;
`expLaw_tail_le`; `linkDev`; `norm_mul_hom_le`; `Framed`; `abs_linkDev_sub_le`; `NearFlat`;
`norm_hom_inv_sub_one`; `norm_pathHol_sub_one_le`; `pathMean_eq_smul`; `norm_pathMean_sub_one_le`;
`NearFlat.framed`; `roughVals`; `continuous_linkDev`; `abs_linkDev_le`; `continuous_trDef`;
`ballMass`; `ballMass_pos`; `Framed.rough_le`; `Framed.plaquette_le`; `plaqCharge`;
`contDiff_plaqCharge`; `wordFun_plaquette_group`; `plaqCharge_group`; `ChargeShape`;
`powerCharge`; `powerCharge_eq`; `trDef_le`; `chargeShape_power`; `plaqCost`; `plaqCost_gauge`;
`continuous_plaqCost`; `localCosts_plaqCost`; `Framed.cost_eq_one`; `avgLaws`;
`isProbabilityMeasure_avgLaws`; `collarLaw_of_framed`; `matField`; `continuous_matField`;
`linkPot`; `normPotential`; `contDiff_linkPot`; `contDiff_costSum`; `contDiff_normPotential`;
`linkPot_eq`; `lpair_smul`; `linkShift`; `linkPot_dev`; `splitPotential_norm`; `normFree`;
`costFactor`; `exp_neg_normPotential`; `facMass_eq_exp`; `integral_exp_linkLog`; `normFree_zero`;
`rightDers_congr_rel`; `rightDer_eq_zero_of_rel`; `rightDers_eq_zero_of_rel`; `ReadsLink`;
`readers`; `mem_readers`; `readers_near`; `card_readers_le`; `fieldWordVal_pathLetters_congr`;
`pathMean_congr`; `SameAt`; `linkPot_congr`; `sameAt_mul`; `fineDir`; `sameAt_fineDir`;
`normScore`; `rightDers_normPotential`; `normScore_eq_sum`; `normScore_congr`;
`normScore_eq_zero`; `rightDers_neg_fun`; `exponentSize`; `kernelSize`; `exponentSize_nonneg`;
`abs_rightDers_linkExponent_sizes`; `contractive_hom`; `abs_rightDers_linkFree_le`;
`abs_rightDers_linkPot_le`; `norm_atLink_le`; `abs_normScore_le`; `WallNumbers`;
`exists_wallNumbers`; `LocallyFlat`; `InWall`; `midLinks`; `card_midLinks_le`; `innLinks`;
`colLinks`; `measurableSet_roughVals`; `WallNumbers.collarSetting`; `LocallyFlat.framed_two`;
`WallNumbers.collarLaw`; `abs_rightDer_normFree_sub_le`; `StepsOf`; `stepBound`; `WallPair`;
`WallPair.moved`; `matField_update`; `matField_step`; `contDiff_normFree`; `stepBound_nonneg`;
`WallPair.abs_step_le`; `WallPair.abs_steps_le`; `WallPair.abs_update_le`;
`WallPair.abs_piecewise_le`; `mixedLe_normFree`; `Reached`; `OneStep`; `Reached.mul`;
`exists_stepsOf`; `exists_mixedLe_normFree`; `traceNorm_matrixHom`; `exists_stepsOf_matrixHom`;
`exists_mixedLe_normFree_carrier`.

## The domain of the statements

Every fine box with sides twice those of the coarse box, every compact group with a unitary matrix
homomorphism and a functional with the trace identity, every average over weighted paths, every
smooth cost that is zero up to a positive threshold; in item 8 every compact connected simple group.
-/

namespace Aperanton.NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D

open MeasureTheory Finset Function
open scoped ENNReal ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_sides_le)
open Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D
open Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
open Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D
open Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D

open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDers_cons contDiff_rightDers contDiff_rightDer hasDerivAt_rightMove
    rightDer_zero_dir rightDer_apply hasFDerivAt_of_smooth linDer_zero_fun exp_link)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potInt_pos)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramFree paramMean paramCov paramCumThree bddMeas_param contDiff_paramFree)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (FieldLetter fieldWordVal wordFun contDiff_wordFun wordCount wordCount_nonneg ContractiveField
    plaqLinkAt plaquetteWord plaqCount plaqCount_nonneg sum_plaqCount_le
    fieldWordVal_plaquetteWord)
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
  (lpair linkMass linkMass_pos linkLog)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom joinCLM joinCLM_mul endCLM contDiff_join rightDers_comp_hom rightDers_sum_fun
    rightDers_add_fun abs_rightDers_paramFree_le matrixHom unitaryHom_matrixHom carrier_letters)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (reTrace_mul_swap)
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
  (unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (carrierSet ringNorm_eq_frobNorm)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos expSurjDelta_spec)
open Aperanton.SimpleLieMatrixReduction4D (carrierRange frobNorm)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (kerOf)
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
  (facMass)
open Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
  (avgFactor)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
  (MixedLe ExchangeFour mul_exp_atLink_of_ne)

noncomputable section
/-! ### 1. The links and the plaquettes of a lattice as the links and the terms of a cost -/

section Lattice

variable {N : Fin 4 → ℕ}

/-- **(1) `plaqReads`.** The links that a plaquette reads. -/
def plaqReads (p : Plaquette4D N) : Finset (Link4D N) := univ.image (plaqLinkAt p)

theorem mem_plaqReads {p : Plaquette4D N} {ℓ : Link4D N} :
    ℓ ∈ plaqReads p ↔ ∃ i, plaqLinkAt p i = ℓ := by
  unfold plaqReads
  rw [mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, mem_univ i, hi⟩⟩

/-- **(1) `linkHeight`.** The height of a link from the link `y`: its distance in units of four,
    rounded up. -/
def linkHeight (y ℓ : Link4D N) : ℕ := (siteInfDist y.1 ℓ.1 + 3) / 4

theorem linkHeight_le_iff {y ℓ : Link4D N} {n : ℕ} :
    linkHeight y ℓ ≤ n ↔ siteInfDist y.1 ℓ.1 ≤ 4 * n := by
  unfold linkHeight
  omega

/-- **(1) `linkDegree`.** A bound of the number of the links within the distance four of a link. -/
def linkDegree : ℕ := 26244

variable [∀ μ, NeZero (N μ)]

/-- **(1) `nearLinks`.** The links within the distance four of a link. -/
def nearLinks (ℓ : Link4D N) : Finset (Link4D N) :=
  univ.filter fun ℓ' ↦ siteInfDist ℓ.1 ℓ'.1 ≤ 4

theorem mem_nearLinks {ℓ ℓ' : Link4D N} : ℓ' ∈ nearLinks ℓ ↔ siteInfDist ℓ.1 ℓ'.1 ≤ 4 := by
  unfold nearLinks
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- The number of the links within a distance of a site. -/
theorem card_links_near (y : Site4D N) (R : ℕ) :
    (univ.filter fun ℓ : Link4D N ↦ siteInfDist y ℓ.1 ≤ R).card ≤ 4 * (2 * R + 1) ^ 4 := by
  have h : (univ.filter fun ℓ : Link4D N ↦ siteInfDist y ℓ.1 ≤ R) =
      (univ.filter fun w : Site4D N ↦ siteInfDist y w ≤ R) ×ˢ (univ : Finset (Fin 4)) := by
    ext ℓ
    rw [mem_filter, mem_product, mem_filter]
    exact ⟨fun h ↦ ⟨⟨mem_univ _, h.2⟩, mem_univ _⟩, fun h ↦ ⟨mem_univ _, h.1.2⟩⟩
  rw [h, card_product, card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 4 (card_ball_siteInfDist_le y R)

/-- **(1) The plaquettes are terms with bounded overlaps**: two plaquettes with a common link read
    links within the distance four, and a link lies on at most `24` plaquettes. -/
theorem termsNear_plaqReads : TermsNear (plaqReads (N := N)) nearLinks 24 where
  two t t' i j l hi hj hj' hl := by
    obtain ⟨a, rfl⟩ := mem_plaqReads.1 hi
    obtain ⟨b, hb⟩ := mem_plaqReads.1 hj
    obtain ⟨c, hc⟩ := mem_plaqReads.1 hj'
    obtain ⟨d, rfl⟩ := mem_plaqReads.1 hl
    have h1 := siteInfDist_sides_le t a b
    have h2 := siteInfDist_sides_le t' c d
    have h3 := siteInfDist_triangle (plaqLinkAt t a).1 j.1 (plaqLinkAt t' d).1
    rw [hb] at h1
    rw [hc] at h2
    exact mem_nearLinks.2 (h3.trans (Nat.add_le_add h1 h2))
  count i := by
    have h : ((univ.filter fun t : Plaquette4D N ↦ i ∈ plaqReads t).card : ℝ) ≤ 24 := by
      refine le_trans ?_ (sum_plaqCount_le i)
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_le_sum fun t _ ↦ ?_
      split_ifs with ht
      · obtain ⟨k, hk⟩ := mem_plaqReads.1 ht
        have h1 := single_le_sum
          (f := fun j : Fin 4 ↦ if plaqLinkAt t j = i then (1 : ℝ) else 0)
          (fun j _ ↦ by split_ifs <;> norm_num) (mem_univ k)
        simp only [hk, ↓reduceIte] at h1
        rw [Nat.cast_one]
        exact h1
      · exact plaqCount_nonneg i t
    exact_mod_cast h

/-- **(1) The heights from a link**: they rise by at most one along the neighbours. -/
theorem levels_linkHeight (y : Link4D N) :
    Levels nearLinks (linkHeight y) {y} linkDegree where
  self i := mem_nearLinks.2 ((siteInfDist_self i.1).le.trans (Nat.zero_le _))
  step i j hj := by
    have h1 := mem_nearLinks.1 hj
    have h2 := siteInfDist_triangle y.1 i.1 j.1
    unfold linkHeight
    omega
  zero i hi := by
    rw [mem_singleton.1 hi]
    unfold linkHeight
    rw [siteInfDist_self]
  card i := (card_links_near i.1 4).trans (by unfold linkDegree; norm_num)

/-- **(1) `exists_growth`.** THE THICKNESS OF A WALL: for every charge `K` there is a height at
    which the growth `(1 + 1 / (2 K)) ^ (n - m)` is above the number of the links up to it, counted
    from a ball of the radius `R`. It reads `K`, `m` and `R` alone. -/
theorem exists_growth (K m R : ℕ) :
    ∃ n, m ≤ n ∧
      (2 * K) ^ (n - m) * (4 * (8 * n + 2 * R + 1) ^ 4) < (2 * K + 1) ^ (n - m) := by
  have hK : (0 : ℝ) < 2 * K + 1 := by positivity
  set r : ℝ := 2 * K / (2 * K + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hK]
    exact lt_add_one _
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := r)
    (by rwa [abs_of_nonneg hr0])
  have hc : (0 : ℝ) < 1 / (4 * (8 * m + 2 * R + 9) ^ 4) := by positivity
  obtain ⟨j, hj, hj1⟩ :=
    ((h.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨m + j, Nat.le_add_right m j, ?_⟩
  rw [Nat.add_sub_cancel_left]
  have hj2 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h1 : 8 * ((m : ℝ) + j) + 2 * R + 1 ≤ (8 * m + 2 * R + 9) * j := by
    nlinarith [mul_nonneg hm (sub_nonneg.2 hj2), mul_nonneg hR (sub_nonneg.2 hj2)]
  have h2 : (j : ℝ) ^ 4 * r ^ j * (4 * (8 * m + 2 * R + 9) ^ 4) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hj
  have h3 : r ^ j * (4 * (8 * ((m : ℝ) + j) + 2 * R + 1) ^ 4) < 1 := by
    refine lt_of_le_of_lt ?_ h2
    have h4 : (8 * ((m : ℝ) + j) + 2 * R + 1) ^ 4 ≤ ((8 * m + 2 * R + 9) * j) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    calc r ^ j * (4 * (8 * ((m : ℝ) + j) + 2 * R + 1) ^ 4)
        ≤ r ^ j * (4 * ((8 * m + 2 * R + 9) * j) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by norm_num))
            (pow_nonneg hr0 j)
      _ = (j : ℝ) ^ 4 * r ^ j * (4 * (8 * m + 2 * R + 9) ^ 4) := by ring
  have h5 : (2 * (K : ℝ)) ^ j = r ^ j * (2 * K + 1) ^ j := by
    rw [← mul_pow, hr, div_mul_cancel₀ _ hK.ne']
  have h6 : (2 * (K : ℝ)) ^ j * (4 * (8 * ((m : ℝ) + j) + 2 * R + 1) ^ 4) < (2 * K + 1) ^ j := by
    rw [h5]
    calc r ^ j * (2 * (K : ℝ) + 1) ^ j * (4 * (8 * ((m : ℝ) + j) + 2 * R + 1) ^ 4)
        = r ^ j * (4 * (8 * ((m : ℝ) + j) + 2 * R + 1) ^ 4) * (2 * K + 1) ^ j := by ring
      _ < 1 * (2 * (K : ℝ) + 1) ^ j := mul_lt_mul_of_pos_right h3 (pow_pos hK j)
      _ = (2 * (K : ℝ) + 1) ^ j := one_mul _
  exact_mod_cast h6

/-- **(1) The numbers of the crossing from every link of the lattice.** -/
theorem rareRough_of_numbers {S : Type*} [MeasurableSpace S] {bad : Link4D N → Set S}
    (hb : ∀ i, MeasurableSet (bad i)) {ω₀ δ : ℝ} {K m n : ℕ} (hω : 0 < ω₀) (hω1 : ω₀ ≤ 1)
    (hδ : 0 < δ) (hδ1 : 2 ^ (linkDegree + 1) * δ ≤ 1 / 2) (hK : δ ^ (2 * K) ≤ (ω₀ * ω₀) ^ 24)
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hg : (2 * K) ^ (n - m) * (4 * (8 * n + 1) ^ 4) < (2 * K + 1) ^ (n - m)) (y : Link4D N) :
    RareRough plaqReads nearLinks (linkHeight y) {y} 24 n linkDegree K m bad ω₀ δ where
  terms := termsNear_plaqReads
  levels := levels_linkHeight y
  meas_bad := hb
  cost_pos := hω
  cost_le := hω1
  dev_pos := hδ
  dev_le := hδ1
  cost_dev := hK
  one_le := hm
  le_height := hmn
  growth := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hg
    have h := card_links_near y.1 (4 * n)
    have e : (univ.filter fun i : Link4D N ↦ linkHeight y i ≤ n) =
        univ.filter fun i : Link4D N ↦ siteInfDist y.1 i.1 ≤ 4 * n :=
      filter_congr fun i _ ↦ linkHeight_le_iff
    rw [e]
    refine h.trans (le_of_eq ?_)
    ring

/-- The radius of the inside of the annulus `s` about a site: annuli of the thickness
    `8 (n + 2)` beyond the radius `R`. -/
def wallRadius (R n s : ℕ) : ℕ := R + 8 * (n + 2) * (s + 1)

/-- **(1) `collars_annuli`.** CONCENTRIC ANNULI ARE COLLARS: `S` of them about a site, all beyond
    the distance `R`, each of the thickness `8 (n + 2)`. -/
theorem collars_annuli (x : Site4D N) (R n S : ℕ) :
    Collars nearLinks linkHeight n (range S)
      (fun s ↦ univ.filter fun ℓ : Link4D N ↦ siteInfDist x ℓ.1 ≤ wallRadius R n s)
      (fun s ↦ univ.filter fun ℓ : Link4D N ↦ wallRadius R n s < siteInfDist x ℓ.1 ∧
        siteInfDist x ℓ.1 ≤ wallRadius R n s + 4)
      (fun s ↦ univ.filter fun ℓ : Link4D N ↦
        wallRadius R n s < siteInfDist x ℓ.1 + 4 * (n + 1) ∧
          siteInfDist x ℓ.1 ≤ wallRadius R n s + 4 * (n + 2)) where
  border s _ i hi j hj := by
    have h1 := (mem_filter.1 hi).2
    have h2 := mem_nearLinks.1 hj
    have h3 := siteInfDist_triangle x i.1 j.1
    by_cases h : siteInfDist x j.1 ≤ wallRadius R n s
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, not_le.1 h, by omega⟩)
  within s _ y hy i hi := by
    have h1 := (mem_filter.1 hy).2
    have h2 := linkHeight_le_iff.1 hi
    have h3 := siteInfDist_triangle x y.1 i.1
    have h4 := siteInfDist_triangle x i.1 y.1
    rw [siteInfDist_symm i.1 y.1] at h4
    exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩
  apart s _ s' _ hs := by
    have key : ∀ {a b : ℕ}, a < b → wallRadius R n a + 8 * (n + 2) ≤ wallRadius R n b := by
      intro a b hab
      unfold wallRadius
      have h : 8 * (n + 2) * (a + 1 + 1) ≤ 8 * (n + 2) * (b + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_add_one (8 * (n + 2)) (a + 1)] at h
      omega
    rw [Finset.disjoint_left]
    intro i hi hi'
    have h1 := (mem_filter.1 hi).2
    have h2 := (mem_filter.1 hi').2
    rcases lt_or_gt_of_ne hs with h | h
    · have := key h
      omega
    · have := key h
      omega

end Lattice

/-! ### 2. The deficits of a group with a real trace -/

section Deficit

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*} [Group G]

/-- **(2) `TraceNorm`.** A REAL TRACE WHOSE DEFICIT IS HALF THE SQUARE OF THE DISTANCE TO THE UNIT:
    a homomorphism `ρ` of the group that takes the inverse to the star and does not raise a norm,
    and a linear function `φ` with the property of a trace that does not see the star. -/
structure TraceNorm [TopologicalSpace G] (φ : M →L[ℝ] ℝ) (ρ : G →* M) : Prop where
  unitary : UnitaryHom ρ
  trace : ∀ x y, φ (x * y) = φ (y * x)
  star_eq : ∀ x, φ (star x) = φ x
  sq : ∀ g, ‖ρ g - 1‖ ^ 2 = 2 * (φ 1 - φ (ρ g))

/-- **(2) `trDef`.** The deficit of an element of the group. -/
def trDef (φ : M →L[ℝ] ℝ) (ρ : G →* M) (g : G) : ℝ := φ 1 - φ (ρ g)

omit [StarRing M] in
theorem trDef_one (φ : M →L[ℝ] ℝ) (ρ : G →* M) : trDef φ ρ 1 = 0 := by
  unfold trDef
  rw [map_one ρ, sub_self]

variable [TopologicalSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M}

theorem TraceNorm.trDef_nonneg (h : TraceNorm φ ρ) (g : G) : 0 ≤ trDef φ ρ g := by
  have h1 := h.sq g
  have h2 := sq_nonneg ‖ρ g - 1‖
  unfold trDef
  linarith

theorem TraceNorm.trDef_conj (h : TraceNorm φ ρ) (g u : G) :
    trDef φ ρ (g * u * g⁻¹) = trDef φ ρ u := by
  unfold trDef
  rw [map_mul, h.trace, ← map_mul, inv_mul_cancel_left]

theorem TraceNorm.trDef_inv (h : TraceNorm φ ρ) (g : G) : trDef φ ρ g⁻¹ = trDef φ ρ g := by
  unfold trDef
  rw [h.unitary.inv, h.star_eq]

omit [NormedAlgebra ℝ M] in
theorem norm_hom_mul_sub_one_le (hu : UnitaryHom ρ) (g u : G) :
    ‖ρ (g * u) - 1‖ ≤ ‖ρ g - 1‖ + ‖ρ u - 1‖ := by
  have e : ρ (g * u) - 1 = ρ g * (ρ u - 1) + (ρ g - 1) := by
    rw [map_mul]
    noncomm_ring
  rw [e, add_comm ‖ρ g - 1‖]
  exact (norm_add_le _ _).trans (add_le_add_left (hu.contr g _) _)

/-- **(2) The deficit of a product.** -/
theorem TraceNorm.trDef_mul_le (h : TraceNorm φ ρ) (g u : G) :
    trDef φ ρ (g * u) ≤ 2 * trDef φ ρ g + 2 * trDef φ ρ u := by
  have h1 := norm_hom_mul_sub_one_le h.unitary g u
  have h2 := h.sq (g * u)
  have h3 := h.sq g
  have h4 := h.sq u
  have h5 : ‖ρ (g * u) - 1‖ ^ 2 ≤ (‖ρ g - 1‖ + ‖ρ u - 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold trDef
  nlinarith [sq_nonneg (‖ρ g - 1‖ - ‖ρ u - 1‖)]

/-- **(2) The deficit of a plaquette from those of its four links.** -/
theorem TraceNorm.trDef_plaquette_le (h : TraceNorm φ ρ) {N : Fin 4 → ℕ} (V : Link4D N → G)
    (p : Plaquette4D N) {s : ℝ} (hs : ∀ i, trDef φ ρ (V (plaqLinkAt p i)) ≤ s) :
    trDef φ ρ (plaquetteHolonomy4D V p) ≤ 32 * s := by
  have h0 : trDef φ ρ (V (p.1, p.2.1.1)) ≤ s := hs 0
  have h1 : trDef φ ρ (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ≤ s := hs 1
  have h2 : trDef φ ρ (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ≤ s := hs 2
  have h3 : trDef φ ρ (V (p.1, p.2.1.2)) ≤ s := hs 3
  have hs0 : 0 ≤ s := (h.trDef_nonneg _).trans h0
  have e1 := h.trDef_mul_le (V (p.1, p.2.1.1) * V (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
    (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹) (V (p.1, p.2.1.2))⁻¹
  have e2 := h.trDef_mul_le (V (p.1, p.2.1.1) * V (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
  have e3 := h.trDef_mul_le (V (p.1, p.2.1.1)) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2))
  rw [h.trDef_inv] at e1 e2
  change trDef φ ρ (V (p.1, p.2.1.1) * V (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
    (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (V (p.1, p.2.1.2))⁻¹) ≤ 32 * s
  linarith

end Deficit

/-! ### 3. The law of one coarse link about the average of the fine field -/

section Tail

/-- **(3) `expLaw_tail_le`.** THE TAIL OF THE LAW OF A LINK with the density `exp (- a D)`: the
    values with `D ≥ r` have at most the chance `exp (- a r / 2)` over the mass of the values with
    `D ≤ r / 2`. -/
theorem expLaw_tail_le {S : Type*} [MeasurableSpace S] {lam : Measure S} [IsProbabilityMeasure lam]
    {D : S → ℝ} (hD : Measurable D) {B : ℝ} (hB : ∀ v, |D v| ≤ B) {a r c m₀ : ℝ} (ha : 0 ≤ a)
    (hm₀ : 0 < m₀) (hm : m₀ ≤ lam.real {v | D v ≤ r / 2}) :
    expLaw lam (fun v ↦ a * D v + c) {v | r ≤ D v} ≤
      ENNReal.ofReal (Real.exp (-(a * (r / 2))) / m₀) := by
  have hp : Measurable fun v ↦ a * D v + c := (hD.const_mul a).add_const c
  have hpB : ∀ v, |a * D v + c| ≤ a * B + |c| := fun v ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hB v) ha
  have hi := integrable_exp_neg (lam := lam) hp hpB
  set Z : ℝ := ∫ w, Real.exp (-(a * D w + c)) ∂lam with hZdef
  have hs : MeasurableSet {v | D v ≤ r / 2} := measurableSet_le hD measurable_const
  have hZ : Real.exp (-(a * (r / 2) + c)) * m₀ ≤ Z := by
    calc Real.exp (-(a * (r / 2) + c)) * m₀
        ≤ Real.exp (-(a * (r / 2) + c)) * lam.real {v | D v ≤ r / 2} :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = ∫ _ in {v | D v ≤ r / 2}, Real.exp (-(a * (r / 2) + c)) ∂lam := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in {v | D v ≤ r / 2}, Real.exp (-(a * D w + c)) ∂lam := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hs
            fun w hw ↦ ?_
          have h1 : D w ≤ r / 2 := hw
          have h2 := mul_le_mul_of_nonneg_left h1 ha
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ Z := setIntegral_le_integral hi
          (Filter.Eventually.of_forall fun w ↦ (Real.exp_pos _).le)
  have hZ0 : 0 < Z := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm₀) hZ
  have ht : MeasurableSet {v | r ≤ D v} := measurableSet_le measurable_const hD
  have hpt : ∀ v ∈ {v | r ≤ D v}, ENNReal.ofReal (Real.exp (-(a * D v + c)) / Z) ≤
      ENNReal.ofReal (Real.exp (-(a * (r / 2))) / m₀) := fun v hv ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : r ≤ D v := hv
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    rw [div_le_div_iff₀ hZ0 hm₀]
    have h3 : Real.exp (-(a * D v + c)) ≤
        Real.exp (-(a * (r / 2))) * Real.exp (-(a * (r / 2) + c)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-(a * D v + c)) * m₀
        ≤ Real.exp (-(a * (r / 2))) * Real.exp (-(a * (r / 2) + c)) * m₀ :=
          mul_le_mul_of_nonneg_right h3 hm₀.le
      _ = Real.exp (-(a * (r / 2))) * (Real.exp (-(a * (r / 2) + c)) * m₀) := mul_assoc _ _ _
      _ ≤ Real.exp (-(a * (r / 2))) * Z := mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
  unfold expLaw
  rw [withDensity_apply _ ht]
  refine (setLIntegral_mono' ht hpt).trans ?_
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' prob_le_one

end Tail

section Average

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  {G : Type*} [Group G] [TopologicalSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- **(3) `linkDev`.** The deficit of a value `v` of a coarse link against the average `b` of the
    fine field at the link. -/
def linkDev (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : M) (v : G) : ℝ := φ 1 - lpair φ b (ρ v)

omit [NormedAlgebra ℝ M] in
theorem norm_mul_hom_le (hu : UnitaryHom ρ) (x : M) (g : G) : ‖x * ρ g‖ ≤ ‖x‖ := by
  have h1 : star (x * ρ g) = ρ g⁻¹ * star x := by rw [star_mul, hu.inv]
  rw [← norm_star (x * ρ g), h1, ← norm_star x]
  exact hu.contr g⁻¹ (star x)

/-- **(3) `Framed`.** THE AVERAGE FIELD `b` IS FRAMED ABOUT A SITE: turned by one gauge function it
    is within `ε` of the unit at every link up to the distance `R`. -/
def Framed {N : Fin 4 → ℕ} (ρ : G →* M) (b : Link4D N → M) (y : Site4D N) (R : ℕ) (ε : ℝ) : Prop :=
  ∃ γ : Site4D N → G, ∀ ℓ : Link4D N, siteInfDist y ℓ.1 ≤ R →
    ‖ρ (γ ℓ.1) * b ℓ * ρ (γ (shiftSite4D ℓ.1 ℓ.2))⁻¹ - 1‖ ≤ ε

/-- **(3) Against an average near a value of the group the deviation is the deficit of the turned
    value.** -/
theorem abs_linkDev_sub_le (h : TraceNorm φ ρ) {b : M} {x y : G} {ε : ℝ}
    (hb : ‖ρ x * b * ρ y⁻¹ - 1‖ ≤ ε) (v : G) :
    |linkDev φ ρ b v - trDef φ ρ (x * v * y⁻¹)| ≤ ‖φ‖ * ε := by
  set b' : M := ρ x * b * ρ y⁻¹ with hb'
  have e1 : lpair φ b (ρ v) = φ (star b' * ρ (x * v * y⁻¹)) := by
    have e2 : star b' = ρ y * star b * ρ x⁻¹ := by
      rw [hb', star_mul, star_mul, ← h.unitary.inv, ← h.unitary.inv, inv_inv, mul_assoc]
    have e3 : star b' * ρ (x * v * y⁻¹) = ρ y * (star b * ρ v) * ρ y⁻¹ := by
      rw [e2]
      calc ρ y * star b * ρ x⁻¹ * ρ (x * v * y⁻¹)
          = ρ y * star b * (ρ x⁻¹ * ρ (x * v * y⁻¹)) := mul_assoc _ _ _
        _ = ρ y * star b * (ρ v * ρ y⁻¹) := by
            rw [← map_mul ρ x⁻¹, ← map_mul ρ v]
            congr 2
            group
        _ = ρ y * (star b * ρ v) * ρ y⁻¹ := by noncomm_ring
    rw [e3, h.trace, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rfl
  have e4 : linkDev φ ρ b v - trDef φ ρ (x * v * y⁻¹) =
      φ ((1 - star b') * ρ (x * v * y⁻¹)) := by
    unfold linkDev trDef
    rw [e1, sub_mul, one_mul, map_sub]
    ring
  rw [e4, ← Real.norm_eq_abs]
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ))
  refine (norm_mul_hom_le h.unitary _ _).trans ?_
  have e5 : 1 - star b' = star (1 - b') := by rw [star_sub, star_one]
  rw [e5, norm_star, norm_sub_rev]
  exact hb

end Average

/-! ### 4. Fields near the unit in one gauge give framed averages, and rough values are rare -/

section Frames

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  {G : Type*} [Group G] [TopologicalSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- **(4) `NearFlat`.** THE FIELD `U` IS NEAR THE UNIT IN ONE GAUGE ABOUT A SITE: turned by one
    gauge function it is within `η` of the unit at every link up to the distance `D`. -/
def NearFlat {N : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D N → G) (x : Site4D N) (D : ℕ)
    (η : ℝ) : Prop :=
  ∃ g : Site4D N → G, ∀ e : Link4D N, siteInfDist e.1 x ≤ D →
    ‖ρ (gaugeTransform4D g U e) - 1‖ ≤ η

omit [NormedAlgebra ℝ M] in
theorem norm_hom_inv_sub_one (hu : UnitaryHom ρ) (g : G) : ‖ρ g⁻¹ - 1‖ = ‖ρ g - 1‖ := by
  rw [hu.inv, ← norm_star (ρ g - 1), star_sub, star_one]

omit [NormedAlgebra ℝ M] in
/-- The product along a path of links near the unit. -/
theorem norm_pathHol_sub_one_le {N : Fin 4 → ℕ} (hu : UnitaryHom ρ) {U : Link4D N → G} {η : ℝ}
    {p : LinkPath N} (h : ∀ s ∈ p, ‖ρ (U s.1) - 1‖ ≤ η) :
    ‖ρ (pathHol U p) - 1‖ ≤ p.length * η := by
  induction p with
  | nil =>
    change ‖ρ (1 : G) - 1‖ ≤ _
    rw [map_one, sub_self, norm_zero, List.length_nil, Nat.cast_zero, zero_mul]
  | cons s p ih =>
    have h1 := h s List.mem_cons_self
    have h2 := ih fun s' hs' ↦ h s' (List.mem_cons_of_mem s hs')
    have h3 : ‖ρ (bif s.2 then (U s.1)⁻¹ else U s.1) - 1‖ ≤ η := by
      cases s.2
      · exact h1
      · change ‖ρ (U s.1)⁻¹ - 1‖ ≤ η
        rwa [norm_hom_inv_sub_one hu]
    change ‖ρ ((bif s.2 then (U s.1)⁻¹ else U s.1) * pathHol U p) - 1‖ ≤ _
    refine (norm_hom_mul_sub_one_le hu _ _).trans ((add_le_add h3 h2).trans (le_of_eq ?_))
    rw [List.length_cons]
    push_cast
    ring

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ}

omit [NormedStarGroup M] in
theorem pathMean_eq_smul (a : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) :
    pathMean a U ℓ = a • pathMean 1 U ℓ := by
  unfold pathMean
  rw [smul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, one_mul]

/-- **(4) The average over paths of links near the unit is near the unit.** -/
theorem norm_pathMean_sub_one_le (hu : UnitaryHom ρ) {U : Link4D Nf → G} {η : ℝ} (hη : 0 ≤ η)
    (ℓ : Link4D Nc)
    (h : ∀ t ∈ pathTerms ℓ.2, ∀ s ∈ PathAverage.path (Nf := Nf) ℓ t, ‖ρ (U s.1) - 1‖ ≤ η) :
    ‖pathMean 1 (fun e ↦ ρ (U e)) ℓ - 1‖ ≤ 10 * η := by
  have e1 : pathMean 1 (fun e ↦ ρ (U e)) ℓ - 1 = ∑ t ∈ pathTerms ℓ.2,
      pathWeight t • (ρ (pathHol U (PathAverage.path ℓ t)) - 1) := by
    unfold pathMean
    simp only [one_mul, smul_sub, sum_sub_distrib]
    rw [← sum_smul, sum_pathWeight, one_smul]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [fieldWordVal_pathWord (U := U) (j := id) (f := fun e ↦ ρ (U e)) hu.inv
      (fun _ ↦ rfl) ℓ t]
  rw [e1]
  calc ‖∑ t ∈ pathTerms ℓ.2, pathWeight t • (ρ (pathHol U (PathAverage.path ℓ t)) - 1)‖
      ≤ ∑ t ∈ pathTerms ℓ.2, ‖pathWeight t • (ρ (pathHol U (PathAverage.path ℓ t)) - 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ pathTerms ℓ.2, pathWeight t * (10 * η) := by
        refine sum_le_sum fun t ht ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pathWeight_nonneg t)]
        refine mul_le_mul_of_nonneg_left ?_ (pathWeight_nonneg t)
        refine (norm_pathHol_sub_one_le hu (h t ht)).trans
          (mul_le_mul_of_nonneg_right ?_ hη)
        exact_mod_cast PathAverage.length_path ℓ t
    _ = 10 * η := by rw [← sum_mul, sum_pathWeight, one_mul]

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **(4) `NearFlat.framed`.** A FINE FIELD NEAR THE UNIT IN ONE GAUGE HAS A FRAMED AVERAGE. -/
theorem NearFlat.framed (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ)
    {U : Link4D Nf → G} {y : Site4D Nc} {R D : ℕ} {η : ℝ} (hη : 0 ≤ η) (hD : 2 * R + 4 ≤ D)
    (h : NearFlat ρ U (dblSite4D (Nf := Nf) y) D η) :
    Framed ρ (pathMean (Nc := Nc) 1 fun e ↦ ρ (U e)) y R (10 * η) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun z ↦ g (dblSite4D z), fun ℓ hℓ ↦ ?_⟩
  rw [← pathMean_gauge hNf hu.inv 1 g U ℓ]
  refine norm_pathMean_sub_one_le hu hη ℓ fun t ht s hs ↦ hg s.1 ?_
  have h2 := PathAverage.near hNf ℓ t ht s hs
  have h3 : siteInfDist (dblSite4D (Nf := Nf) ℓ.1) (dblSite4D (Nf := Nf) y) ≤
      2 * siteInfDist ℓ.1 y + 1 := by
    have h := siteInfDist_le_two_mul_fineBlock4D_add_one hNf (dblSite4D (Nf := Nf) ℓ.1)
      (dblSite4D (Nf := Nf) y)
    rwa [fineBlock4D_dblSite4D hNf, fineBlock4D_dblSite4D hNf] at h
  have h4 := siteInfDist_triangle s.1.1 (dblSite4D (Nf := Nf) ℓ.1) (dblSite4D (Nf := Nf) y)
  rw [siteInfDist_symm ℓ.1 y] at h3
  omega

end Frames

section Rough

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  {G : Type*} [Group G] [TopologicalSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M} {N : Fin 4 → ℕ}

/-- **(4) `roughVals`.** THE ROUGH VALUES OF A COARSE LINK: those with a deficit of at least `r`
    against the average of the fine field at the link. -/
def roughVals (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : Link4D N → M) (r : ℝ) (ℓ : Link4D N) : Set G :=
  {v | r ≤ linkDev φ ρ (b ℓ) v}

omit [NormedStarGroup M] in
theorem continuous_linkDev (hu : UnitaryHom ρ) (b : M) : Continuous (linkDev φ ρ b) :=
  continuous_const.sub (φ.continuous.comp (continuous_const.mul hu.cont))

theorem abs_linkDev_le (hu : UnitaryHom ρ) (b : M) (v : G) :
    |linkDev φ ρ b v| ≤ |φ 1| + ‖φ‖ * ‖b‖ := by
  unfold linkDev lpair
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [← Real.norm_eq_abs]
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ))
  exact (norm_mul_hom_le hu _ _).trans (norm_star b).le

omit [NormedStarGroup M] in
theorem continuous_trDef (hu : UnitaryHom ρ) : Continuous (trDef φ ρ) :=
  continuous_const.sub (φ.continuous.comp hu.cont)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **(4) `ballMass`.** The Haar mass of the elements with a deficit of at most `s`. -/
def ballMass (φ : M →L[ℝ] ℝ) (ρ : G →* M) (s : ℝ) : ℝ := (probHaar G).real {g | trDef φ ρ g ≤ s}

omit [NormedStarGroup M] in
theorem ballMass_pos (hu : UnitaryHom ρ) {s : ℝ} (hs : 0 < s) : 0 < ballMass φ ρ s := by
  have ho : IsOpen {g : G | trDef φ ρ g < s} := isOpen_lt (continuous_trDef hu) continuous_const
  have h1 : 0 < probHaar G {g : G | trDef φ ρ g < s} := by
    refine ho.measure_pos _ ⟨1, ?_⟩
    change trDef φ ρ 1 < s
    rwa [trDef_one]
  have h2 : 0 < probHaar G {g : G | trDef φ ρ g ≤ s} :=
    h1.trans_le (measure_mono fun g (hg : trDef φ ρ g < s) ↦ hg.le)
  exact ENNReal.toReal_pos h2.ne' (measure_ne_top _ _)

/-- **(4) `Framed.rough_le`.** ROUGH VALUES ARE RARE WHERE THE AVERAGE IS FRAMED: with the
    sharpness `a` a rough value has at most the chance `exp (- a r / 2)` over the mass of a ball of
    the group, a number that reads neither the field nor the box. -/
theorem Framed.rough_le (h : TraceNorm φ ρ) {b : Link4D N → M} {y : Site4D N} {R : ℕ}
    {ε r a c : ℝ} (hb : Framed ρ b y R ε) (hε : ‖φ‖ * ε ≤ r / 4) (hr : 0 < r) (ha : 0 ≤ a)
    {ℓ : Link4D N} (hℓ : siteInfDist y ℓ.1 ≤ R) :
    expLaw (probHaar G) (fun v ↦ a * linkDev φ ρ (b ℓ) v + c) (roughVals φ ρ b r ℓ) ≤
      ENNReal.ofReal (Real.exp (-(a * (r / 2))) / ballMass φ ρ (r / 4)) := by
  obtain ⟨γ, hγ⟩ := hb
  have h1 := hγ ℓ hℓ
  refine expLaw_tail_le (continuous_linkDev h.unitary _).measurable
    (abs_linkDev_le h.unitary (b ℓ)) ha (ballMass_pos h.unitary (by positivity)) ?_
  have hp : MeasurePreserving (fun v : G ↦ γ ℓ.1 * v * (γ (shiftSite4D ℓ.1 ℓ.2))⁻¹)
      (probHaar G) (probHaar G) :=
    (measurePreserving_mul_right (probHaar G) (γ (shiftSite4D ℓ.1 ℓ.2))⁻¹).comp
      (measurePreserving_mul_left (probHaar G) (γ ℓ.1))
  have hs : MeasurableSet {g : G | trDef φ ρ g ≤ r / 4} :=
    (isClosed_le (continuous_trDef h.unitary) continuous_const).measurableSet
  have h2 : ballMass φ ρ (r / 4) = (probHaar G).real
      ((fun v : G ↦ γ ℓ.1 * v * (γ (shiftSite4D ℓ.1 ℓ.2))⁻¹) ⁻¹' {g | trDef φ ρ g ≤ r / 4}) := by
    unfold ballMass Measure.real
    rw [hp.measure_preimage hs.nullMeasurableSet]
  rw [h2]
  refine measureReal_mono (fun v hv ↦ ?_) (measure_ne_top _ _)
  have h3 := (abs_le.1 (abs_linkDev_sub_le h h1 v)).2
  have h4 : trDef φ ρ (γ ℓ.1 * v * (γ (shiftSite4D ℓ.1 ℓ.2))⁻¹) ≤ r / 4 := hv
  change linkDev φ ρ (b ℓ) v ≤ r / 2
  linarith

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- **(4) `Framed.plaquette_le`.** A PLAQUETTE OF CLEAN LINKS HAS A SMALL DEFICIT where the average
    is framed. -/
theorem Framed.plaquette_le (h : TraceNorm φ ρ) {b : Link4D N → M} {y : Site4D N} {R : ℕ}
    {ε r : ℝ} (hb : Framed ρ b y R ε) (p : Plaquette4D N)
    (hp : ∀ ℓ ∈ plaqReads p, siteInfDist y ℓ.1 ≤ R) {V : Link4D N → G}
    (hV : ∀ ℓ ∈ plaqReads p, V ℓ ∉ roughVals φ ρ b r ℓ) :
    trDef φ ρ (plaquetteHolonomy4D V p) ≤ 32 * (r + ‖φ‖ * ε) := by
  obtain ⟨γ, hγ⟩ := hb
  have h1 : ∀ i, trDef φ ρ (gaugeTransform4D γ V (plaqLinkAt p i)) ≤ r + ‖φ‖ * ε := fun i ↦ by
    have hi : plaqLinkAt p i ∈ plaqReads p := mem_plaqReads.2 ⟨i, rfl⟩
    have h2 := (abs_le.1 (abs_linkDev_sub_le h (hγ _ (hp _ hi)) (V (plaqLinkAt p i)))).1
    have h3 : linkDev φ ρ (b (plaqLinkAt p i)) (V (plaqLinkAt p i)) < r := not_le.1 (hV _ hi)
    change trDef φ ρ (γ (plaqLinkAt p i).1 * V (plaqLinkAt p i) *
      (γ (shiftSite4D (plaqLinkAt p i).1 (plaqLinkAt p i).2))⁻¹) ≤ _
    linarith
  have h4 := h.trDef_plaquette_le (gaugeTransform4D γ V) p h1
  rwa [plaquetteHolonomy4D_gaugeTransform, h.trDef_conj] at h4

end Rough

/-! ### 5. A smooth cost of the rough plaquettes, silent at clean links -/

section Charge

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {φ : M →L[ℝ] ℝ}
  {N : Fin 4 → ℕ} {χ : ℝ → ℝ}

/-- **(5) `plaqCharge`.** THE CHARGE OF A PLAQUETTE: a function `χ` of its deficit, read at a field
    of matrices. -/
def plaqCharge (φ : M →L[ℝ] ℝ) (χ : ℝ → ℝ) (p : Plaquette4D N) (V : Link4D N → M) : ℝ :=
  χ (φ 1 - wordFun φ (plaquetteWord p) V)

theorem contDiff_plaqCharge [NormedStarGroup M] [StarModule ℝ M] [∀ μ, NeZero (N μ)]
    (hχ : ContDiff ℝ ∞ χ) (p : Plaquette4D N) : ContDiff ℝ ∞ (plaqCharge (N := N) φ χ p) :=
  hχ.comp (contDiff_const.sub (contDiff_wordFun φ _))

variable {G : Type*} [Group G] {ρ : G →* M}

theorem wordFun_plaquette_group (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (V : Link4D N → G)
    (p : Plaquette4D N) :
    wordFun φ (plaquetteWord p) (fun ℓ ↦ ρ (V ℓ)) = φ (ρ (plaquetteHolonomy4D V p)) := by
  unfold wordFun
  rw [fieldWordVal_plaquetteWord]
  congr 1
  unfold plaquetteHolonomy4D
  simp only [map_mul, hρ, mul_one, mul_assoc]

/-- The charge at a field of the group reads the deficit of the plaquette. -/
theorem plaqCharge_group (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (χ : ℝ → ℝ) (V : Link4D N → G)
    (p : Plaquette4D N) : plaqCharge φ χ p (fun ℓ ↦ ρ (V ℓ)) =
      χ (trDef φ ρ (plaquetteHolonomy4D V p)) := by
  unfold plaqCharge trDef
  rw [wordFun_plaquette_group hρ]

/-- **(5) `ChargeShape`.** THE SHAPE OF A COST: a smooth function of the deficit, zero up to the
    threshold `t`, nowhere negative, and at most `Q` at the deficits of the group. -/
structure ChargeShape (φ : M →L[ℝ] ℝ) (ρ : G →* M) (χ : ℝ → ℝ) (t Q : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  thr_pos : 0 < t
  zero : ∀ x, x ≤ t → χ x = 0
  nonneg : ∀ x, 0 ≤ χ x
  le : ∀ g, χ (trDef φ ρ g) ≤ Q

/-- **(5) `powerCharge`.** THE CHARGE WITH A FREE POWER OF GROWTH: zero up to the deficit `t`, and
    `(x / t) ^ k` from the deficit `2 t` on. -/
def powerCharge (t : ℝ) (k : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (x / t - 1) * (x / t) ^ k

theorem powerCharge_eq {t : ℝ} (ht : 0 < t) (k : ℕ) {x : ℝ} (hx : 2 * t ≤ x) :
    powerCharge t k x = (x / t) ^ k := by
  have h1 := (le_div_iff₀ ht).2 hx
  unfold powerCharge
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

variable [TopologicalSpace G]

theorem trDef_le (hu : UnitaryHom ρ) (g : G) : trDef φ ρ g ≤ |φ 1| + ‖φ‖ * ‖(1 : M)‖ := by
  have h1 : ‖ρ g‖ ≤ ‖(1 : M)‖ := by
    have h2 := hu.contr g 1
    rwa [mul_one] at h2
  have h3 : -φ (ρ g) ≤ ‖φ‖ * ‖(1 : M)‖ := (neg_le_abs _).trans
    ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg φ)))
  unfold trDef
  linarith [le_abs_self (φ 1)]

/-- **(5) The charge with a power of growth is the shape of a cost.** -/
theorem chargeShape_power (h : TraceNorm φ ρ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ChargeShape φ ρ (powerCharge t k) t (((|φ 1| + ‖φ‖ * ‖(1 : M)‖) / t) ^ k) where
  smooth := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const t).sub contDiff_const)).mul ((contDiff_id.div_const t).pow k)
  thr_pos := ht
  zero x hx := by
    have h1 := (div_le_one ht).2 hx
    unfold powerCharge
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  nonneg x := by
    unfold powerCharge
    by_cases hx : 0 ≤ x
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (pow_nonneg (div_nonneg hx ht.le) k)
    · have h1 := div_nonpos_of_nonpos_of_nonneg (not_le.1 hx).le ht.le
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  le g := by
    have h0 := div_nonneg (h.trDef_nonneg g) ht.le
    unfold powerCharge
    refine (mul_le_of_le_one_left (pow_nonneg h0 k) (Real.smoothTransition.le_one _)).trans ?_
    exact pow_le_pow_left₀ h0 (div_le_div_of_nonneg_right (trDef_le h.unitary g) ht.le) k

/-- **(5) `plaqCost`.** THE COST OF A PLAQUETTE at a field of the group: `lam` times its charge. -/
def plaqCost (φ : M →L[ℝ] ℝ) (ρ : G →* M) (lam : ℝ) (χ : ℝ → ℝ) (p : Plaquette4D N)
    (V : Link4D N → G) : ℝ := lam * plaqCharge φ χ p fun ℓ ↦ ρ (V ℓ)

/-- The cost does not see a gauge change. -/
theorem plaqCost_gauge (h : TraceNorm φ ρ) (lam : ℝ) (χ : ℝ → ℝ) (p : Plaquette4D N)
    (g : Site4D N → G) (V : Link4D N → G) :
    plaqCost φ ρ lam χ p (gaugeTransform4D g V) = plaqCost φ ρ lam χ p V := by
  unfold plaqCost
  rw [plaqCharge_group h.unitary.inv, plaqCharge_group h.unitary.inv,
    plaquetteHolonomy4D_gaugeTransform, h.trDef_conj]

end Charge

section CostLaw

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] {φ : M →L[ℝ] ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
  {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {ρ : G →* M}

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_plaqCost (hu : UnitaryHom ρ) (lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : Plaquette4D N) : Continuous (plaqCost (N := N) φ ρ lam χ p) :=
  continuous_const.mul ((contDiff_plaqCharge (φ := φ) hχ p).continuous.comp
    (continuous_pi fun ℓ ↦ hu.cont.comp (continuous_apply ℓ)))

/-- **(5) The factors of the cost are factors of local costs**: each reads the four links of its
    plaquette and lies between `exp (- lam Q)` and one. -/
theorem localCosts_plaqCost (hu : UnitaryHom ρ) {χ : ℝ → ℝ} {t Q : ℝ}
    (hχ : ChargeShape φ ρ χ t Q) {lam : ℝ} (hlam : 0 ≤ lam) :
    LocalCosts plaqReads (termCosts (plaqCost (N := N) φ ρ lam χ)) (Real.exp (-(lam * Q))) where
  meas p := (Real.continuous_exp.comp (continuous_plaqCost hu lam hχ.smooth p).neg).measurable
  reads p V V' h := by
    have h0 : ∀ i, V (plaqLinkAt p i) = V' (plaqLinkAt p i) := fun i ↦
      h _ (mem_plaqReads.2 ⟨i, rfl⟩)
    have e0 : V (p.1, p.2.1.1) = V' (p.1, p.2.1.1) := h0 0
    have e1 : V (shiftSite4D p.1 p.2.1.1, p.2.1.2) = V' (shiftSite4D p.1 p.2.1.1, p.2.1.2) := h0 1
    have e2 : V (shiftSite4D p.1 p.2.1.2, p.2.1.1) = V' (shiftSite4D p.1 p.2.1.2, p.2.1.1) := h0 2
    have e3 : V (p.1, p.2.1.2) = V' (p.1, p.2.1.2) := h0 3
    have h1 : plaquetteHolonomy4D V p = plaquetteHolonomy4D V' p := by
      change V (p.1, p.2.1.1) * V (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (V (p.1, p.2.1.2))⁻¹ =
        V' (p.1, p.2.1.1) * V' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (V' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (V' (p.1, p.2.1.2))⁻¹
      rw [e0, e1, e2, e3]
    unfold termCosts plaqCost
    rw [plaqCharge_group hu.inv, plaqCharge_group hu.inv, h1]
  le_one p V := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam (hχ.nonneg _)))
  ge p V := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hlam))
    rw [plaqCharge_group hu.inv]
    exact hχ.le _

omit [StarModule ℝ M] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **(5) `Framed.cost_eq_one`.** THE COST IS SILENT AT CLEAN LINKS where the average is framed: a
    plaquette with a link up to the distance `R` whose links are all clean has the factor one. -/
theorem Framed.cost_eq_one (h : TraceNorm φ ρ) {b : Link4D N → M} {y : Site4D N} {R : ℕ}
    {ε r lam t Q : ℝ} {χ : ℝ → ℝ} (hχ : ChargeShape φ ρ χ t Q) (hb : Framed ρ b y (R + 2) ε)
    (hrt : 32 * (r + ‖φ‖ * ε) ≤ t) {p : Plaquette4D N} {V : Link4D N → G}
    (hp : ∃ i ∈ plaqReads p, siteInfDist y i.1 ≤ R)
    (hV : ∀ ℓ ∈ plaqReads p, V ℓ ∉ roughVals φ ρ b r ℓ) :
    termCosts (plaqCost φ ρ lam χ) p V = 1 := by
  obtain ⟨i, hi, hin⟩ := hp
  have h2 : ∀ ℓ ∈ plaqReads p, siteInfDist y ℓ.1 ≤ R + 2 := fun ℓ hℓ ↦ by
    obtain ⟨a, rfl⟩ := mem_plaqReads.1 hi
    obtain ⟨c, rfl⟩ := mem_plaqReads.1 hℓ
    exact (siteInfDist_triangle y (plaqLinkAt p a).1 (plaqLinkAt p c).1).trans
      (Nat.add_le_add hin (siteInfDist_sides_le p a c))
  have h5 := (hb.plaquette_le h p h2 hV).trans hrt
  unfold termCosts plaqCost
  rw [plaqCharge_group h.unitary.inv, hχ.zero _ h5, mul_zero, neg_zero, Real.exp_zero]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The law of the coarse links about the average field `b` with the sharpness `a`. -/
def avgLaws (φ : M →L[ℝ] ℝ) (ρ : G →* M) (a : ℝ) (b : Link4D N → M) (c : Link4D N → ℝ)
    (ℓ : Link4D N) : Measure G :=
  expLaw (probHaar G) fun v ↦ a * linkDev φ ρ (b ℓ) v + c ℓ

omit [StarModule ℝ M] [∀ μ, NeZero (N μ)] [SecondCountableTopology G] in
theorem isProbabilityMeasure_avgLaws (hu : UnitaryHom ρ) (a : ℝ) (b : Link4D N → M)
    (c : Link4D N → ℝ) (ℓ : Link4D N) : IsProbabilityMeasure (avgLaws φ ρ a b c ℓ) := by
  refine isProbabilityMeasure_expLaw
    (((continuous_linkDev hu (b ℓ)).const_mul a).add_const (c ℓ)).measurable
    (C := |a| * (|φ 1| + ‖φ‖ * ‖b ℓ‖) + |c ℓ|) fun v ↦ ?_
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_linkDev_le hu (b ℓ) v) (abs_nonneg a)

/-- **(5) `collarLaw_of_framed`.** THE LAW OF THE COARSE FIELD OF A STEP WITH A COST OF THE ROUGH
    PLAQUETTES IS CLEAN AND RARELY ROUGH IN EVERY COLLAR where the average `b` of a fine field is
    framed about each link, by a gauge function of its own: for every average `b'` that is `b` in
    the collars. At all other links nothing is asked of the two averages. -/
theorem collarLaw_of_framed (h : TraceNorm φ ρ) {κ : Type*} {σ : Finset κ}
    {mid : κ → Finset (Link4D N)} {n : ℕ} {b b' : Link4D N → M} {ε r a lam t Q δ : ℝ}
    {χ : ℝ → ℝ} (hχ : ChargeShape φ ρ χ t Q)
    (hb : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, linkHeight y i ≤ n → Framed ρ b i.1 2 ε)
    (hbb : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, linkHeight y i ≤ n → b' i = b i) (hr : 0 < r)
    (hε : ‖φ‖ * ε ≤ r / 4) (hrt : 40 * r ≤ t) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hδ : Real.exp (-(a * (r / 2))) / ballMass φ ρ (r / 4) ≤ δ ^ 2 / 2) (c : Link4D N → ℝ) :
    CollarLaw plaqReads linkHeight n σ mid (roughVals φ ρ b r) (Real.exp (-(lam * Q))) δ
      (avgLaws φ ρ a b' c) (termCosts (plaqCost φ ρ lam χ)) where
  prob := isProbabilityMeasure_avgLaws h.unitary a b' c
  costs := localCosts_plaqCost h.unitary hχ hlam
  clean s hs y hy p V hp hV := by
    obtain ⟨i, hi, hin⟩ := hp
    exact (hb s hs y hy i hin).cost_eq_one (R := 0) h hχ (by linarith)
      ⟨i, hi, (siteInfDist_self i.1).le⟩ hV
  rare s hs y hy i hi := by
    unfold avgLaws
    rw [hbb s hs y hy i hi]
    exact ((hb s hs y hy i hi).rough_le h hε hr ha
      ((siteInfDist_self i.1).le.trans (Nat.zero_le 2))).trans (ENNReal.ofReal_le_ofReal hδ)

end CostLaw

/-! ### 6. The normaliser of a step with a cost as a free energy -/

section Norm

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- A field of the group as a field of matrices. -/
def matField {N : Fin 4 → ℕ} (ρ : G →* M) (V : Link4D N → G) : Link4D N → M := fun ℓ ↦ ρ (V ℓ)

omit [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
omit P in
theorem continuous_matField {N : Fin 4 → ℕ} (hρ : Continuous ρ) :
    Continuous (matField (N := N) ρ) :=
  continuous_pi fun ℓ ↦ hρ.comp (continuous_apply ℓ)

/-- **(6) `linkPot`.** Minus the logarithm of the density of the coarse link `ℓ`, a function of the
    pair (fine matrix field, coarse matrix field). -/
def linkPot (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc)
    (z : (Link4D Nf → M) × (Link4D Nc → M)) : ℝ :=
  -(linkExponent a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM z) + linkFree a φ ρ ℓ z.1)

/-- **(6) `normPotential`.** THE POTENTIAL OF THE COARSE FIELD of a step with the sharpness `a` and
    with the cost `lam` times the charge `χ` of every plaquette, as a function of the pair (fine
    matrix field, coarse matrix field). -/
def normPotential (a lam : ℝ) (χ : ℝ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (z : (Link4D Nf → M) × (Link4D Nc → M)) : ℝ :=
  ∑ ℓ : Link4D Nc, linkPot a φ ρ ℓ z + ∑ p : Plaquette4D Nc, lam * plaqCharge φ χ p z.2

omit [SecondCountableTopology G] in
theorem contDiff_linkPot (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ (linkPot (Nc := Nc) (Nf := Nf) a φ ρ ℓ) := by
  have c1 : ContDiff ℝ ∞ fun z : (Link4D Nf → M) × (Link4D Nc → M) ↦
      linkFree (Nc := Nc) (Nf := Nf) a φ ρ ℓ z.1 := (contDiff_linkFree hρ a φ ℓ).comp contDiff_fst
  have c2 : ContDiff ℝ ∞ fun z : (Link4D Nf → M) × (Link4D Nc → M) ↦
      linkExponent a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM z) :=
    ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nf ⊕ Link4D Nc) a φ Sum.inl
      (Sum.inr ℓ) ℓ) (contDiff_linkExponent a φ _ _ ℓ) contDiff_join
  exact (c2.add c1).neg

omit P [FiniteDimensional ℝ M] in
/-- The cost as a function of a coarse matrix field is smooth. -/
theorem contDiff_costSum (lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (φ : M →L[ℝ] ℝ) :
    ContDiff ℝ ∞ fun W : Link4D Nc → M ↦ ∑ p : Plaquette4D Nc, lam * plaqCharge φ χ p W :=
  ContDiff.sum fun p _ ↦ contDiff_const.mul (contDiff_plaqCharge hχ p)

omit [SecondCountableTopology G] in
theorem contDiff_normPotential (hρ : Continuous ρ) (a lam : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (φ : M →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (normPotential (Nc := Nc) (Nf := Nf) a lam χ φ ρ) := by
  have c1 : ContDiff ℝ ∞ fun z : (Link4D Nf → M) × (Link4D Nc → M) ↦
      ∑ ℓ : Link4D Nc, linkPot a φ ρ ℓ z := ContDiff.sum fun ℓ _ ↦ contDiff_linkPot hρ a φ ℓ
  exact c1.add ((contDiff_costSum lam hχ φ).comp contDiff_snd)

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [FiniteDimensional ℝ M] [∀ μ, NeZero (Nc μ)]
  [SecondCountableTopology G] in
/-- It is minus the logarithm of the density at the average of the fine field. -/
theorem linkPot_eq (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc) (U : Link4D Nf → M)
    (W : Link4D Nc → M) : linkPot a φ ρ ℓ (U, W) = -linkLog φ ρ (pathMean a U ℓ, W ℓ) := by
  have h1 : linkExponent a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM (U, W)) =
      lpair φ (pathMean a U ℓ) (W ℓ) :=
    linkExponent_eq a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM (U, W))
  unfold linkPot
  rw [h1, linkFree_eq]
  exact congrArg Neg.neg (sub_eq_add_neg _ _).symm

omit [NormedStarGroup M] [FiniteDimensional ℝ M] P in
theorem lpair_smul (φ : M →L[ℝ] ℝ) (a : ℝ) (b x : M) : lpair φ (a • b) x = a * lpair φ b x := by
  unfold lpair
  rw [star_smul, star_trivial, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The part of the potential of a coarse link that does not read the link. -/
def linkShift (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (U : Link4D Nf → M) (ℓ : Link4D Nc) : ℝ :=
  -(a * φ 1) - linkFree a φ ρ ℓ U

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [FiniteDimensional ℝ M] [∀ μ, NeZero (Nc μ)]
  [SecondCountableTopology G] in
/-- At a field of the group it is the sharpness times the deviation from the average, and a number
    that does not read the link. -/
theorem linkPot_dev (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc) (U : Link4D Nf → M)
    (V : Link4D Nc → G) : linkPot a φ ρ ℓ (U, matField ρ V) =
      a * linkDev φ ρ (pathMean 1 U ℓ) (V ℓ) + linkShift a φ ρ U ℓ := by
  have h1 : linkExponent a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM (U, matField ρ V)) =
      lpair φ (pathMean a U ℓ) (ρ (V ℓ)) :=
    linkExponent_eq a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM (U, matField ρ V))
  unfold linkPot linkShift linkDev
  rw [h1, pathMean_eq_smul a U ℓ, lpair_smul]
  ring

omit [SecondCountableTopology G] in
/-- **(6) `splitPotential_norm`.** THE POTENTIAL OF THE COARSE FIELD IS SPLIT: a sum of exponents of
    single links, which hold the fine field, and of the costs of the plaquettes. -/
theorem splitPotential_norm [SecondCountableTopology G] (hu : UnitaryHom ρ) {χ : ℝ → ℝ} {t Q : ℝ}
    (hχ : ChargeShape φ ρ χ t Q) {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    SplitPotential (matField (N := Nc) ρ) (normPotential (Nc := Nc) (Nf := Nf) a lam χ φ ρ)
      (fun U ℓ v ↦ a * linkDev φ ρ (pathMean 1 U ℓ) v + linkShift a φ ρ U ℓ)
      (plaqCost φ ρ lam χ) plaqReads (Real.exp (-(lam * Q))) where
  emb_cont := continuous_matField hu.cont
  smooth := contDiff_normPotential hu.cont a lam hχ.smooth φ
  split U V := by
    unfold normPotential
    rw [sum_congr rfl fun ℓ _ ↦ linkPot_dev a φ ρ ℓ U V]
    rfl
  cont U ℓ := (continuous_const.mul (continuous_linkDev hu _)).add continuous_const
  costs := localCosts_plaqCost hu hχ hlam
  pos := Real.exp_pos _

/-- **(6) `normFree`.** MINUS THE LOGARITHM OF THE NORMALISER of a step with the cost, a function of
    the matrix field of the fine links. -/
def normFree (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a lam : ℝ) (χ : ℝ → ℝ) (φ : M →L[ℝ] ℝ)
    (ρ : G →* M) : (Link4D Nf → M) → ℝ :=
  paramFree (Measure.pi fun _ : Link4D Nc ↦ probHaar G) (matField ρ)
    (normPotential (Nc := Nc) a lam χ φ ρ)

/-- The factor of the cost of a coarse field. -/
def costFactor (φ : M →L[ℝ] ℝ) (ρ : G →* M) (lam : ℝ) (χ : ℝ → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∏ p, termCosts (plaqCost φ ρ lam χ) p V

omit [SecondCountableTopology G] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [FiniteDimensional ℝ M] in
/-- The weight of the potential is the kernel of the step times the factor of the cost. -/
theorem exp_neg_normPotential (a lam : ℝ) (χ : ℝ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (U : Link4D Nf → G) (V : Link4D Nc → G) :
    Real.exp (-normPotential a lam χ φ ρ (matField ρ U, matField ρ V)) =
      kerOf (avgFactor φ ρ (pathMean a)) U V * costFactor φ ρ lam χ V := by
  unfold normPotential costFactor kerOf
  rw [neg_add, Real.exp_add, ← sum_neg_distrib, ← sum_neg_distrib, Real.exp_sum, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun ℓ _ ↦ ?_
  rw [linkPot_eq, neg_neg]
  rfl

/-- **(6) `facMass_eq_exp`.** THE NORMALISER OF THE STEP WITH THE COST IS `exp (- normFree)` at
    every field of the group. -/
theorem facMass_eq_exp (hu : UnitaryHom ρ) (a lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (U : Link4D Nf → G) :
    facMass G (avgFactor φ ρ (pathMean (Nc := Nc) a)) (costFactor φ ρ lam χ) U =
      Real.exp (-normFree Nc a lam χ φ ρ (matField ρ U)) := by
  have hP := contDiff_normPotential (Nc := Nc) (Nf := Nf) hu.cont a lam hχ φ
  have h0 : 0 < ∫ V : Link4D Nc → G,
      Real.exp (-normPotential a lam χ φ ρ (matField ρ U, matField ρ V))
        ∂Measure.pi fun _ : Link4D Nc ↦ probHaar G :=
    potInt_pos _ (bddMeas_param (continuous_matField hu.cont) hP.continuous (matField ρ U))
  change _ = Real.exp (-(-Real.log (∫ V : Link4D Nc → G,
    Real.exp (-normPotential a lam χ φ ρ (matField ρ U, matField ρ V))
      ∂Measure.pi fun _ : Link4D Nc ↦ probHaar G)))
  rw [neg_neg, Real.exp_log h0]
  exact congrArg (fun f : (Link4D Nc → G) → ℝ ↦
    ∫ V, f V ∂Measure.pi fun _ : Link4D Nc ↦ probHaar G)
      (funext fun V ↦ (exp_neg_normPotential a lam χ φ ρ U V).symm)

omit P [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- The density of a coarse link has the integral one. -/
theorem integral_exp_linkLog (hρ : Continuous ρ) (b : M) :
    ∫ v : G, Real.exp (linkLog φ ρ (b, ρ v)) ∂probHaar G = 1 := by
  have h0 : 0 < linkMass φ ρ b := linkMass_pos hρ b
  have h1 : ∀ v : G, Real.exp (linkLog φ ρ (b, ρ v)) =
      Real.exp (lpair φ b (ρ v)) * (linkMass φ ρ b)⁻¹ := fun v ↦ by
    change Real.exp (lpair φ b (ρ v) - Real.log (linkMass φ ρ b)) = _
    rw [Real.exp_sub, Real.exp_log h0, div_eq_mul_inv]
  simp_rw [h1]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ h0.ne'

omit [∀ μ, NeZero (Nf μ)] [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- **(6) WITHOUT A COST THE NORMALISER IS ONE** at every matrix field. -/
theorem normFree_zero (hρ : Continuous ρ) (a : ℝ) (χ : ℝ → ℝ) (φ : M →L[ℝ] ℝ)
    (U : Link4D Nf → M) : normFree Nc a 0 χ φ ρ U = 0 := by
  have h1 : ∀ V : Link4D Nc → G, Real.exp (-normPotential a 0 χ φ ρ (U, matField ρ V)) =
      ∏ ℓ, Real.exp (linkLog φ ρ (pathMean a U ℓ, ρ (V ℓ))) := fun V ↦ by
    unfold normPotential
    simp only [zero_mul, sum_const_zero, add_zero]
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun ℓ _ ↦ ?_
    rw [linkPot_eq, neg_neg]
    rfl
  change -Real.log (∫ V : Link4D Nc → G, Real.exp (-normPotential a 0 χ φ ρ (U, matField ρ V))
    ∂Measure.pi fun _ : Link4D Nc ↦ probHaar G) = 0
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod
    (fun (ℓ : Link4D Nc) (v : G) ↦ Real.exp (linkLog φ ρ (pathMean a U ℓ, ρ v))),
    prod_congr rfl fun ℓ _ ↦ integral_exp_linkLog hρ (pathMean a U ℓ), prod_const_one,
    Real.log_one, neg_zero]

end Norm

/-! ### 7. What the derivatives of the potential in the fine field read, and their sizes -/

section Relation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {F : A → ℝ}
  {r : A → A → Prop}

/-- **(7) The derivatives along right moves read what the function reads**: `r` a relation that
    right multiplications keep, and `F` a function with equal values at related fields. -/
theorem rightDers_congr_rel (hF : ContDiff ℝ ∞ F) (hr : ∀ W W' Y, r W W' → r (W * Y) (W' * Y))
    (h : ∀ W W', r W W' → F W = F W') (l : List A) :
    ∀ W W', r W W' → rightDers l F W = rightDers l F W' := by
  induction l with
  | nil => exact h
  | cons X l ih =>
    intro W W' hW
    have h1 := hasDerivAt_rightMove (contDiff_rightDers hF l) W X 0
    have h2 := hasDerivAt_rightMove (contDiff_rightDers hF l) W' X 0
    have h3 : (fun s : ℝ ↦ rightDers l F (W * NormedSpace.exp (s • X))) =
        fun s ↦ rightDers l F (W' * NormedSpace.exp (s • X)) :=
      funext fun s ↦ ih _ _ (hr W W' _ hW)
    rw [h3] at h1
    have h4 := h1.unique h2
    rwa [zero_smul, NormedSpace.exp_zero, mul_one, mul_one] at h4

omit [CompleteSpace A] in
/-- The derivative along a move that does not change what the function reads is zero. -/
theorem rightDer_eq_zero_of_rel (hF : ContDiff ℝ ∞ F) (h : ∀ W W', r W W' → F W = F W') {X : A}
    (hX : ∀ (s : ℝ) W, r (W + s • (W * X)) W) : rightDer X F = fun _ ↦ 0 := by
  funext W
  have h1 : HasDerivAt (fun s : ℝ ↦ W + s • (W * X)) (W * X) 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (W * X)).const_add W
    rwa [one_smul] at h2
  have h2 := (hasFDerivAt_of_smooth hF (W + (0 : ℝ) • (W * X))).comp_hasDerivAt (0 : ℝ) h1
  have h3 : (F ∘ fun s : ℝ ↦ W + s • (W * X)) = fun _ ↦ F W := funext fun s ↦ h _ _ (hX s W)
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) (F W))
  rw [zero_smul, add_zero] at h4
  exact h4

/-- **(7) A list of moves with one that does not change what the function reads** gives zero. -/
theorem rightDers_eq_zero_of_rel (hF : ContDiff ℝ ∞ F)
    (hr : ∀ W W' Y, r W W' → r (W * Y) (W' * Y)) (h : ∀ W W', r W W' → F W = F W') {l : List A}
    (hl : ∃ X ∈ l, ∀ (s : ℝ) W, r (W + s • (W * X)) W) : rightDers l F = fun _ ↦ 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, _⟩ := hl
    exact absurd hX List.not_mem_nil
  | cons Y l ih =>
    rw [rightDers_cons]
    obtain ⟨X, hX, hX1⟩ := hl
    rcases List.mem_cons.1 hX with rfl | hX2
    · exact rightDer_eq_zero_of_rel (contDiff_rightDers hF l) (rightDers_congr_rel hF hr h l) hX1
    · rw [ih ⟨X, hX2, hX1⟩]
      exact funext fun W ↦ linDer_zero_fun _ W

end Relation

section Readers

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- The coarse link `ℓ` reads the fine link `e`: one of its paths runs over it. -/
def ReadsLink (ℓ : Link4D Nc) (e : Link4D Nf) : Prop :=
  ∃ t ∈ pathTerms ℓ.2, ∃ s ∈ PathAverage.path (Nf := Nf) ℓ t, s.1 = e

open Classical in
/-- **(7) `readers`.** The coarse links whose average reads a fine link. -/
def readers (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (e : Link4D Nf) : Finset (Link4D Nc) :=
  univ.filter fun ℓ ↦ ReadsLink ℓ e

omit [∀ μ, NeZero (Nf μ)] in
open Classical in
theorem mem_readers {ℓ : Link4D Nc} {e : Link4D Nf} : ℓ ∈ readers Nc e ↔ ReadsLink ℓ e := by
  unfold readers
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- The readers of a fine link lie within two steps of its block. -/
theorem readers_near (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ℓ : Link4D Nc} {e : Link4D Nf}
    (h : ℓ ∈ readers Nc e) : siteInfDist (fineBlock4D hNf e.1) ℓ.1 ≤ 2 := by
  obtain ⟨t, ht, s, hs, rfl⟩ := mem_readers.1 h
  exact (mem_filter.1 (block_mem_nearBlocks hNf ℓ ht hs)).2

theorem card_readers_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    (readers Nc e).card ≤ 2500 := by
  refine (card_le_card fun ℓ hℓ ↦ mem_filter.2 ⟨mem_univ ℓ, readers_near hNf hℓ⟩).trans
    ((card_links_near (fineBlock4D hNf e.1) 2).trans (by norm_num))

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M] in
omit P in
/-- The value of a path reads the links of the path. -/
theorem fieldWordVal_pathLetters_congr {U U' : Link4D Nf → M} {p : LinkPath Nf}
    (h : ∀ s ∈ p, U s.1 = U' s.1) :
    fieldWordVal U (pathLetters id p) = fieldWordVal U' (pathLetters id p) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    have h1 := h s List.mem_cons_self
    have h2 := ih fun s' hs' ↦ h s' (List.mem_cons_of_mem s hs')
    obtain ⟨e, b⟩ := s
    cases b with
    | false =>
      change U e * fieldWordVal U (pathLetters id p) = U' e * fieldWordVal U' (pathLetters id p)
      rw [h2, show U e = U' e from h1]
    | true =>
      change star (U e) * fieldWordVal U (pathLetters id p) =
        star (U' e) * fieldWordVal U' (pathLetters id p)
      rw [h2, show U e = U' e from h1]

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] in
/-- **(7) The average at a coarse link reads the fine links of its paths.** -/
theorem pathMean_congr (a : ℝ) {U U' : Link4D Nf → M} {ℓ : Link4D Nc}
    (h : ∀ e, ReadsLink ℓ e → U e = U' e) : pathMean a U ℓ = pathMean a U' ℓ := by
  unfold pathMean
  refine sum_congr rfl fun t ht ↦ ?_
  congr 1
  exact fieldWordVal_pathLetters_congr fun s hs ↦ h s.1 ⟨t, ht, s, hs, rfl⟩

/-- What the potential of a coarse link reads: the fine links of its paths and the link itself. -/
def SameAt (ℓ : Link4D Nc) (z z' : (Link4D Nf → M) × (Link4D Nc → M)) : Prop :=
  (∀ e, ReadsLink ℓ e → z.1 e = z'.1 e) ∧ z.2 ℓ = z'.2 ℓ

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [FiniteDimensional ℝ M] [∀ μ, NeZero (Nc μ)]
  [SecondCountableTopology G] in
theorem linkPot_congr (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc)
    (z z' : (Link4D Nf → M) × (Link4D Nc → M)) (h : SameAt ℓ z z') :
    linkPot a φ ρ ℓ z = linkPot a φ ρ ℓ z' := by
  have e1 : linkPot a φ ρ ℓ (z.1, z.2) = linkPot a φ ρ ℓ (z'.1, z'.2) := by
    rw [linkPot_eq, linkPot_eq, pathMean_congr a h.1, h.2]
  exact e1

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem sameAt_mul (ℓ : Link4D Nc) (z z' Y : (Link4D Nf → M) × (Link4D Nc → M))
    (h : SameAt ℓ z z') : SameAt ℓ (z * Y) (z' * Y) :=
  ⟨fun e he ↦ congrArg (· * Y.1 e) (h.1 e he), congrArg (· * Y.2 ℓ) h.2⟩

/-- The direction of the fine field alone. -/
def fineDir (Nc : Fin 4 → ℕ) (X : Link4D Nf → M) : (Link4D Nf → M) × (Link4D Nc → M) := (X, 0)

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem sameAt_fineDir {ℓ : Link4D Nc} {e : Link4D Nf} (h : ¬ ReadsLink ℓ e) (x : M) (s : ℝ)
    (z : (Link4D Nf → M) × (Link4D Nc → M)) :
    SameAt ℓ (z + s • (z * fineDir Nc (atLink e x))) z := by
  refine ⟨fun e' he' ↦ ?_, ?_⟩
  · have h1 : e' ≠ e := fun h2 ↦ h (h2 ▸ he')
    change z.1 e' + s • (z.1 e' * atLink e x e') = z.1 e'
    rw [atLink_ne h1, mul_zero, smul_zero, add_zero]
  · change z.2 ℓ + s • (z.2 ℓ * 0) = z.2 ℓ
    rw [mul_zero, smul_zero, add_zero]

/-- **(7) `normScore`.** THE DERIVATIVES OF THE POTENTIAL ALONG MOVES OF THE FINE FIELD, as
    functions of the coarse field of the group. -/
def normScore (a lam : ℝ) (χ : ℝ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (l : List (Link4D Nf → M))
    (U : Link4D Nf → M) (V : Link4D Nc → G) : ℝ :=
  rightDers (l.map (fineDir Nc)) (normPotential a lam χ φ ρ) (U, matField ρ V)

omit [SecondCountableTopology G] in
/-- **(7) `rightDers_normPotential`.** Along at least one move of the fine field the potential has
    the derivatives of the potentials of the coarse links alone: the cost does not read the fine
    field. -/
theorem rightDers_normPotential (hρ : Continuous ρ) (a lam : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (φ : M →L[ℝ] ℝ) (X : Link4D Nf → M) (l : List (Link4D Nf → M))
    (z : (Link4D Nf → M) × (Link4D Nc → M)) :
    rightDers ((X :: l).map (fineDir Nc)) (normPotential a lam χ φ ρ) z =
      ∑ ℓ : Link4D Nc, rightDers ((X :: l).map (fineDir Nc)) (linkPot a φ ρ ℓ) z := by
  have c1 : ContDiff ℝ ∞ fun z : (Link4D Nf → M) × (Link4D Nc → M) ↦
      ∑ ℓ : Link4D Nc, linkPot a φ ρ ℓ z := ContDiff.sum fun ℓ _ ↦ contDiff_linkPot hρ a φ ℓ
  have c2 := contDiff_costSum (Nc := Nc) lam hχ φ
  have h1 := congrFun (rightDers_add_fun c1 (c2.comp contDiff_snd)
    ((X :: l).map (fineDir Nc))) z
  have h2 := congrFun (rightDers_comp_hom c2
    (ContinuousLinearMap.snd ℝ (Link4D Nf → M) (Link4D Nc → M)) (fun _ _ ↦ rfl)
      ((X :: l).map (fineDir Nc))) z
  have h3 : rightDers (((X :: l).map (fineDir Nc)).map
      (ContinuousLinearMap.snd ℝ (Link4D Nf → M) (Link4D Nc → M)))
        (fun W : Link4D Nc → M ↦ ∑ p : Plaquette4D Nc, lam * plaqCharge φ χ p W) z.2 = 0 :=
    rightDer_zero_dir _ _
  have h4 := congrFun (rightDers_sum_fun univ (fun ℓ : Link4D Nc ↦ contDiff_linkPot hρ a φ ℓ)
    ((X :: l).map (fineDir Nc))) z
  refine h1.trans ?_
  refine (congrArg₂ (· + ·) h4 (h2.trans h3)).trans ?_
  exact add_zero _

omit [SecondCountableTopology G] in
/-- **(7) Only the common readers of the moved links are in the sum.** -/
theorem normScore_eq_sum (hρ : Continuous ρ) (a lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (φ : M →L[ℝ] ℝ) (e : Link4D Nf) (x : M) (l : List (Link4D Nf → M)) (U : Link4D Nf → M)
    (V : Link4D Nc → G) : normScore a lam χ φ ρ (atLink e x :: l) U V = ∑ ℓ ∈ readers Nc e,
      rightDers ((atLink e x :: l).map (fineDir Nc)) (linkPot a φ ρ ℓ) (U, matField ρ V) := by
  unfold normScore
  rw [rightDers_normPotential hρ a lam hχ]
  refine (sum_subset (subset_univ _) fun ℓ _ hℓ ↦ ?_).symm
  have h1 : ¬ ReadsLink ℓ e := fun h ↦ hℓ (mem_readers.2 h)
  rw [List.map_cons, rightDers_eq_zero_of_rel (contDiff_linkPot hρ a φ ℓ) (sameAt_mul ℓ)
    (linkPot_congr a φ ρ ℓ) ⟨fineDir Nc (atLink e x), List.mem_cons_self,
      fun s z ↦ sameAt_fineDir h1 x s z⟩]

omit [SecondCountableTopology G] in
/-- **(7) `normScore_congr`.** THE DERIVATIVES READ THE READERS OF THE FIRST MOVED LINK and the fine
    links that these read. -/
theorem normScore_congr (hρ : Continuous ρ) (a lam lam' : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (φ : M →L[ℝ] ℝ) (e : Link4D Nf) (x : M) (l : List (Link4D Nf → M)) {U U' : Link4D Nf → M}
    {V V' : Link4D Nc → G}
    (hU : ∀ ℓ ∈ readers Nc e, ∀ e', ReadsLink ℓ e' → U e' = U' e')
    (hV : ∀ ℓ ∈ readers Nc e, V ℓ = V' ℓ) :
    normScore a lam χ φ ρ (atLink e x :: l) U V =
      normScore a lam' χ φ ρ (atLink e x :: l) U' V' := by
  rw [normScore_eq_sum hρ a lam hχ, normScore_eq_sum hρ a lam' hχ]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  exact rightDers_congr_rel (contDiff_linkPot hρ a φ ℓ) (sameAt_mul ℓ) (linkPot_congr a φ ρ ℓ) _
    _ _ ⟨hU ℓ hℓ, congrArg ρ (hV ℓ hℓ)⟩

omit [SecondCountableTopology G] in
/-- **(7) Two moved links without a common reader give zero.** -/
theorem normScore_eq_zero (hρ : Continuous ρ) (a lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (φ : M →L[ℝ] ℝ) {e e' : Link4D Nf}
    (h : Disjoint (readers Nc e) (readers Nc e')) (x x' : M) {l : List (Link4D Nf → M)}
    (hl : atLink e' x' ∈ l) (U : Link4D Nf → M) (V : Link4D Nc → G) :
    normScore a lam χ φ ρ (atLink e x :: l) U V = 0 := by
  rw [normScore_eq_sum hρ a lam hχ]
  refine sum_eq_zero fun ℓ hℓ ↦ ?_
  have h1 : ¬ ReadsLink ℓ e' := fun h2 ↦ Finset.disjoint_left.1 h hℓ (mem_readers.2 h2)
  rw [rightDers_eq_zero_of_rel (contDiff_linkPot hρ a φ ℓ) (sameAt_mul ℓ)
    (linkPot_congr a φ ρ ℓ) ⟨fineDir Nc (atLink e' x'),
      List.mem_map_of_mem (List.mem_cons_of_mem _ hl), fun s z ↦ sameAt_fineDir h1 x' s z⟩]

end Readers

/-! ### 8. The sizes of the derivatives of the potential in the fine field -/

section Sizes

theorem rightDers_neg_fun {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) (l : List A) :
    rightDers l (fun W ↦ -F W) = fun W ↦ -rightDers l F W := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext W
    rw [rightDers_cons, ih]
    have h : HasFDerivAt (fun V ↦ -rightDers l F V) (-fderiv ℝ (rightDers l F) W) W :=
      (hasFDerivAt_of_smooth (contDiff_rightDers hF l) W).neg
    change fderiv ℝ (fun V ↦ -rightDers l F V) W (W * X) =
      -(fderiv ℝ (rightDers l F) W (W * X))
    rw [h.fderiv]
    rfl

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- The size of the exponent of a coarse link. -/
def exponentSize (a : ℝ) (φ : M →L[ℝ] ℝ) : ℝ := ‖φ‖ * ‖(1 : M)‖ * |a|

/-- **(8) `kernelSize`.** The factor that one derivative in the fine field costs. -/
def kernelSize (a : ℝ) (φ : M →L[ℝ] ℝ) : ℝ := 10 * (1 + exponentSize a φ)

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] P in
theorem exponentSize_nonneg (a : ℝ) (φ : M →L[ℝ] ℝ) : 0 ≤ exponentSize a φ :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg a)

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [FiniteDimensional ℝ M] in
/-- **(8) The derivatives of the exponent of a coarse link along moves of the fine field**, at every
    order: the product of ten times the sizes of the moves. -/
theorem abs_rightDers_linkExponent_sizes {J E : Type*} [Fintype J] (a : ℝ) (φ : M →L[ℝ] ℝ)
    (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) (f : E → J → M) (s : E → ℝ) (l : List E)
    (h : ∀ X ∈ l, (∀ e, ‖f X (j e)‖ ≤ s X) ∧ f X i = 0) {W : J → M} (hW : ContractiveField W) :
    |rightDers (l.map f) (linkExponent a φ j i ℓ) W| ≤
      exponentSize a φ * (l.map fun X ↦ 10 * s X).prod := by
  refine (abs_rightDers_linkExponent_le a φ j i ℓ _ hW).trans ?_
  have h1 : ∀ t : PathTerm,
      ((l.map f).map fun X ↦ wordCount X (pathWord j ℓ t) + ‖X i‖).prod ≤
        (l.map fun X ↦ 10 * s X).prod := fun t ↦ by
    rw [List.map_map]
    refine List.prod_map_le_prod_map₀ _ _
      (fun X _ ↦ add_nonneg (wordCount_nonneg _ _) (norm_nonneg _)) fun X hX ↦ ?_
    change wordCount (f X) (pathWord j ℓ t) + ‖f X i‖ ≤ _
    rw [(h X hX).2, norm_zero, add_zero]
    exact wordCount_pathWord_le (f X) j (h X hX).1 ℓ t
  calc ‖φ‖ * ‖(1 : M)‖ * ∑ t ∈ pathTerms ℓ.2, |a * pathWeight t| *
        ((l.map f).map fun X ↦ wordCount X (pathWord j ℓ t) + ‖X i‖).prod
      ≤ ‖φ‖ * ‖(1 : M)‖ * ∑ t ∈ pathTerms ℓ.2, |a * pathWeight t| *
          (l.map fun X ↦ 10 * s X).prod :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (h1 t) (abs_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = exponentSize a φ * (l.map fun X ↦ 10 * s X).prod := by
        rw [← sum_mul, sum_abs_weight]
        unfold exponentSize
        ring

omit [NormedAlgebra ℝ M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
omit P in
theorem contractive_hom (hu : UnitaryHom ρ) (g : G) (x : M) :
    ‖ρ g * x‖ ≤ ‖x‖ ∧ ‖star (ρ g) * x‖ ≤ ‖x‖ :=
  ⟨hu.contr g x, by
    rw [← hu.inv]
    exact hu.contr _ x⟩

omit [∀ μ, NeZero (Nc μ)] in
/-- **(8) The derivatives of the free energy of one coarse link** along up to three moves of the
    fine field. -/
theorem abs_rightDers_linkFree_le (hu : UnitaryHom ρ) (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc)
    (U : Link4D Nf → G) {X₁ X₂ X₃ : Link4D Nf → M} {s₁ s₂ s₃ : ℝ} (h₁ : ∀ e, ‖X₁ e‖ ≤ s₁)
    (h₂ : ∀ e, ‖X₂ e‖ ≤ s₂) (h₃ : ∀ e, ‖X₃ e‖ ≤ s₃) :
    |rightDers [X₁] (linkFree a φ ρ ℓ) (matField ρ U)| ≤ kernelSize a φ * s₁ ∧
      |rightDers [X₂, X₁] (linkFree a φ ρ ℓ) (matField ρ U)| ≤
        kernelSize a φ * s₂ * (kernelSize a φ * s₁) ∧
      |rightDers [X₃, X₂, X₁] (linkFree a φ ρ ℓ) (matField ρ U)| ≤
        4 * (kernelSize a φ * s₃ * (kernelSize a φ * s₂ * (kernelSize a φ * s₁))) := by
  set c := exponentSize a φ with hc
  have hc0 : 0 ≤ c := exponentSize_nonneg a φ
  have hK : kernelSize a φ = 10 * (1 + c) := rfl
  have e0 : Link4D Nf := (fun _ ↦ 0, 0)
  have k₁ : 0 ≤ s₁ := (norm_nonneg _).trans (h₁ e0)
  have k₂ : 0 ≤ s₂ := (norm_nonneg _).trans (h₂ e0)
  have k₃ : 0 ≤ s₃ := (norm_nonneg _).trans (h₃ e0)
  have hE := contDiff_linkExponent (J := Link4D Nf ⊕ Unit) (Nf := Nf) a φ Sum.inl (Sum.inr ()) ℓ
  have hP : ContDiff ℝ ∞ fun p : (Link4D Nf → M) × M ↦
      -linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM p) := (contDiff_linkExponent_end a φ ℓ).neg
  have key : ∀ l : List ((Link4D Nf → M) × ℝ), (∀ p ∈ l, ∀ e, ‖p.1 e‖ ≤ p.2) → ∀ ξ : G,
      |rightDers (l.map fun p ↦ (p.1, (0 : M))) (fun p : (Link4D Nf → M) × M ↦
        -linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM p)) (matField ρ U, ρ ξ)| ≤
          c * (l.map fun p ↦ 10 * p.2).prod := by
    intro l hl ξ
    have g1 := congrFun (rightDers_neg_fun (contDiff_linkExponent_end (Nf := Nf) a φ ℓ)
      (l.map fun p ↦ (p.1, (0 : M)))) (matField ρ U, ρ ξ)
    have g2 := congrFun (rightDers_comp_hom hE endCLM (fun x y ↦ by
      funext k
      cases k <;> rfl) (l.map fun p ↦ (p.1, (0 : M)))) (matField ρ U, ρ ξ)
    rw [g1, abs_neg, g2, List.map_map]
    refine abs_rightDers_linkExponent_sizes a φ Sum.inl (Sum.inr ()) ℓ
      (fun p : (Link4D Nf → M) × ℝ ↦ endCLM (p.1, (0 : M))) (fun p ↦ p.2) l
        (fun p hp ↦ ⟨fun e ↦ hl p hp e, rfl⟩) ?_
    rintro (e | _) x
    · exact contractive_hom hu (U e) x
    · exact contractive_hom hu ξ x
  have m₁ : ∀ p ∈ [(X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_singleton.2 h₁
  have m₂ : ∀ p ∈ [(X₂, s₂)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_singleton.2 h₂
  have m₃ : ∀ p ∈ [(X₃, s₃)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_singleton.2 h₃
  have m₂₁ : ∀ p ∈ [(X₂, s₂), (X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_cons.2 ⟨h₂, m₁⟩
  have m₃₁ : ∀ p ∈ [(X₃, s₃), (X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_cons.2 ⟨h₃, m₁⟩
  have m₃₂ : ∀ p ∈ [(X₃, s₃), (X₂, s₂)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_cons.2 ⟨h₃, m₂⟩
  have m₃₂₁ : ∀ p ∈ [(X₃, s₃), (X₂, s₂), (X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 :=
    List.forall_mem_cons.2 ⟨h₃, m₂₁⟩
  have one : ∀ s : ℝ, 0 ≤ s → 0 ≤ c * (10 * s * 1) := fun s hs ↦ by positivity
  have two : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → 0 ≤ c * (10 * s * (10 * s' * 1)) :=
    fun s s' hs hs' ↦ by positivity
  obtain ⟨r1, r2, r3⟩ := abs_rightDers_paramFree_le (probHaar G) hu.cont hP (matField ρ U) X₁ X₂ X₃
    (one s₁ k₁) (one s₂ k₂) (one s₃ k₃) (two s₂ s₁ k₂ k₁) (two s₃ s₁ k₃ k₁) (two s₃ s₂ k₃ k₂)
    (key _ m₁) (key _ m₂) (key _ m₃) (key _ m₂₁) (key _ m₃₁) (key _ m₃₂) (key _ m₃₂₁)
  have t2 : 0 ≤ s₁ * s₂ := mul_nonneg k₁ k₂
  have t3 : 0 ≤ s₁ * s₂ * s₃ := mul_nonneg t2 k₃
  have n3 : (List.map (fun p : (Link4D Nf → M) × ℝ ↦ 10 * p.2)
      [(X₃, s₃), (X₂, s₂), (X₁, s₁)]).prod = 10 * s₃ * (10 * s₂ * (10 * s₁ * 1)) := rfl
  rw [n3] at r3
  refine ⟨r1.trans ?_, r2.trans ?_, r3.trans ?_⟩
  · rw [hK]
    nlinarith [k₁]
  · rw [hK]
    nlinarith [t2, mul_nonneg hc0 t2]
  · rw [hK]
    nlinarith [t3, mul_nonneg hc0 t3, mul_nonneg (mul_nonneg hc0 hc0) t3]

/-- **(8) The derivatives of the potential of a coarse link** along up to three moves of the fine
    field. -/
theorem abs_rightDers_linkPot_le (hu : UnitaryHom ρ) (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc)
    (U : Link4D Nf → G) (V : Link4D Nc → G) {X₁ X₂ X₃ : Link4D Nf → M} {s₁ s₂ s₃ : ℝ}
    (h₁ : ∀ e, ‖X₁ e‖ ≤ s₁) (h₂ : ∀ e, ‖X₂ e‖ ≤ s₂) (h₃ : ∀ e, ‖X₃ e‖ ≤ s₃) :
    |rightDers [fineDir Nc X₁] (linkPot a φ ρ ℓ) (matField ρ U, matField ρ V)| ≤
        5 * (kernelSize a φ * s₁) ∧
      |rightDers [fineDir Nc X₂, fineDir Nc X₁] (linkPot a φ ρ ℓ) (matField ρ U, matField ρ V)| ≤
        5 * (kernelSize a φ * s₂ * (kernelSize a φ * s₁)) ∧
      |rightDers [fineDir Nc X₃, fineDir Nc X₂, fineDir Nc X₁] (linkPot a φ ρ ℓ)
          (matField ρ U, matField ρ V)| ≤
        5 * (kernelSize a φ * s₃ * (kernelSize a φ * s₂ * (kernelSize a φ * s₁))) := by
  set c := exponentSize a φ with hc
  have hc0 : 0 ≤ c := exponentSize_nonneg a φ
  have hK : kernelSize a φ = 10 * (1 + c) := rfl
  have e0 : Link4D Nf := (fun _ ↦ 0, 0)
  have k₁ : 0 ≤ s₁ := (norm_nonneg _).trans (h₁ e0)
  have k₂ : 0 ≤ s₂ := (norm_nonneg _).trans (h₂ e0)
  have k₃ : 0 ≤ s₃ := (norm_nonneg _).trans (h₃ e0)
  have hE := contDiff_linkExponent (J := Link4D Nf ⊕ Link4D Nc) (Nf := Nf) a φ Sum.inl (Sum.inr ℓ) ℓ
  have c1 : ContDiff ℝ ∞ fun z : (Link4D Nf → M) × (Link4D Nc → M) ↦
      linkFree (Nc := Nc) (Nf := Nf) a φ ρ ℓ z.1 :=
    (contDiff_linkFree hu.cont a φ ℓ).comp contDiff_fst
  have c2 : ContDiff ℝ ∞ fun z : (Link4D Nf → M) × (Link4D Nc → M) ↦
      linkExponent a φ Sum.inl (Sum.inr ℓ) ℓ (joinCLM z) :=
    ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nf ⊕ Link4D Nc) a φ Sum.inl
      (Sum.inr ℓ) ℓ) hE contDiff_join
  have hW : ContractiveField (joinCLM (matField ρ U, matField ρ V)) := by
    rintro (e | e) x
    · exact contractive_hom hu (U e) x
    · exact contractive_hom hu (V e) x
  have key : ∀ l : List ((Link4D Nf → M) × ℝ), (∀ p ∈ l, ∀ e, ‖p.1 e‖ ≤ p.2) → ∀ {b : ℝ},
      |rightDers (l.map fun p ↦ p.1) (linkFree a φ ρ ℓ) (matField ρ U)| ≤ b →
        |rightDers (l.map fun p ↦ fineDir Nc p.1) (linkPot a φ ρ ℓ)
          (matField ρ U, matField ρ V)| ≤ c * (l.map fun p ↦ 10 * p.2).prod + b := by
    intro l hl b hb
    have g1 := congrFun (rightDers_neg_fun (c2.add c1) (l.map fun p ↦ fineDir Nc p.1))
      (matField ρ U, matField ρ V)
    have g2 := congrFun (rightDers_add_fun c2 c1 (l.map fun p ↦ fineDir Nc p.1))
      (matField ρ U, matField ρ V)
    have g3 := congrFun (rightDers_comp_hom hE joinCLM joinCLM_mul
      (l.map fun p ↦ fineDir Nc p.1)) (matField ρ U, matField ρ V)
    have g4 := congrFun (rightDers_comp_hom (contDiff_linkFree (Nf := Nf) hu.cont a φ ℓ)
      (ContinuousLinearMap.fst ℝ (Link4D Nf → M) (Link4D Nc → M)) (fun _ _ ↦ rfl)
        (l.map fun p ↦ fineDir Nc p.1)) (matField ρ U, matField ρ V)
    have g5 := abs_rightDers_linkExponent_sizes a φ Sum.inl (Sum.inr ℓ) ℓ
      (fun p : (Link4D Nf → M) × ℝ ↦ joinCLM (fineDir Nc p.1)) (fun p ↦ p.2) l
        (fun p hp ↦ ⟨fun e ↦ hl p hp e, rfl⟩) hW
    rw [List.map_map] at g3 g4
    refine (le_of_eq (congrArg abs (g1.trans (congrArg Neg.neg (g2.trans
      (congrArg₂ (· + ·) g3 g4)))))).trans ?_
    rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add g5 hb)
  have m₁ : ∀ p ∈ [(X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_singleton.2 h₁
  have m₂₁ : ∀ p ∈ [(X₂, s₂), (X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 := List.forall_mem_cons.2 ⟨h₂, m₁⟩
  have m₃₂₁ : ∀ p ∈ [(X₃, s₃), (X₂, s₂), (X₁, s₁)], ∀ e, ‖p.1 e‖ ≤ p.2 :=
    List.forall_mem_cons.2 ⟨h₃, m₂₁⟩
  obtain ⟨f1, f2, f3⟩ := abs_rightDers_linkFree_le hu a φ ℓ U h₁ h₂ h₃
  have t2 : 0 ≤ s₁ * s₂ := mul_nonneg k₁ k₂
  have t3 : 0 ≤ s₁ * s₂ * s₃ := mul_nonneg t2 k₃
  have n1 : (List.map (fun p : (Link4D Nf → M) × ℝ ↦ 10 * p.2) [(X₁, s₁)]).prod =
      10 * s₁ * 1 := rfl
  have n2 : (List.map (fun p : (Link4D Nf → M) × ℝ ↦ 10 * p.2) [(X₂, s₂), (X₁, s₁)]).prod =
      10 * s₂ * (10 * s₁ * 1) := rfl
  have n3 : (List.map (fun p : (Link4D Nf → M) × ℝ ↦ 10 * p.2)
      [(X₃, s₃), (X₂, s₂), (X₁, s₁)]).prod = 10 * s₃ * (10 * s₂ * (10 * s₁ * 1)) := rfl
  have r1 := key _ m₁ f1
  have r2 := key _ m₂₁ f2
  have r3 := key _ m₃₂₁ f3
  rw [n1] at r1
  rw [n2] at r2
  rw [n3] at r3
  refine ⟨r1.trans ?_, r2.trans ?_, r3.trans ?_⟩
  · rw [hK]
    nlinarith [k₁, mul_nonneg hc0 k₁]
  · rw [hK]
    nlinarith [t2, mul_nonneg hc0 t2, mul_nonneg (mul_nonneg hc0 hc0) t2]
  · rw [hK]
    nlinarith [t3, mul_nonneg hc0 t3, mul_nonneg (mul_nonneg hc0 hc0) t3,
      mul_nonneg (mul_nonneg (mul_nonneg hc0 hc0) hc0) t3]

omit [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] in
omit P in
theorem norm_atLink_le (e : Link4D Nf) (x : M) (e' : Link4D Nf) : ‖atLink e x e'‖ ≤ ‖x‖ := by
  by_cases h : e' = e
  · rw [h, atLink_same]
  · rw [atLink_ne h, norm_zero]
    exact norm_nonneg x

/-- **(8) `abs_normScore_le`.** THE SCORES OF UP TO THREE MOVED FINE LINKS are at most `12500` times
    the product of the sizes of the moves, each times the size of the kernel. -/
theorem abs_normScore_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ) (a lam : ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (φ : M →L[ℝ] ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G)
    (e₁ e₂ e₃ : Link4D Nf) (x₁ x₂ x₃ : M) :
    |normScore a lam χ φ ρ [atLink e₁ x₁] (matField ρ U) V| ≤
        12500 * (kernelSize a φ * ‖x₁‖) ∧
      |normScore a lam χ φ ρ [atLink e₂ x₂, atLink e₁ x₁] (matField ρ U) V| ≤
        12500 * (kernelSize a φ * ‖x₂‖ * (kernelSize a φ * ‖x₁‖)) ∧
      |normScore a lam χ φ ρ [atLink e₃ x₃, atLink e₂ x₂, atLink e₁ x₁] (matField ρ U) V| ≤
        12500 * (kernelSize a φ * ‖x₃‖ * (kernelSize a φ * ‖x₂‖ * (kernelSize a φ * ‖x₁‖))) := by
  have hK : 0 ≤ kernelSize a φ :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
  have p : ∀ x : M, 0 ≤ kernelSize a φ * ‖x‖ := fun x ↦ mul_nonneg hK (norm_nonneg x)
  have h := fun ℓ : Link4D Nc ↦ abs_rightDers_linkPot_le hu a φ ℓ U V
    (norm_atLink_le e₁ x₁) (norm_atLink_le e₂ x₂) (norm_atLink_le e₃ x₃)
  have key : ∀ (e : Link4D Nf) (f : Link4D Nc → ℝ) {B : ℝ}, 0 ≤ B → (∀ ℓ, |f ℓ| ≤ 5 * B) →
      |∑ ℓ ∈ readers Nc e, f ℓ| ≤ 12500 * B := fun e f B hB hf ↦ by
    have hc : ((readers Nc e).card : ℝ) ≤ 2500 := by exact_mod_cast card_readers_le hNf e
    calc |∑ ℓ ∈ readers Nc e, f ℓ| ≤ ∑ ℓ ∈ readers Nc e, |f ℓ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ readers Nc e, 5 * B := sum_le_sum fun ℓ _ ↦ hf ℓ
      _ = (readers Nc e).card * (5 * B) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2500 * (5 * B) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 12500 * B := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [normScore_eq_sum hu.cont a lam hχ]
    exact key e₁ _ (p x₁) fun ℓ ↦ (h ℓ).1
  · rw [normScore_eq_sum hu.cont a lam hχ]
    exact key e₂ _ (mul_nonneg (p x₂) (p x₁)) fun ℓ ↦ (h ℓ).2.1
  · rw [normScore_eq_sum hu.cont a lam hχ]
    exact key e₃ _ (mul_nonneg (p x₃) (mul_nonneg (p x₂) (p x₁))) fun ℓ ↦ (h ℓ).2.2

end Sizes

/-! ### 9. The numbers of a wall, and the influence of far data on the first derivative -/

section Numbers

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- **(9) `WallNumbers`.** THE NUMBERS OF A STEP WITH A COST: the sharpness `a` of the kernel, the
    coefficient `lam` of the cost, its threshold `t` and its largest charge `Q`; the deficit `r` at
    which a coarse link is rough, the size `η` of the fine field in its local gauges, the chance
    `δ`, the charge number `K`, the least length `m` of a crossing, the thickness `n` of a wall and
    the radius `R` of the links that are read. -/
structure WallNumbers (φ : M →L[ℝ] ℝ) (ρ : G →* M) (a lam t Q r η δ : ℝ) (K m n R : ℕ) :
    Prop where
  sharp_nonneg : 0 ≤ a
  cost_nonneg : 0 ≤ lam
  rough_pos : 0 < r
  thr : 40 * r ≤ t
  flat_nonneg : 0 ≤ η
  flat : ‖φ‖ * (10 * η) ≤ r / 4
  chance_pos : 0 < δ
  rare : Real.exp (-(a * (r / 2))) / ballMass φ ρ (r / 4) ≤ δ ^ 2 / 2
  small : 2 ^ (linkDegree + 1) * δ ≤ 1 / 2
  charge : δ ^ (2 * K) ≤ (Real.exp (-(lam * Q)) * Real.exp (-(lam * Q))) ^ 24
  one_le : 1 ≤ m
  le_height : m ≤ n
  growth : (2 * K) ^ (n - m) * (4 * (8 * n + 2 * R + 1) ^ 4) < (2 * K + 1) ^ (n - m)

/-- **(9) `exists_wallNumbers`.** THE NUMBERS FOR EVERY LARGE SHARPNESS: with the sharpness `a₀ κ`
    and the cost `c₀ κ` the chance of a rough link is `exp (- a₀ r κ / 8)`, and the thickness `n`
    of a wall reads neither `κ` nor a box. -/
theorem exists_wallNumbers (h : TraceNorm φ ρ) {a₀ c₀ t Q r η : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀)
    (_hQ : 0 ≤ Q) (hr : 0 < r) (hrt : 40 * r ≤ t) (hη : 0 ≤ η) (hflat : ‖φ‖ * (10 * η) ≤ r / 4)
    (R : ℕ) :
    ∃ K n : ℕ, 1 ≤ n ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      WallNumbers φ ρ (a₀ * κ) (c₀ * κ) t Q r η (Real.exp (-(a₀ * r / 8 * κ))) K 1 n R := by
  set c₁ := a₀ * r / 8 with hc₁
  have hc : 0 < c₁ := by positivity
  set m₀ := ballMass φ ρ (r / 4) with hm₀
  have hm : 0 < m₀ := ballMass_pos h.unitary (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_ge (24 * (c₀ * Q) / c₁)
  obtain ⟨n, hn1, hn⟩ := exists_growth K 1 R
  set κ₀ := max 1 (max (Real.log (2 / m₀) / (2 * c₁)) (Real.log (2 ^ (linkDegree + 2)) / c₁))
    with hκ₀
  refine ⟨K, n, hn1, κ₀, le_max_left _ _, fun κ hκ ↦ ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have h1 : Real.log (2 / m₀) ≤ 2 * c₁ * κ := by
    have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
    rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  have h3 : Real.log (2 ^ (linkDegree + 2)) ≤ c₁ * κ := by
    have h2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
    rwa [div_le_iff₀ hc, mul_comm] at h2
  have h4 : 2 / m₀ ≤ Real.exp (2 * c₁ * κ) :=
    (Real.log_le_iff_le_exp (by positivity)).1 h1
  have h5 : (2 : ℝ) ^ (linkDegree + 2) ≤ Real.exp (c₁ * κ) :=
    (Real.log_le_iff_le_exp (by positivity)).1 h3
  exact
    { sharp_nonneg := by positivity
      cost_nonneg := by positivity
      rough_pos := hr
      thr := hrt
      flat_nonneg := hη
      flat := hflat
      chance_pos := Real.exp_pos _
      rare := by
        have e1 : a₀ * κ * (r / 2) = 2 * c₁ * κ + 2 * c₁ * κ := by
          rw [hc₁]
          ring
        have e2 : Real.exp (-(c₁ * κ)) ^ 2 = Real.exp (-(2 * c₁ * κ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [e1, e2, neg_add, Real.exp_add, div_le_iff₀ hm]
        have h6 : Real.exp (-(2 * c₁ * κ)) * (2 / m₀) ≤ 1 := by
          rw [Real.exp_neg]
          exact (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (Real.exp_pos _).le)).trans
            (inv_mul_cancel₀ (Real.exp_pos _).ne').le
        have h7 : Real.exp (-(2 * c₁ * κ)) ≤ m₀ / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hm, one_mul] at h6
          linarith
        have h8 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-(2 * c₁ * κ))).le
        linarith
      small := by
        have e1 : (2 : ℝ) ^ (linkDegree + 2) = 2 ^ (linkDegree + 1) * 2 := pow_succ _ _
        rw [e1] at h5
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(c₁ * κ))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
        linarith
      charge := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hc] at hK
        have h6 := mul_le_mul_of_nonneg_right hK hκ0
        push_cast
        nlinarith [h6]
      one_le := le_rfl
      le_height := hn1
      growth := hn }

end Numbers

section Far

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ} {a lam t Q r η δ : ℝ} {K m n R : ℕ}

/-- **(9) `LocallyFlat`.** THE FINE FIELD IS NEAR THE UNIT ABOUT THE COARSE SITE `y`: on the fine
    ball of the radius `8` about its doubled site, in a gauge of its own. -/
def LocallyFlat (ρ : G →* M) (U : Link4D Nf → G) (η : ℝ) (y : Site4D Nc) : Prop :=
  NearFlat ρ U (dblSite4D (Nf := Nf) y) 8 η

/-- The coarse sites of the wall `s` about the site `x`. -/
abbrev InWall (x : Site4D Nc) (R n s : ℕ) (y : Site4D Nc) : Prop :=
  wallRadius R n s < siteInfDist x y + 4 * (n + 1) ∧
    siteInfDist x y ≤ wallRadius R n s + 4 * (n + 2)

/-- The links of the middle layer of the wall `s`. -/
def midLinks (x : Site4D Nc) (R n s : ℕ) : Finset (Link4D Nc) :=
  univ.filter fun ℓ : Link4D Nc ↦ wallRadius R n s < siteInfDist x ℓ.1 ∧
    siteInfDist x ℓ.1 ≤ wallRadius R n s + 4

omit P in
theorem card_midLinks_le (x : Site4D Nc) (R n s : ℕ) :
    (midLinks x R n s).card ≤ 4 * (2 * (wallRadius R n s + 4) + 1) ^ 4 :=
  (card_le_card fun ℓ hℓ ↦ mem_filter.2 ⟨mem_univ ℓ, (mem_filter.1 hℓ).2.2⟩).trans
    (card_links_near x _)

/-- The links inside of the wall `s`. -/
def innLinks (x : Site4D Nc) (R n s : ℕ) : Finset (Link4D Nc) :=
  univ.filter fun ℓ : Link4D Nc ↦ siteInfDist x ℓ.1 ≤ wallRadius R n s

/-- The links of the wall `s`. -/
def colLinks (x : Site4D Nc) (R n s : ℕ) : Finset (Link4D Nc) :=
  univ.filter fun ℓ : Link4D Nc ↦ InWall x R n s ℓ.1

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G] P
  [∀ μ, NeZero (Nc μ)] [IsTopologicalGroup G] [CompactSpace G] in
theorem measurableSet_roughVals (hu : UnitaryHom ρ) (b : Link4D Nc → M) (r : ℝ) (ℓ : Link4D Nc) :
    MeasurableSet (roughVals φ ρ b r ℓ) :=
  (isClosed_le continuous_const (continuous_linkDev hu (b ℓ))).measurableSet

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G] P in
/-- **(9) THE WALLS ARE A SETTING OF COLLARS.** -/
theorem WallNumbers.collarSetting (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    (hu : UnitaryHom ρ) (hQ : 0 ≤ Q) (x : Site4D Nc) (R' S : ℕ) (b : Link4D Nc → M) :
    CollarSetting plaqReads nearLinks linkHeight n 24 linkDegree K m (range S)
      (innLinks x R' n) (midLinks x R' n) (colLinks x R' n) (roughVals φ ρ b r)
      (Real.exp (-(lam * Q))) δ where
  collars := collars_annuli x R' n S
  dev_nonneg := hw.chance_pos.le
  meas_bad := measurableSet_roughVals hu b r
  terms := termsNear_plaqReads
  numbers s _ y _ := rareRough_of_numbers (measurableSet_roughVals hu b r) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hw.cost_nonneg hQ))) hw.chance_pos hw.small
    hw.charge hw.one_le hw.le_height
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (by omega) 4))) hw.growth) y

omit [∀ μ, NeZero (Nf μ)] [SecondCountableTopology G] [StarModule ℝ M] [FiniteDimensional ℝ M]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem LocallyFlat.framed_two [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (hu : UnitaryHom ρ) (hη : 0 ≤ η) {U : Link4D Nf → G} {y : Site4D Nc}
    (h : LocallyFlat ρ U η y) :
    Framed ρ (pathMean (Nc := Nc) 1 (matField ρ U)) y 2 (10 * η) :=
  NearFlat.framed hNf hu hη (by norm_num) h

omit [FiniteDimensional ℝ M] in
/-- **(9) THE LAW OF THE COARSE FIELD OVER A FINE FIELD WITH CLEAN WALLS IS A LAW OF CLEAN
    COLLARS**; the rough values may be read at any fine field `U` that agrees with `U'` in the
    walls. -/
theorem WallNumbers.collarLaw (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {x : Site4D Nc} {R' S : ℕ} {U U' : Link4D Nf → G}
    (hflat : ∀ s < S, ∀ y, InWall x R' n s y → LocallyFlat ρ U η y)
    (hsame : ∀ s < S, ∀ ℓ : Link4D Nc, InWall x R' n s ℓ.1 → ∀ e, ReadsLink ℓ e →
      ρ (U' e) = ρ (U e)) :
    CollarLaw plaqReads linkHeight n (range S) (midLinks x R' n)
      (roughVals φ ρ (pathMean 1 (matField ρ U)) r) (Real.exp (-(lam * Q))) δ
      (linkLaws (probHaar G) (fun W ℓ v ↦ a * linkDev φ ρ (pathMean 1 W ℓ) v + linkShift a φ ρ W ℓ)
        (matField ρ U')) (termCosts (plaqCost φ ρ lam χ)) := by
  have hin : ∀ s < S, ∀ y ∈ midLinks x R' n s, ∀ i : Link4D Nc, linkHeight y i ≤ n →
      InWall x R' n s i.1 := fun s hs y hy i hi ↦
    (mem_filter.1 ((collars_annuli x R' n S).within s (mem_range.2 hs) y hy i
      (hi.trans (Nat.le_succ n)))).2
  refine collarLaw_of_framed h hχ (b := pathMean 1 (matField ρ U))
    (b' := pathMean 1 (matField ρ U')) (ε := 10 * η)
    (fun s hs y hy i hi ↦ (hflat s (mem_range.1 hs) i.1
      (hin s (mem_range.1 hs) y hy i hi)).framed_two hNf h.unitary hw.flat_nonneg)
    (fun s hs y hy i hi ↦ pathMean_congr 1 fun e he ↦
      hsame s (mem_range.1 hs) i (hin s (mem_range.1 hs) y hy i hi) e he)
    hw.rough_pos hw.flat hw.thr hw.sharp_nonneg hw.cost_nonneg hw.rare
    (linkShift a φ ρ (matField ρ U'))

/-- **(9) `abs_rightDer_normFree_sub_le`: FAR DATA REACH THE NORMALISER THROUGH CLEAN WALLS ALONE.**
    Two fields of the group with the same values at the fine links of the blocks up to the outermost
    of `S` concentric walls about the coarse site `y`, and near the unit about each coarse site of
    the walls, in gauges of their own. Inside of the walls, between them and beyond them nothing is
    asked. Then the derivative of minus the logarithm of the normaliser along a move of a fine link
    `e` inside differs by at most the product over the walls of the chances of a crossing. -/
theorem abs_rightDer_normFree_sub_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    (y : Site4D Nc) {R' : ℕ} (e : Link4D Nf)
    (he : siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R') (x : M) (S : ℕ) {U U' : Link4D Nf → G}
    (hflat : ∀ s < S, ∀ z, InWall y R' n s z → LocallyFlat ρ U η z)
    (hsame : ∀ e', siteInfDist y (fineBlock4D hNf e'.1) ≤ wallRadius R' n S →
      ρ (U' e') = ρ (U e')) :
    |rightDer (atLink e x) (normFree Nc a lam χ φ ρ) (matField ρ U) -
        rightDer (atLink e x) (normFree Nc a lam χ φ ρ) (matField ρ U')| ≤
      2 * (12500 * (kernelSize a φ * ‖x‖)) *
        ∏ s ∈ range S, crossChance linkDegree m δ (midLinks y R' n s).card := by
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  -- the coarse links up to the outer side of a wall read blocks up to the radius of the next wall
  have hreads : ∀ (ℓ : Link4D Nc) (T : ℕ), T + 2 ≤ wallRadius R' n S → siteInfDist y ℓ.1 ≤ T →
      ∀ e', ReadsLink ℓ e' → ρ (U' e') = ρ (U e') := by
    intro ℓ T hT hℓ e' he'
    refine hsame e' ?_
    have h1 := readers_near hNf (mem_readers.2 he')
    have h2 := siteInfDist_triangle y ℓ.1 (fineBlock4D hNf e'.1)
    rw [siteInfDist_symm (fineBlock4D hNf e'.1) ℓ.1] at h1
    omega
  have hrad : ∀ s < S, wallRadius R' n s + 4 * (n + 2) + 2 ≤ wallRadius R' n S := by
    intro s hs
    unfold wallRadius
    have h1 : 8 * (n + 2) * (s + 1 + 1) ≤ 8 * (n + 2) * (S + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [mul_add_one (8 * (n + 2)) (s + 1)] at h1
    omega
  have hR' : R' + 2 ≤ wallRadius R' n S := by
    unfold wallRadius
    have h1 : 8 * (n + 2) * 1 ≤ 8 * (n + 2) * (S + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hnear : ∀ ℓ ∈ readers Nc e, siteInfDist y ℓ.1 ≤ R' := fun ℓ hℓ ↦ by
    have h1 := readers_near hNf hℓ
    have h2 := siteInfDist_triangle y (fineBlock4D hNf e.1) ℓ.1
    omega
  have hinner : ∀ ℓ ∈ readers Nc e, ∀ s, ℓ ∈ innLinks y R' n s := fun ℓ hℓ s ↦
    mem_filter.2 ⟨mem_univ ℓ, (hnear ℓ hℓ).trans (Nat.le_add_right _ _)⟩
  have hrange : ∀ s ∈ range S, ∀ ℓ ∈ innLinks y R' n s ∪ colLinks y R' n s,
      siteInfDist y ℓ.1 ≤ wallRadius R' n s + 4 * (n + 2) := fun s _ ℓ hℓ ↦ by
    rcases mem_union.1 hℓ with h1 | h1
    · exact ((mem_filter.1 h1).2).trans (Nat.le_add_right _ _)
    · exact (mem_filter.1 h1).2.2
  have hU := hw.collarLaw (R' := R') h hχ hNf (x := y) (U := U) (U' := U) hflat
    fun _ _ _ _ _ _ ↦ rfl
  have hU' := hw.collarLaw (R' := R') h hχ hNf (x := y) (U := U) (U' := U') hflat
    fun s hs ℓ hℓ e' he' ↦ hreads ℓ _ (hrad s hs) hℓ.2 e' he'
  refine (splitPotential_norm (Nf := Nf) h.unitary hχ hw.cost_nonneg a).abs_rightDer_free_sub_le
    (hw.collarSetting h.unitary hQ y R' S (pathMean 1 (matField ρ U))) hU hU' ?_ ?_ ?_ ?_
  · intro s hs ℓ hℓ
    have h1 : ∀ e', ReadsLink ℓ e' → matField ρ U e' = matField ρ U' e' := fun e' he' ↦
      (hreads ℓ _ (hrad s (mem_range.1 hs)) (hrange s hs ℓ hℓ) e' he').symm
    have h2 := pathMean_congr (Nc := Nc) 1 h1
    have h3 := pathMean_congr (Nc := Nc) a h1
    funext v
    unfold linkShift
    rw [h2, linkFree_eq, linkFree_eq, h3]
  · intro V
    exact normScore_congr h.unitary.cont a lam lam hχ.smooth φ e x []
      (fun ℓ hℓ e' he' ↦ hreads ℓ R' hR' (hnear ℓ hℓ) e' he') fun _ _ ↦ rfl
  · intro V
    exact (abs_normScore_le hNf h.unitary a lam hχ.smooth φ U V e e e x x x).1
  · intro s _ V V' hV
    exact normScore_congr h.unitary.cont a lam lam hχ.smooth φ e x [] (fun _ _ _ _ ↦ rfl)
      fun ℓ hℓ ↦ hV ℓ (hinner ℓ hℓ s)

end Far

/-! ### 10. The mixed difference of the normaliser across an annulus of a fixed width -/

section Mixed

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ} {a lam t Q r η δ L : ℝ} {K m n R k R' S : ℕ}

/-- **(10) `StepsOf`.** EVERY ELEMENT OF THE GROUP IS REACHED IN AT MOST `k` STRAIGHT STEPS, each
    along a one-parameter subgroup with a direction of the size at most `L`. -/
def StepsOf (ρ : G →* M) (L : ℝ) (k : ℕ) : Prop :=
  ∀ g : G, ∃ l : List M, l.length ≤ k ∧
    (∀ x ∈ l, ‖x‖ ≤ L ∧ ∀ s : ℝ, NormedSpace.exp (s • x) ∈ Set.range ρ) ∧
      ρ g = (l.map NormedSpace.exp).prod

/-- **(10) `stepBound`.** What the far field changes in one straight step of one fine link inside of
    `S` clean walls. -/
def stepBound (a : ℝ) (φ : M →L[ℝ] ℝ) (L : ℝ) (m : ℕ) (δ : ℝ) (y : Site4D Nc) (R' n S : ℕ) : ℝ :=
  2 * (12500 * (kernelSize a φ * L)) *
    ∏ s ∈ range S, crossChance linkDegree m δ (midLinks y R' n s).card

/-- **(10) `WallPair`.** TWO FINE FIELDS WITH THE SAME VALUES UP TO THE OUTERMOST OF `S` WALLS about
    a coarse site, near the unit about each coarse site of the walls. -/
structure WallPair (ρ : G →* M) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (η : ℝ) (y : Site4D Nc)
    (R' n S : ℕ) (U U' : Link4D Nf → G) : Prop where
  flat : ∀ s < S, ∀ z, InWall y R' n s z → LocallyFlat ρ U η z
  same : ∀ e', siteInfDist y (fineBlock4D hNf e'.1) ≤ wallRadius R' n S → ρ (U' e') = ρ (U e')

omit P [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A change of a link inside keeps the pair: the walls do not read it. -/
theorem WallPair.moved {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {y : Site4D Nc}
    {U U' : Link4D Nf → G} (h : WallPair ρ hNf η y R' n S U U') {e : Link4D Nf}
    (he : siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R') {v v' : G} (hv : ρ v' = ρ v) :
    WallPair ρ hNf η y R' n S (update U e v) (update U' e v') where
  flat s hs z hz := by
    obtain ⟨γ, hγ⟩ := h.flat s hs z hz
    refine ⟨γ, fun e' he' ↦ ?_⟩
    have hne : e' ≠ e := by
      rintro rfl
      have h1 := siteInfDist_fineBlock4D_le_half_add_one hNf e'.1 (dblSite4D (Nf := Nf) z)
      rw [fineBlock4D_dblSite4D hNf] at h1
      have h2 := siteInfDist_triangle y (fineBlock4D hNf e'.1) z
      have h3 := hz.1
      have h4 : 8 * (n + 2) * 1 ≤ 8 * (n + 2) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
      unfold wallRadius at h3
      omega
    have h1 := hγ e' he'
    change ‖ρ (γ e'.1 * update U e v e' * (γ (shiftSite4D e'.1 e'.2))⁻¹) - 1‖ ≤ η
    rw [update_of_ne hne]
    exact h1
  same e' he' := by
    by_cases h1 : e' = e
    · rw [h1, update_self, update_self]
      exact hv
    · rw [update_of_ne h1, update_of_ne h1]
      exact h.same e' he'

omit P [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem matField_update (U : Link4D Nf → G) (e : Link4D Nf) (v : G) :
    matField ρ (update U e v) = update (matField ρ U) e (ρ v) := by
  funext e'
  by_cases h : e' = e
  · rw [h, update_self]
    exact congrArg ρ (update_self e v U)
  · rw [update_of_ne h]
    exact congrArg ρ (update_of_ne h v U)

omit P [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- One straight step of a link is a right move of the matrix field. -/
theorem matField_step (U : Link4D Nf → G) (e : Link4D Nf) {x : M} {s : ℝ} {g : G}
    (hg : ρ g = NormedSpace.exp (s • x)) :
    matField ρ (update U e (U e * g)) = matField ρ U * NormedSpace.exp (s • atLink e x) := by
  have : CompleteSpace M := FiniteDimensional.complete ℝ M
  rw [matField_update]
  funext e'
  by_cases h : e' = e
  · rw [h, update_self, map_mul, hg]
    change _ = ρ (U e) * NormedSpace.exp (s • atLink e x) e
    rw [exp_link]
    change _ = ρ (U e) * NormedSpace.exp (s • atLink e x e)
    rw [atLink_same]
  · rw [update_of_ne h]
    exact (mul_exp_atLink_of_ne (matField ρ U) h x s).symm

theorem contDiff_normFree (hρ : Continuous ρ) (a lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (φ : M →L[ℝ] ℝ) : ContDiff ℝ ∞ (normFree (Nf := Nf) Nc a lam χ φ ρ) :=
  contDiff_paramFree (continuous_matField hρ) (contDiff_normPotential hρ a lam hχ φ)

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] P in
theorem stepBound_nonneg (a : ℝ) (φ : M →L[ℝ] ℝ)
    (hL : 0 ≤ L) (m : ℕ) (hδ : 0 ≤ δ) (y : Site4D Nc) (R' n S : ℕ) :
    0 ≤ stepBound a φ L m δ y R' n S := by
  have h1 : 0 ≤ kernelSize a φ :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
  refine mul_nonneg (by positivity) (prod_nonneg fun s _ ↦ ?_)
  unfold crossChance
  positivity

/-- **(10) One straight step of one link inside**: the change of the logarithm of the normaliser
    reads the far field by at most the bound of a step. -/
theorem WallPair.abs_step_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    {y : Site4D Nc} {U U' : Link4D Nf → G} (hU : WallPair ρ hNf η y R' n S U U')
    {e : Link4D Nf} (he : siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R') {x : M} (hL : ‖x‖ ≤ L)
    (hx : ∀ s : ℝ, NormedSpace.exp (s • x) ∈ Set.range ρ) {g : G} (hg : ρ g = NormedSpace.exp x) :
    |normFree Nc a lam χ φ ρ (matField ρ (update U e (U e * g))) -
        normFree Nc a lam χ φ ρ (matField ρ U) -
          (normFree Nc a lam χ φ ρ (matField ρ (update U' e (U' e * g))) -
            normFree Nc a lam χ φ ρ (matField ρ U'))| ≤ stepBound a φ L m δ y R' n S := by
  have hF := contDiff_normFree (Nc := Nc) (Nf := Nf) h.unitary.cont a lam hχ.smooth φ
  set F := normFree (Nf := Nf) Nc a lam χ φ ρ with hFe
  have he' : ρ (U' e) = ρ (U e) := hU.same e (by
    unfold wallRadius
    omega)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦
      F (matField ρ U * NormedSpace.exp (s • atLink e x)) -
        F (matField ρ U' * NormedSpace.exp (s • atLink e x)))
      (rightDer (atLink e x) F (matField ρ U * NormedSpace.exp (s • atLink e x)) -
        rightDer (atLink e x) F (matField ρ U' * NormedSpace.exp (s • atLink e x))) s := fun s ↦
    (hasDerivAt_rightMove hF _ _ s).sub (hasDerivAt_rightMove hF _ _ s)
  have hb : ∀ s : ℝ, ‖rightDer (atLink e x) F (matField ρ U * NormedSpace.exp (s • atLink e x)) -
      rightDer (atLink e x) F (matField ρ U' * NormedSpace.exp (s • atLink e x))‖ ≤
        stepBound a φ L m δ y R' n S := fun s ↦ by
    obtain ⟨g', hg'⟩ := hx s
    rw [← matField_step U e hg', ← matField_step U' e hg', Real.norm_eq_abs]
    have h1 := hU.moved he (v := U e * g') (v' := U' e * g') (by rw [map_mul, map_mul, he'])
    refine (abs_rightDer_normFree_sub_le h hχ hNf hw y e he x S h1.flat h1.same).trans ?_
    unfold stepBound
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun s _ ↦ ?_)
    · have h2 : 0 ≤ kernelSize a φ :=
        mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
      have h3 := mul_le_mul_of_nonneg_left hL h2
      linarith
    · have h2 := hw.chance_pos.le
      unfold crossChance
      positivity
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hd s).hasDerivWithinAt) fun s _ ↦ hb s
  have hg1 : ρ g = NormedSpace.exp ((1 : ℝ) • x) := by rw [one_smul, hg]
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h1
  rw [← matField_step U e hg1, ← matField_step U' e hg1, Real.norm_eq_abs] at h1
  rwa [sub_sub_sub_comm]

/-- **(10) A list of straight steps of one link inside.** -/
theorem WallPair.abs_steps_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    {y : Site4D Nc} {e : Link4D Nf} (he : siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R')
    (l : List M) (hl : ∀ x ∈ l, ‖x‖ ≤ L ∧ ∀ s : ℝ, NormedSpace.exp (s • x) ∈ Set.range ρ) :
    ∀ {U U' : Link4D Nf → G}, WallPair ρ hNf η y R' n S U U' → ∀ {Y Y' : Link4D Nf → M},
      Y = update (matField ρ U) e (ρ (U e) * (l.map NormedSpace.exp).prod) →
      Y' = update (matField ρ U') e (ρ (U' e) * (l.map NormedSpace.exp).prod) →
      |normFree Nc a lam χ φ ρ Y - normFree Nc a lam χ φ ρ (matField ρ U) -
          (normFree Nc a lam χ φ ρ Y' - normFree Nc a lam χ φ ρ (matField ρ U'))| ≤
        l.length * stepBound a φ L m δ y R' n S := by
  induction l with
  | nil =>
    intro U U' hU Y Y' hY hY'
    have e1 : Y = matField ρ U := by
      rw [hY, List.map_nil, List.prod_nil, mul_one]
      exact update_eq_self e (matField ρ U)
    have e2 : Y' = matField ρ U' := by
      rw [hY', List.map_nil, List.prod_nil, mul_one]
      exact update_eq_self e (matField ρ U')
    rw [e1, e2, sub_self, sub_self, sub_self, abs_zero, List.length_nil, Nat.cast_zero, zero_mul]
  | cons x l ih =>
    intro U U' hU Y Y' hY hY'
    obtain ⟨hx1, hx2⟩ := hl x List.mem_cons_self
    obtain ⟨g, hg⟩ := hx2 1
    rw [one_smul] at hg
    have he' : ρ (U' e) = ρ (U e) := hU.same e (by
      unfold wallRadius
      omega)
    have s1 := hU.abs_step_le h hχ hw he hx1 hx2 hg
    have key : ∀ U₀ : Link4D Nf → G,
        update (matField ρ U₀) e (ρ (U₀ e) * ((x :: l).map NormedSpace.exp).prod) =
          update (matField ρ (update U₀ e (U₀ e * g))) e
            (ρ (update U₀ e (U₀ e * g) e) * (l.map NormedSpace.exp).prod) := fun U₀ ↦ by
      rw [matField_update, update_idem, update_self, map_mul, hg, List.map_cons, List.prod_cons,
        mul_assoc]
    have s2 := ih (fun x' hx' ↦ hl x' (List.mem_cons_of_mem x hx'))
      (hU.moved he (v := U e * g) (v' := U' e * g) (by rw [map_mul, map_mul, he']))
      (hY.trans (key U)) (hY'.trans (key U'))
    rw [List.length_cons]
    push_cast
    have h3 := abs_add_le
      (normFree Nc a lam χ φ ρ Y - normFree Nc a lam χ φ ρ (matField ρ (update U e (U e * g))) -
        (normFree Nc a lam χ φ ρ Y' -
          normFree Nc a lam χ φ ρ (matField ρ (update U' e (U' e * g)))))
      (normFree Nc a lam χ φ ρ (matField ρ (update U e (U e * g))) -
        normFree Nc a lam χ φ ρ (matField ρ U) -
          (normFree Nc a lam χ φ ρ (matField ρ (update U' e (U' e * g))) -
            normFree Nc a lam χ φ ρ (matField ρ U')))
    refine (le_of_eq (congrArg abs ?_)).trans (h3.trans ((add_le_add s2 s1).trans (le_of_eq ?_)))
    · ring
    · ring

/-- **(10) Any change of one link inside.** -/
theorem WallPair.abs_update_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    (hs : StepsOf ρ L k) (hL : 0 ≤ L) {y : Site4D Nc} {U U' : Link4D Nf → G}
    (hU : WallPair ρ hNf η y R' n S U U') {e : Link4D Nf}
    (he : siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R') (v : G) :
    |normFree Nc a lam χ φ ρ (matField ρ (update U e v)) -
        normFree Nc a lam χ φ ρ (matField ρ U) -
          (normFree Nc a lam χ φ ρ (matField ρ (update U' e v)) -
            normFree Nc a lam χ φ ρ (matField ρ U'))| ≤ k * stepBound a φ L m δ y R' n S := by
  obtain ⟨l, hl, hl1, hl2⟩ := hs ((U e)⁻¹ * v)
  have he' : ρ (U' e) = ρ (U e) := hU.same e (by
    unfold wallRadius
    omega)
  have e1 : ρ (U e) * (l.map NormedSpace.exp).prod = ρ v := by
    rw [← hl2, ← map_mul, mul_inv_cancel_left]
  refine (hU.abs_steps_le h hχ hw he l hl1 (Y := matField ρ (update U e v))
    (Y' := matField ρ (update U' e v)) (by rw [matField_update, e1])
      (by rw [matField_update, he', e1])).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl)
    (stepBound_nonneg a φ hL m hw.chance_pos.le y R' n S)

/-- **(10) Any change of the links of a finite set inside.** -/
theorem WallPair.abs_piecewise_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    (hs : StepsOf ρ L k) (hL : 0 ≤ L) {y : Site4D Nc} {U U' : Link4D Nf → G}
    (hU : WallPair ρ hNf η y R' n S U U') (V : Link4D Nf → G) (Λ : Finset (Link4D Nf))
    (hΛ : ∀ e ∈ Λ, siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R') :
    WallPair ρ hNf η y R' n S (Λ.piecewise V U) (Λ.piecewise V U') ∧
      |normFree Nc a lam χ φ ρ (matField ρ (Λ.piecewise V U)) -
          normFree Nc a lam χ φ ρ (matField ρ U) -
            (normFree Nc a lam χ φ ρ (matField ρ (Λ.piecewise V U')) -
              normFree Nc a lam χ φ ρ (matField ρ U'))| ≤
        Λ.card * (k * stepBound a φ L m δ y R' n S) := by
  induction Λ using Finset.induction_on with
  | empty =>
    simp only [Finset.piecewise_empty, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero,
      zero_mul, le_refl, and_true]
    exact hU
  | insert e Λ he ih =>
    obtain ⟨h1, h2⟩ := ih fun e' he' ↦ hΛ e' (Finset.mem_insert_of_mem he')
    have h3 := hΛ e (Finset.mem_insert_self e Λ)
    have h4 := h1.abs_update_le h hχ hw hs hL h3 (V e)
    rw [Finset.piecewise_insert, Finset.piecewise_insert]
    refine ⟨h1.moved h3 rfl, ?_⟩
    rw [Finset.card_insert_of_notMem he]
    push_cast
    have h5 := abs_add_le
      (normFree Nc a lam χ φ ρ (matField ρ (update (Λ.piecewise V U) e (V e))) -
        normFree Nc a lam χ φ ρ (matField ρ (Λ.piecewise V U)) -
          (normFree Nc a lam χ φ ρ (matField ρ (update (Λ.piecewise V U') e (V e))) -
            normFree Nc a lam χ φ ρ (matField ρ (Λ.piecewise V U'))))
      (normFree Nc a lam χ φ ρ (matField ρ (Λ.piecewise V U)) -
        normFree Nc a lam χ φ ρ (matField ρ U) -
          (normFree Nc a lam χ φ ρ (matField ρ (Λ.piecewise V U')) -
            normFree Nc a lam χ φ ρ (matField ρ U')))
    refine (le_of_eq (congrArg abs ?_)).trans (h5.trans ((add_le_add h4 h2).trans (le_of_eq ?_)))
    · ring
    · ring

/-- **(10) `mixedLe_normFree`: THE MIXED DIFFERENCE OF THE LOGARITHM OF THE NORMALISER ACROSS AN
    ANNULUS.** Four fine fields that exchange their values across an annulus about a fine site, of
    the inner radius `R₁` and with a width above `16 (n + 2) (S + 1) + 15`, on which they are within
    `η` of the unit, with ANY values inside and outside: what the change inside does to the
    logarithm reads the outside by at most the number of the links inside times the bound of the
    steps of a link. -/
theorem mixedLe_normFree (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hw : WallNumbers φ ρ a lam t Q r η δ K m n R)
    (hs : StepsOf ρ L k) (hL : 0 ≤ L) (z : Site4D Nf) {R₁ R₂ : ℕ}
    (hR : R₁ + 2 * (8 * (n + 2) * (S + 1)) + 15 ≤ R₂) :
    MixedLe (normFree Nc a lam χ φ ρ) (Set.range ρ) z R₁ R₂ η
      (4 * (2 * (R₁ : ℝ) + 1) ^ 4 *
        (k * stepBound a φ L m δ (fineBlock4D hNf z) (R₁ / 2 + 3) n S)) := by
  intro U₁₁ U₁₀ U₀₁ U₀₀ hE
  have m₀₀ : ∀ e, ∃ g, ρ g = U₀₀ e := hE.mem₀₀
  have m₀₁ : ∀ e, ∃ g, ρ g = U₀₁ e := hE.mem₀₁
  have m₁₁ : ∀ e, ∃ g, ρ g = U₁₁ e := hE.mem₁₁
  choose u hu using m₀₀
  choose u' hu' using m₀₁
  choose v hv using m₁₁
  set y := fineBlock4D hNf z with hy
  set Λ : Finset (Link4D Nf) := univ.filter fun e ↦ siteInfDist z e.1 ≤ R₁ with hΛe
  have hΛ : ∀ e ∈ Λ, siteInfDist y (fineBlock4D hNf e.1) + 2 ≤ R₁ / 2 + 3 := fun e he ↦ by
    have h1 := siteInfDist_fineBlock4D_le_half_add_one hNf z e.1
    rw [← hy] at h1
    have h2 := (mem_filter.1 he).2
    omega
  have hU : WallPair ρ hNf η y (R₁ / 2 + 3) n S u u' :=
    { flat := fun s hs w hw1 ↦ by
        refine ⟨fun _ ↦ 1, fun e' he' ↦ ?_⟩
        have e1 : gaugeTransform4D (fun _ ↦ (1 : G)) u e' = u e' := by
          change 1 * u e' * (1 : G)⁻¹ = u e'
          rw [one_mul, inv_one, mul_one]
        have h1 := siteInfDist_fineBlock4D_le_half_add_one hNf z (dblSite4D (Nf := Nf) w)
        have h2 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf z (dblSite4D (Nf := Nf) w)
        rw [fineBlock4D_dblSite4D hNf, ← hy] at h1 h2
        have h3 := siteInfDist_triangle z e'.1 (dblSite4D (Nf := Nf) w)
        have h4 := siteInfDist_triangle z (dblSite4D (Nf := Nf) w) e'.1
        rw [siteInfDist_symm (dblSite4D (Nf := Nf) w) e'.1] at h4
        have h5 := hw1.1
        have h6 := hw1.2
        have h7 : 8 * (n + 2) * 1 ≤ 8 * (n + 2) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
        have h8 : 8 * (n + 2) * (s + 1 + 1) ≤ 8 * (n + 2) * (S + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [mul_add_one (8 * (n + 2)) (s + 1)] at h8
        unfold wallRadius at h5 h6
        rw [e1, hu e']
        exact hE.near e' (by omega) (by omega)
      same := fun e' he' ↦ by
        have h2 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf z e'.1
        rw [← hy] at h2
        unfold wallRadius at he'
        rw [hu, hu']
        exact (hE.inner e' (by omega)).2 }
  have h1 := (hU.abs_piecewise_le h hχ hw hs hL v Λ hΛ).2
  have hR₁ : R₁ ≤ R₂ := by omega
  have e00 : matField ρ u = U₀₀ := funext hu
  have e01 : matField ρ u' = U₀₁ := funext hu'
  have e10 : matField ρ (Λ.piecewise v u) = U₁₀ := by
    funext e
    change ρ (Λ.piecewise v u e) = U₁₀ e
    by_cases he : e ∈ Λ
    · rw [Finset.piecewise_eq_of_mem Λ v u he, hv]
      exact (hE.inner e ((mem_filter.1 he).2.trans hR₁)).1
    · rw [Finset.piecewise_eq_of_notMem Λ v u he, hu]
      exact (hE.outer e (not_le.1 fun h2 ↦ he (mem_filter.2 ⟨mem_univ e, h2⟩))).2.symm
  have e11 : matField ρ (Λ.piecewise v u') = U₁₁ := by
    funext e
    change ρ (Λ.piecewise v u' e) = U₁₁ e
    by_cases he : e ∈ Λ
    · rw [Finset.piecewise_eq_of_mem Λ v u' he, hv]
    · rw [Finset.piecewise_eq_of_notMem Λ v u' he, hu']
      exact (hE.outer e (not_le.1 fun h2 ↦ he (mem_filter.2 ⟨mem_univ e, h2⟩))).1.symm
  rw [e00, e01, e10, e11] at h1
  have h2 : (Λ.card : ℝ) ≤ 4 * (2 * (R₁ : ℝ) + 1) ^ 4 := by
    have h4 := card_links_near z R₁
    rw [← hΛe] at h4
    exact_mod_cast h4
  have h3 : 0 ≤ k * stepBound a φ L m δ y (R₁ / 2 + 3) n S :=
    mul_nonneg (Nat.cast_nonneg k) (stepBound_nonneg a φ hL m hw.chance_pos.le y _ n S)
  rw [← abs_neg]
  refine (le_of_eq (congrArg abs ?_)).trans (h1.trans (mul_le_mul_of_nonneg_right h2 h3))
  ring

end Mixed

/-! ### 11. The mixed difference at every large sharpness, for every compact simple group -/

section Steps

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] {G : Type*} [Group G] {ρ : G →* M} {L : ℝ}

/-- The elements that are reached in at most `k` straight steps. -/
def Reached (ρ : G →* M) (L : ℝ) (k : ℕ) (g : G) : Prop :=
  ∃ l : List M, l.length ≤ k ∧
    (∀ x ∈ l, ‖x‖ ≤ L ∧ ∀ s : ℝ, NormedSpace.exp (s • x) ∈ Set.range ρ) ∧
      ρ g = (l.map NormedSpace.exp).prod

/-- An element with a logarithm of the size at most `L`, a direction of the group. -/
def OneStep (ρ : G →* M) (L : ℝ) (g : G) : Prop :=
  ∃ x : M, ‖x‖ ≤ L ∧ ρ g = NormedSpace.exp x ∧ ∀ s : ℝ, NormedSpace.exp (s • x) ∈ Set.range ρ

theorem Reached.mul {k : ℕ} {g w : G} (h : Reached ρ L k g) (hw : OneStep ρ L w) :
    Reached ρ L (k + 1) (g * w) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨x, hx1, hx2, hx3⟩ := hw
  refine ⟨l ++ [x], ?_, fun x' hx' ↦ ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    omega
  · rcases List.mem_append.1 hx' with h4 | h4
    · exact h2 x' h4
    · rw [List.mem_singleton.1 h4]
      exact ⟨hx1, hx3⟩
  · rw [map_mul, h3, hx2, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **(11) `exists_stepsOf`.** A COMPACT CONNECTED GROUP WITH LOGARITHMS NEAR THE UNIT IS REACHED IN
    A BOUNDED NUMBER OF STRAIGHT STEPS. -/
theorem exists_stepsOf [CompactSpace G] [ConnectedSpace G]
    (hlog : ∀ᶠ g in nhds (1 : G), OneStep ρ L g) : ∃ k, StepsOf ρ L k := by
  have hW1 : {g : G | OneStep ρ L g} ∈ nhds (1 : G) := hlog
  have hmono : ∀ k k' : ℕ, k ≤ k' → {g | Reached ρ L k g} ⊆ {g | Reached ρ L k' g} := by
    intro k k' hk g hg
    obtain ⟨l, h1, h2⟩ : Reached ρ L k g := hg
    exact ⟨l, h1.trans hk, h2⟩
  have hint : ∀ k : ℕ, {g | Reached ρ L k g} ⊆ interior {g | Reached ρ L (k + 1) g} :=
    fun k g hg ↦ by
      rw [mem_interior_iff_mem_nhds]
      have h0 : ContinuousAt (fun v : G ↦ g⁻¹ * v) g :=
        (continuous_const.mul continuous_id).continuousAt
      have h1 : (fun v : G ↦ g⁻¹ * v) ⁻¹' {g | OneStep ρ L g} ∈ nhds g :=
        h0.preimage_mem_nhds (by rwa [inv_mul_cancel])
      refine Filter.mem_of_superset h1 fun v hv ↦ ?_
      have h2 : Reached ρ L (k + 1) (g * (g⁻¹ * v)) := Reached.mul hg hv
      rwa [mul_inv_cancel_left] at h2
  have hopen : IsOpen (⋃ k : ℕ, {g | Reached ρ L k g}) := by
    have e : (⋃ k : ℕ, {g | Reached ρ L k g}) = ⋃ k : ℕ, interior {g | Reached ρ L k g} := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ (hint k).trans ?_)
        (Set.iUnion_mono fun k ↦ interior_subset)
      exact Set.subset_iUnion (fun k : ℕ ↦ interior {g | Reached ρ L k g}) (k + 1)
    rw [e]
    exact isOpen_iUnion fun k ↦ isOpen_interior
  have hclosed : IsClosed (⋃ k : ℕ, {g | Reached ρ L k g}) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    have h0 : ContinuousAt (fun v : G ↦ v⁻¹ * g) g :=
      (continuous_inv.mul continuous_const).continuousAt
    have h1 : (fun v : G ↦ v⁻¹ * g) ⁻¹' {g | OneStep ρ L g} ∈ nhds g :=
      h0.preimage_mem_nhds (by rwa [inv_mul_cancel])
    refine Filter.mem_of_superset h1 fun v hv hv1 ↦ hg ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hv1
    have h2 : Reached ρ L (k + 1) (v * (v⁻¹ * g)) := Reached.mul hk hv
    rw [mul_inv_cancel_left] at h2
    exact Set.mem_iUnion.2 ⟨k + 1, h2⟩
  have hone : (1 : G) ∈ ⋃ k : ℕ, {g | Reached ρ L k g} :=
    Set.mem_iUnion.2 ⟨0, [], le_rfl, fun x hx ↦ absurd hx List.not_mem_nil, by
      rw [map_one, List.map_nil, List.prod_nil]⟩
  have huniv : (⋃ k : ℕ, {g | Reached ρ L k g}) = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, hone⟩
  obtain ⟨k, hk⟩ := (isCompact_univ (X := G)).elim_directed_cover
    (fun k : ℕ ↦ interior {g | Reached ρ L k g}) (fun k ↦ isOpen_interior) (fun g _ ↦ by
      have h1 : g ∈ ⋃ k : ℕ, {g | Reached ρ L k g} := by
        rw [huniv]
        exact Set.mem_univ g
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h1
      exact Set.mem_iUnion.2 ⟨k + 1, hint k hk⟩)
    (directed_of_isDirected_le fun k k' hk ↦ interior_mono (hmono k k' hk))
  refine ⟨k, fun g ↦ ?_⟩
  have h1 : g ∈ {g | Reached ρ L k g} := interior_subset (hk (Set.mem_univ g))
  exact h1

end Steps

section Large

variable [P : PathAverage] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ}

/-- **(11) `exists_mixedLe_normFree`.** THE NORMALISER OF A STEP WITH AN EXPLICIT COST OF ITS ROUGH
    PLAQUETTES HAS THE MIXED MEMBER OF THE CLASS OF A LEVEL: with the sharpness `a₀ κ` and the cost
    `c₀ κ` there is one width `W`, a number free of `κ` and of the box, such that at every large `κ`
    the mixed difference of the logarithm of the normaliser across every annulus of the width `W`,
    on which the fine fields are within `η` of the unit, is at most
    `C (R₁ + 1) ^ 8 κ exp (- a₀ r κ / 8)`, `R₁` the inner radius, WITH ANY VALUES INSIDE AND
    OUTSIDE. -/
theorem exists_mixedLe_normFree (h : TraceNorm φ ρ) {t Q : ℝ} (hχ : ChargeShape φ ρ χ t Q)
    {L : ℝ} {k : ℕ} (hs : StepsOf ρ L k) (hL : 0 ≤ L) {a₀ c₀ r η : ℝ} (ha₀ : 0 < a₀)
    (hc₀ : 0 ≤ c₀) (hr : 0 < r) (hrt : 40 * r ≤ t) (hη : 0 ≤ η) (hflat : ‖φ‖ * (10 * η) ≤ r / 4) :
    ∃ (W : ℕ) (C κ₀ : ℝ), 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ (Nc Nf : Fin 4 → ℕ)
      [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)], (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ (z : Site4D Nf) (R₁ R₂ : ℕ), R₁ + W ≤ R₂ →
          MixedLe (normFree Nc (a₀ * κ) (c₀ * κ) χ φ ρ) (Set.range ρ) z R₁ R₂ η
            (C * ((R₁ : ℝ) + 1) ^ 8 * κ * Real.exp (-(a₀ * r / 8 * κ))) := by
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  obtain ⟨K, n, -, κ₀, hκ₀, hw⟩ := exists_wallNumbers h ha₀ hc₀ hQ hr hrt hη hflat 0
  set K₁ : ℝ := 10 * (1 + ‖φ‖ * ‖(1 : M)‖ * a₀) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set B : ℝ := 2 ^ (linkDegree + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 * (8 * (n + 2) * (1 + 1)) + 15,
    64 * (k * (2 * (12500 * (K₁ * L)) * (4 * (16 * n + 47) ^ 4 * (2 * B * B)))), κ₀, by positivity,
    hκ₀, fun κ hκ Nc Nf _ _ hNf z R₁ R₂ hR U₁₁ U₁₀ U₀₁ U₀₀ hE ↦ ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  refine (mixedLe_normFree h hχ hNf (hw κ hκ) hs hL z (S := 1) (by omega) _ _ _ _ hE).trans ?_
  set δ := Real.exp (-(a₀ * r / 8 * κ)) with hδ
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  set ker := kernelSize (a₀ * κ) φ with hker
  have hker0 : 0 ≤ ker :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg _ φ))
  have hker1 : ker ≤ K₁ * κ := by
    have h1 : 0 ≤ ‖φ‖ * ‖(1 : M)‖ := by positivity
    rw [hker, hK₁]
    unfold kernelSize exponentSize
    rw [abs_of_nonneg (mul_nonneg ha₀.le hκ0)]
    nlinarith [mul_nonneg h1 (mul_nonneg ha₀.le hκ0)]
  set v : ℝ := ((midLinks (fineBlock4D hNf z) (R₁ / 2 + 3) n 0).card : ℝ) with hv
  have hR₁ : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg R₁
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv1 : v ≤ 4 * (16 * n + 47) ^ 4 * ((R₁ : ℝ) + 1) ^ 4 := by
    have h1 : 2 * (wallRadius (R₁ / 2 + 3) n 0 + 4) + 1 ≤ (16 * n + 47) * (R₁ + 1) := by
      unfold wallRadius
      have h2 : (16 * n + 47) * (R₁ + 1) = 16 * (n * R₁) + 47 * R₁ + 16 * n + 47 := by ring
      rw [h2]
      omega
    have h3 : (midLinks (fineBlock4D hNf z) (R₁ / 2 + 3) n 0).card ≤
        4 * ((16 * n + 47) * (R₁ + 1)) ^ 4 :=
      (card_midLinks_le _ _ _ _).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 4))
    have h4 : v ≤ 4 * ((16 * (n : ℝ) + 47) * (R₁ + 1)) ^ 4 := by
      rw [hv]
      exact_mod_cast h3
    rwa [mul_pow, ← mul_assoc] at h4
  have hX : (2 * (R₁ : ℝ) + 1) ^ 4 ≤ 16 * ((R₁ : ℝ) + 1) ^ 4 := by
    have h1 : (2 * (R₁ : ℝ) + 1) ^ 4 ≤ (2 * ((R₁ : ℝ) + 1)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow]
    norm_num
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have e1 : stepBound (a₀ * κ) φ L 1 δ (fineBlock4D hNf z) (R₁ / 2 + 3) n 1 =
      2 * (12500 * (ker * L)) * (v * (2 * B * (B * δ))) := by
    unfold stepBound crossChance
    rw [prod_range_one, pow_one]
  rw [e1]
  set A : ℝ := (R₁ : ℝ) + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  set V : ℝ := 4 * (16 * n + 47) ^ 4 with hV
  have hV0 : 0 ≤ V := by positivity
  calc 4 * (2 * (R₁ : ℝ) + 1) ^ 4 * (k * (2 * (12500 * (ker * L)) * (v * (2 * B * (B * δ)))))
      ≤ 4 * (16 * A ^ 4) *
          (k * (2 * (12500 * (K₁ * κ * L)) * (V * A ^ 4 * (2 * B * (B * δ))))) := by
        gcongr
    _ = 64 * (k * (2 * (12500 * (K₁ * L)) * (V * (2 * B * B)))) * A ^ 8 * κ * δ := by ring

end Large

section Carrier

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- The real trace and the matrices of the carrier of a compact simple group. -/
theorem traceNorm_matrixHom : TraceNorm (reTraceCLM L.repDim) (matrixHom L) where
  unitary := unitaryHom_matrixHom L
  trace := reTrace_mul_swap
  star_eq x := by
    rw [reTraceCLM_apply, reTraceCLM_apply]
    change (Matrix.trace xᴴ).re = _
    rw [Matrix.trace_conjTranspose]
    exact Complex.conj_re _
  sq g := by
    have h1 := unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq g.1
    have h2 : (Matrix.trace (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)).re = L.repDim := by
      rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    rw [ringNorm_eq_frobNorm, reTraceCLM_apply, reTraceCLM_apply, h2]
    change frobNorm (g.1.1 - 1) ^ 2 = 2 * ((L.repDim : ℝ) - (Matrix.trace g.1.1).re)
    linarith

/-- **(11) `exists_stepsOf_matrixHom`.** THE CARRIER OF A COMPACT CONNECTED SIMPLE GROUP IS REACHED
    IN A BOUNDED NUMBER OF STRAIGHT STEPS of the size at most one. -/
theorem exists_stepsOf_matrixHom : ∃ k, StepsOf (matrixHom L) 1 k := by
  refine exists_stepsOf ?_
  have hc : Continuous fun g : carrierRange L ↦ ‖matrixHom L g - 1‖ :=
    ((unitaryHom_matrixHom L).cont.sub continuous_const).norm
  have hδ : 0 < min (expSurjDelta L) (1 / 2) := lt_min (expSurjDelta_pos L) (by norm_num)
  have h1 : ∀ᶠ g in nhds (1 : carrierRange L),
      ‖matrixHom L g - 1‖ < min (expSurjDelta L) (1 / 2) := by
    refine (hc.tendsto 1).eventually (gt_mem_nhds ?_)
    rwa [map_one, sub_self, norm_zero]
  filter_upwards [h1] with g hg
  have h2 : frobNorm (g.1.1 - 1) < min (expSurjDelta L) (1 / 2) := by
    rw [← ringNorm_eq_frobNorm]
    exact hg
  obtain ⟨X, hX, hX1, hX2⟩ := expSurjDelta_spec L g (h2.trans_le (min_le_left _ _))
  refine ⟨X, ?_, congrArg Subtype.val hX2, fun s ↦ ?_⟩
  · rw [ringNorm_eq_frobNorm]
    linarith [h2.trans_le (min_le_right _ _)]
  · exact (carrier_letters L).2.1 (s • X) (Submodule.smul_mem _ s hX)

/-- **(11) `exists_mixedLe_normFree_carrier`.** THE MIXED MEMBER FOR EVERY COMPACT CONNECTED SIMPLE
    GROUP AND EVERY AVERAGE OVER WEIGHTED PATHS, with the cost `c₀ κ` times the charge
    `(x / t) ^ j` of the deficits above the threshold `t`: the width of the annulus and the
    constants read neither `κ` nor the box. -/
theorem exists_mixedLe_normFree_carrier [P : PathAverage] {a₀ c₀ t : ℝ} (ha₀ : 0 < a₀)
    (hc₀ : 0 ≤ c₀) (ht : 0 < t) (j : ℕ) :
    ∃ (η : ℝ) (W : ℕ) (C c₁ κ₀ : ℝ), 0 < η ∧ 0 ≤ C ∧ 0 < c₁ ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) → ∀ (z : Site4D Nf) (R₁ R₂ : ℕ), R₁ + W ≤ R₂ →
          MixedLe (normFree Nc (a₀ * κ) (c₀ * κ) (powerCharge t j) (reTraceCLM L.repDim)
            (matrixHom L)) (carrierSet L) z R₁ R₂ η
              (C * ((R₁ : ℝ) + 1) ^ 8 * κ * Real.exp (-(c₁ * κ))) := by
  obtain ⟨k, hk⟩ := exists_stepsOf_matrixHom L
  have h := traceNorm_matrixHom L
  set r : ℝ := t / 40 with hr
  have hr0 : 0 < r := by positivity
  set η : ℝ := r / (40 * (‖reTraceCLM L.repDim‖ + 1)) with hη
  have hφ : 0 ≤ ‖reTraceCLM L.repDim‖ := norm_nonneg _
  have hη0 : 0 < η := by positivity
  have hflat : ‖reTraceCLM L.repDim‖ * (10 * η) ≤ r / 4 := by
    have h1 : (‖reTraceCLM L.repDim‖ + 1) * (10 * η) = r / 4 := by
      rw [hη]
      field_simp
      ring
    have h2 : 0 ≤ 10 * η := by positivity
    nlinarith
  obtain ⟨W, C, κ₀, hC, hκ₀, hm⟩ := exists_mixedLe_normFree h (chargeShape_power h ht j) hk
    zero_le_one ha₀ hc₀ hr0 (by rw [hr]; linarith) hη0.le hflat
  have e : carrierSet L = Set.range (matrixHom L) := Set.ext fun m ↦ (carrier_letters L).1 m
  refine ⟨η, W, C, a₀ * r / 8, κ₀, hη0, hC, by positivity, hκ₀,
    fun κ hκ Nc Nf _ _ hNf z R₁ R₂ hR ↦ ?_⟩
  rw [e]
  exact hm κ hκ Nc Nf hNf z R₁ R₂ hR

end Carrier

end

end Aperanton.NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D
