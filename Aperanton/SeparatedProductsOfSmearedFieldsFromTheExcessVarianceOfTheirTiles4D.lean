/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
import Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D

/-!
# Separated products of smeared fields from the excess variance of their tiles

Namespace `Aperanton.SeparatedProductsOfSmearedFieldsFromTheExcessVarianceOfTheirTiles4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's lattice expectation `ymExpect4D` on the torus cut into closed tiles; the translate of a
configuration to a tile `tileShift` and the excess variance of a translate `excessTranslateVar`
(root 2309); channels of cells `IsCellChannel` and the sums `cellFieldSum` of a field over cells
with a test function (root 2311): the scalar field, the pseudoscalar field and the components of
the stress tensor.

## What it proves

1. `ymExpect4D_prod_sub_const_eq`: for regions such that each function and the plaquettes that read
   its region stay off the other regions, the mean of the product of the centred functions is the
   mean of the product of their centred conditional means.
2. `abs_ymExpect4D_prod_translate_sub_mean_le`, `abs_ymExpect4D_prod_family_sub_mean_le`:
   SEPARATED PRODUCTS. For one function in each of several different closed tiles, bounded by
   `K t`, with excess variance at least `-C t` on the events `E t` for the tilts of the size at
   most `1 / √(C t)`: the mean of the product of the centred functions is at most the product of
   the `2 * exp (-1/2) * √(C t)` plus the product of the `2 * K t` times the weight of the
   complement of the intersection of the events.
3. `cellFieldSum_local`, `cellFieldSum_tileShift`: a smeared field with its test function one cell
   away from the faces of the base tile reads only the closed base tile; its translate is the
   smeared field of the shifted cells.
4. `sum_cornerDiff_mul_prod`: SUMMATION BY PARTS ON A PRODUCT OF CHAINS: a function of several
   coordinates that vanishes past `M` is the sum over the corners of its mixed difference times
   the indicator of the box below the corner.
5. `abs_sum_mul_ymExpect4D_prod_le`: GENERAL TEST FUNCTIONS OF SEVERAL SEPARATED POINTS. For one
   point in each of several different tiles, a channel for each point and any function `g` of the
   points with its support in the cores of the tiles, the sum of `g` against the centred
   functions of the channels is at most the mixed variation of `g` times the bound of statement 2
   for the sums of the channels over boxes of the cores. No bound at a single site enters.
6. `threeChannels`: the scalar field, the pseudoscalar field and the components of the stress
   tensor have the three properties that statement 5 asks for.

## The row

`ymExpect4D_centred_prod_eq_annulusCondCentred_prod` (root 552) is the product law for fields at
single sites whose balls are disjoint; the bounds of products there ask for a bound of one
conditional mean at one site, of the order of the inverse fourth power of the radius. Here whole
smeared fields stand in the tiles, and what is asked is the excess variance of box sums, a number
of order one at every radius.

## The constants

For `g x = f (a * x)` with a smooth function `f` of `4 k` coordinates the mixed variation is a sum
of `4 k`-fold differences, each of the size `a ^ (4 k)` times the mixed derivative of `f`: it tends
to the integral of the size of that derivative and holds no power of the spacing `a`. For constant
fields every centred function is `0` and so is the left side.

## The controls

Without the centring statement 1 for one region reads the mean of a function, which is not bounded
by its excess variance. Two tiles that are equal put the square of one centred function on the left
side: at `C` small and `E` everything the right side tends to `0` and the variance does not.

## The field it works towards

The bound of the off-diagonal lattice functions at separated points of the second premise of
root 1594 and the joint clauses of the channels in its third premise, from the lower bound of the
excess conditional variance.

## The proofs

Statement 1: the product law of root 2295 at the functions less their constants. Statement 2: the
product bound of root 2309 at the first power on the intersection of the events, the bound by the
sizes off it. Statement 4: the shift of the sum by each corner of the unit cube; the alternating
sum of the indicators over the corners is the indicator of one point. Statement 5: the product of
sums is the sum over the points of the products, and statement 2 for each corner.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe Aperanton.RegionConditionalExpectation4D
open Aperanton.ContinuumO4Restoration4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D

namespace Aperanton.SeparatedProductsOfSmearedFieldsFromTheExcessVarianceOfTheirTiles4D

noncomputable section

/-! ## Section 1. Products of centred functions of separated regions -/

section Products

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The conditional mean of a function less a constant. -/
theorem regionCondExpect_sub_const {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    (c : ℝ) (W : Link4D N → G) :
    regionCondExpect G s β P (fun U ↦ Φ U - c) W = regionCondExpect G s β P Φ W - c := by
  have hν := isProbabilityMeasure_condLaw hs β P W
  have hi : Integrable (fun u : Subtype P → G ↦ Φ (patchLinks P u W)) (condLaw G s β P W) :=
    (hΦ.comp (continuous_patchLinks_left P W)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := integral_condLaw G s β P (fun U ↦ Φ U - c) W
  have h2 := integral_condLaw G s β P Φ W
  rw [← h1, ← h2, integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]

/-- **THE PRODUCT OF CENTRED FUNCTIONS OF SEPARATED REGIONS.** Every plaquette that reads the
    region `P i` lies in `Q i`, the function `Φ i` reads only `Q i`, and `Q j` holds no link of
    `P i` for `j ≠ i`: the mean of the product of the `Φ i - c i` is the mean of the product of
    their conditional means given the links outside the regions, less the `c i`. -/
theorem ymExpect4D_prod_sub_const_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ) {J : Type*}
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (Φ : J → (Link4D N → G) → ℝ) (hΦ : ∀ i, Continuous (Φ i)) (c : J → ℝ) (S : Finset J)
    (hPQ : ∀ i ∈ S, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ e, Q j e → ¬ P i e)
    (hloc : ∀ i ∈ S, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → Φ i U = Φ i V) :
    ymExpect4D G s β N (fun U ↦ ∏ i ∈ S, (Φ i U - c i)) =
      ymExpect4D G s β N (fun U ↦
        ∏ i ∈ S, (regionCondExpect G s β (P i) (Φ i) U - c i)) := by
  have h := ymExpect4D_mul_prod_regionCondExpect_eq hs β P Q (fun i U ↦ Φ i U - c i)
    (fun i ↦ (hΦ i).sub continuous_const) S hPQ hdisj
    (fun i hi U V hUV ↦ congrArg (fun x ↦ x - c i) (hloc i hi U V hUV)) (fun _ ↦ 1)
    continuous_const fun _ _ _ _ _ ↦ rfl
  simp only [one_mul, regionCondExpect_sub_const hs β _ (hΦ _)] at h
  exact h.symm

/-- The mean of a function bounded by `K` is at most the mean of its size on an event plus `K`
    times the weight of the complement of the event. -/
theorem abs_ymExpect4D_le_indicator_add {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) {E : Set (Link4D N → G)}
    (hE : MeasurableSet E) {K : ℝ} (hK : ∀ U, |f U| ≤ K) :
    |ymExpect4D G s β N f| ≤ ymExpect4D G s β N (E.indicator fun U ↦ |f U|) +
      K * ymExpect4D G s β N (Eᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have hν := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hi : Integrable (fun U ↦ |f U|) (wilsonLaw G s β N) :=
    hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (wilsonLaw G s β N) :=
    (integrable_const (1 : ℝ)).indicator hE.compl
  have hi' : Integrable (E.indicator fun U ↦ |f U|) (wilsonLaw G s β N) := hi.indicator hE
  rw [← integral_wilsonLaw, ← integral_wilsonLaw, ← integral_wilsonLaw, ← integral_const_mul,
    ← integral_add hi' (h1.const_mul K)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono hi (hi'.add (h1.const_mul K)) fun U ↦ ?_)
  change |f U| ≤ E.indicator (fun U ↦ |f U|) U + K * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U
  by_cases hU : U ∈ E
  · rw [Set.indicator_of_mem hU, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hU),
      mul_zero, add_zero]
  · rw [Set.indicator_of_notMem hU, Set.indicator_of_mem (Set.mem_compl hU), mul_one, zero_add]
    exact hK U

/-- A bound of a continuous function is a bound of its mean. -/
theorem abs_ymExpect4D_le_of_abs_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ U, |f U| ≤ K) :
    |ymExpect4D G s β N f| ≤ K := by
  have hν := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hi : Integrable (fun U ↦ |f U|) (wilsonLaw G s β N) :=
    hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_wilsonLaw]
  calc |∫ U, f U ∂(wilsonLaw G s β N)| ≤ ∫ U, |f U| ∂(wilsonLaw G s β N) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, K ∂(wilsonLaw G s β N) := integral_mono hi (integrable_const K) hK
    _ = K := by rw [integral_const, probReal_univ, one_smul]

end Products

/-! ## Section 2. Products of functions in disjoint closed tiles -/

section Tiles

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Group G] [∀ μ, NeZero (N μ)] [∀ μ, NeZero (m μ)] in
theorem continuous_tileShift (L : ℕ) (t : ∀ κ, ZMod (m κ)) :
    Continuous (tileShift L t : (Link4D N → G) → Link4D N → G) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- **SEPARATED PRODUCTS OF FUNCTIONS OF CLOSED TILES.** For every tile `t` of `B` let `F t` be a
    continuous function of the links of the closed base tile with `|F t| ≤ K t`, let the region
    `P t` lie in the interior of the tile `t`, and on the event `E t` let the excess variance of
    the translate of `F t` be at least `-C t` for the tilts of the size at most `1 / √(C t)`. The
    mean of the product of the centred translates is at most the product of the
    `2 * exp (-1/2) * √(C t)` plus the product of the `2 * K t` times the weight of the
    complement of the intersection of the events. -/
theorem abs_ymExpect4D_prod_translate_sub_mean_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (hP : ∀ t ∈ B, ∀ e, P t e → innerTileLinkAt L t e)
    (F : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hF : ∀ t, Continuous (F t))
    (hF_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      F t U = F t V)
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (hE : ∀ t ∈ B, MeasurableSet (E t))
    (C K : (∀ κ, ZMod (m κ)) → ℝ) (hC : ∀ t ∈ B, 0 < C t)
    (hK : ∀ t ∈ B, ∀ U, |F t U| ≤ K t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ (Real.sqrt (C t))⁻¹ →
      -C t ≤ excessTranslateVar s β (P t) m L t (F t) r W) :
    |ymExpect4D G s β N fun U ↦
        ∏ t ∈ B, (F t (tileShift L t U) - ymExpect4D G s β N (F t))| ≤
      ∏ t ∈ B, (2 * Real.exp (-(1 / 2)) * Real.sqrt (C t)) +
        (∏ t ∈ B, 2 * K t) *
          ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have hLN : ∀ μ, L < N μ := fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))
  have hshift : ∀ t, Continuous fun U : Link4D N → G ↦ F t (tileShift L t U) := fun t ↦
    (hF t).comp (continuous_tileShift L t)
  have hE' : MeasurableSet {W : Link4D N → G | ∀ t ∈ B, W ∈ E t} := by
    have e : {W : Link4D N → G | ∀ t ∈ B, W ∈ E t} = ⋂ t ∈ B, E t := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    exact Finset.measurableSet_biInter B hE
  have hprod : Continuous fun U : Link4D N → G ↦
      ∏ t ∈ B, centredTranslateMean s β (P t) L t (F t) U :=
    continuous_finsetProd _ fun t _ ↦
      ((continuous_regionCondExpect G hs β (P t) (hshift t)).2).sub continuous_const
  have h0 : ymExpect4D G s β N (fun U ↦
        ∏ t ∈ B, (F t (tileShift L t U) - ymExpect4D G s β N (F t))) =
      ymExpect4D G s β N (fun U ↦ ∏ t ∈ B, centredTranslateMean s β (P t) L t (F t) U) :=
    ymExpect4D_prod_sub_const_eq hs β P (fun t ↦ closedTileLinkAt L t)
      (fun t U ↦ F t (tileShift L t U)) hshift (fun t ↦ ymExpect4D G s β N (F t)) B
      (fun t ht p hp ↦ plaqInside_closed_of_reads_inner p (plaqReads_mono (hP t ht) hp))
      (fun t ht _ _ hne e he hPe ↦ not_inner_of_closed hN hne he (hP t ht e hPe))
      (fun t _ U V hUV ↦ by
        rw [← parityFlip_tilePull_self, ← parityFlip_tilePull_self]
        exact hF_loc t _ _ (parityFlip_congr_closed hLN (tilePull_congr_closed hLN hUV)))
  have hbd : ∀ U : Link4D N → G,
      |∏ t ∈ B, centredTranslateMean s β (P t) L t (F t) U| ≤ ∏ t ∈ B, 2 * K t := by
    intro U
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun t _ ↦ abs_nonneg _) fun t ht ↦ ?_
    have h1 := abs_regionCondExpect_le G hs β (P t) (hshift t) (fun V ↦ hK t ht _) U
    have h2 := abs_ymExpect4D_le_of_abs_le (N := N) hs β (hF t) (hK t ht)
    refine (abs_sub _ _).trans ?_
    linarith
  rw [h0]
  refine (abs_ymExpect4D_le_indicator_add hs β hprod hE' hbd).trans (add_le_add ?_ le_rfl)
  have e : ({W : Link4D N → G | ∀ t ∈ B, W ∈ E t}.indicator fun U ↦
        |∏ t ∈ B, centredTranslateMean s β (P t) L t (F t) U|) =
      {W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦
        ∏ t ∈ B, |centredTranslateMean s β (P t) L t (F t) W| :=
    congrArg _ (funext fun U ↦ Finset.abs_prod _ _)
  rw [e]
  refine (ymExpect4D_indicator_prod_abs_translate_channel_le hN hm hs hs_conj hs_inv β B P hP
    F hF hF_loc E (fun t ↦ (Real.sqrt (C t))⁻¹) C
    (fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) hV
    (fun t ↦ centredTranslateMean s β (P t) L t (F t)) (fun t ↦ Real.sqrt (C t)) (fun _ ↦ 1)
    (fun t _ ↦ Real.sqrt_nonneg _) fun t ht W _ ↦ ?_).trans
      (le_of_eq (Finset.prod_congr rfl fun t ht ↦ ?_))
  · rw [pow_one, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hC t ht)).ne']
  · have hsq : C t * (Real.sqrt (C t))⁻¹ ^ 2 / 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (hC t ht).le, mul_inv_cancel₀ (hC t ht).ne']
    have hexp : Real.exp (-(1 / 2)) = (Real.exp 1)⁻¹ * Real.exp (1 / 2) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      norm_num
    rw [hsq, hexp, pow_one, Nat.cast_one, one_div]
    ring

/-- **THE SAME FOR A FAMILY OF PAIRWISE DIFFERENT TILES** `τ i`, one function `F i` for each. -/
theorem abs_ymExpect4D_prod_family_sub_mean_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {J : Type*} [Fintype J] {τ : J → ∀ κ, ZMod (m κ)} (hτ : Injective τ)
    (F : J → (Link4D N → G) → ℝ) (hF : ∀ i, Continuous (F i))
    (hF_loc : ∀ i (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      F i U = F i V)
    (E : J → Set (Link4D N → G)) (hE : ∀ i, MeasurableSet (E i)) (C K : J → ℝ)
    (hC : ∀ i, 0 < C i) (hK : ∀ i U, |F i U| ≤ K i)
    (hV : ∀ i, ∀ W ∈ E i, ∀ r, |r| ≤ (Real.sqrt (C i))⁻¹ →
      -C i ≤ excessTranslateVar s β (innerTileLinkAt L (τ i)) m L (τ i) (F i) r W) :
    |ymExpect4D G s β N fun U ↦
        ∏ i, (F i (tileShift L (τ i) U) - ymExpect4D G s β N (F i))| ≤
      ∏ i, (2 * Real.exp (-(1 / 2)) * Real.sqrt (C i)) +
        (∏ i, 2 * K i) *
          ymExpect4D G s β N ({W | ∀ i, W ∈ E i}ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  classical
  have h := abs_ymExpect4D_prod_translate_sub_mean_le hN hm hs hs_conj hs_inv β
    (Finset.univ.map ⟨τ, hτ⟩) (fun t ↦ innerTileLinkAt L t) (fun _ _ _ h ↦ h)
    (extend τ F fun _ _ ↦ 0)
    (fun t ↦ by
      by_cases ht : ∃ i, τ i = t
      · obtain ⟨i, rfl⟩ := ht
        rw [hτ.extend_apply]
        exact hF i
      · rw [extend_apply' _ _ _ ht]
        exact continuous_const)
    (fun t U V hUV ↦ by
      by_cases ht : ∃ i, τ i = t
      · obtain ⟨i, rfl⟩ := ht
        rw [hτ.extend_apply]
        exact hF_loc i U V hUV
      · rw [extend_apply' _ _ _ ht])
    (extend τ E fun _ ↦ Set.univ)
    (fun t ht ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      change MeasurableSet (extend τ E (fun _ ↦ Set.univ) (τ i))
      rw [hτ.extend_apply]
      exact hE i)
    (extend τ C fun _ ↦ 1) (extend τ K fun _ ↦ 0)
    (fun t ht ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      change 0 < extend τ C (fun _ ↦ 1) (τ i)
      rw [hτ.extend_apply]
      exact hC i)
    (fun t ht U ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      change |extend τ F (fun _ _ ↦ 0) (τ i) U| ≤ extend τ K (fun _ ↦ 0) (τ i)
      rw [hτ.extend_apply, hτ.extend_apply]
      exact hK i U)
    (fun t ht W hW r hr ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      change W ∈ extend τ E (fun _ ↦ Set.univ) (τ i) at hW
      change |r| ≤ (Real.sqrt (extend τ C (fun _ ↦ 1) (τ i)))⁻¹ at hr
      change -extend τ C (fun _ ↦ 1) (τ i) ≤ excessTranslateVar s β
        (innerTileLinkAt L (τ i)) m L (τ i) (extend τ F (fun _ _ ↦ 0) (τ i)) r W
      rw [hτ.extend_apply] at hW hr
      rw [hτ.extend_apply, hτ.extend_apply]
      exact hV i W hW r hr)
  have hset : {W : Link4D N → G | ∀ t ∈ Finset.univ.map ⟨τ, hτ⟩,
      W ∈ extend τ E (fun _ ↦ Set.univ) t} = {W | ∀ i, W ∈ E i} := by
    ext W
    simp only [Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_univ, true_and,
      Embedding.coeFn_mk, forall_exists_index, forall_apply_eq_imp_iff, hτ.extend_apply]
  rw [hset] at h
  simpa only [Finset.prod_map, Embedding.coeFn_mk, hτ.extend_apply] using h

end Tiles

/-! ## Section 3. Smeared fields of cells -/

section Cells

variable {m N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- A coordinate one step from a coordinate `a` with `1 ≤ a` and `a + 1 < L` is below `L`. -/
theorem val_lt_of_near {M L : ℕ} [NeZero M] (hLM : L ≤ M) {a b : ZMod M} {k : ℤ}
    (hk : |k| ≤ 1) (hb : b = a + (k : ZMod M)) (h1 : 1 ≤ a.val) (h2 : a.val + 1 < L) :
    b.val < L := by
  have ha : ((a.val : ℕ) : ZMod M) = a := ZMod.natCast_zmod_val a
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have key : ∃ c : ℕ, c < L ∧ b = (c : ZMod M) := by
    have h3 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases h3 with rfl | rfl | rfl
    · refine ⟨a.val - 1, by omega, ?_⟩
      rw [hb, Nat.cast_sub h1, ha, Int.cast_neg, Int.cast_one, Nat.cast_one, sub_eq_add_neg]
    · refine ⟨a.val, by omega, ?_⟩
      rw [hb, ha, Int.cast_zero, add_zero]
    · refine ⟨a.val + 1, h2, ?_⟩
      rw [hb, Nat.cast_add, ha, Int.cast_one, Nat.cast_one]
  obtain ⟨c, hc, rfl⟩ := key
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hc hLM)]

/-- **A SMEARED FIELD WHOSE TEST FUNCTION LIVES IN THE BASE TILE, ONE CELL AWAY FROM ITS FACES,
    READS ONLY THE CLOSED BASE TILE**, for a field that reads the links within one step. -/
theorem cellFieldSum_local {G : Type*} {L : ℕ} (hLN : ∀ μ, L < N μ)
    {O : Site4D N → (Link4D N → G) → ℝ}
    (hO : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) → O x U = O x V)
    {f : Site4D N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ κ, 1 ≤ (x κ).val ∧ (x κ).val + 1 < L)
    (U V : Link4D N → G) (hUV : ∀ e, closedTileLink L e → U e = V e) :
    cellFieldSum O f U = cellFieldSum O f V := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f x = 0
  · rw [hx, zero_mul, zero_mul]
  · refine congrArg (f x * ·) (hO x U V fun e he ↦ hUV e ?_)
    obtain ⟨k, hk, hy⟩ := he
    have h : ∀ κ, (e.1 κ).val < L := fun κ ↦
      val_lt_of_near (hLN κ).le (hk κ) (hy κ) (hf x hx κ).1 (hf x hx κ).2
    exact ⟨fun κ ↦ (h κ).le, h e.2⟩

/-- The translate of a smeared field of a channel is the smeared field of the shifted cells. -/
theorem cellFieldSum_tileShift {G : Type*} [Group G] [MeasurableSpace G] (L : ℕ)
    {σ : Fin 4 → ℝ} {O : Site4D N → (Link4D N → G) → ℝ} (hO : IsCellChannel σ O)
    (f : Site4D N → ℝ) (t : ∀ κ, ZMod (m κ)) (U : Link4D N → G) :
    cellFieldSum O f (tileShift L t U) =
      ∑ x : Site4D N, f x * O (fun κ ↦ tileOff (N κ) L (t κ) + x κ) U := by
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (f x * ·) ?_
  have h := hO.shift (fun κ ↦ tileOff (N κ) L (t κ) + x κ)
    (fun κ ↦ -tileOff (N κ) L (t κ)) U
  rw [← tileShift_eq_shiftConfig] at h
  rw [← h]
  refine congrArg (fun y ↦ O y (tileShift L t U)) (funext fun κ ↦ ?_)
  rw [Pi.add_apply]
  ring

theorem continuous_cellFieldSum {G : Type*} [TopologicalSpace G]
    {O : Site4D N → (Link4D N → G) → ℝ} (hO : ∀ x, Continuous (O x)) (f : Site4D N → ℝ) :
    Continuous (cellFieldSum O f) :=
  continuous_finsetSum _ fun x _ ↦ continuous_const.mul (hO x)

/-- The size of a smeared field is at most the sum of the sizes of the test function times the
    size of the field. -/
theorem abs_cellFieldSum_le {G : Type*} {O : Site4D N → (Link4D N → G) → ℝ} {b : ℝ}
    (hO : ∀ x U, |O x U| ≤ b) (f : Site4D N → ℝ) (U : Link4D N → G) :
    |cellFieldSum O f U| ≤ (∑ x : Site4D N, |f x|) * b := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hO x U) (abs_nonneg _)

end Cells

/-! ## Section 4. Summation by parts on a product of chains -/

section Parts

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mixed difference of `g` at `y`: the alternating sum over the corners of the unit cube
    at `y`. -/
def cornerDiff (g : (I → ℕ) → ℝ) (y : I → ℕ) : ℝ :=
  ∑ ε : I → Bool, (∏ i, if ε i then (-1 : ℝ) else 1) * g fun i ↦ y i + if ε i then 1 else 0

/-- The shift by a corner of the unit cube, for a function that vanishes past `M`. -/
theorem sum_shift_corner (M : ℕ) (g : (I → ℕ) → ℝ) (hg : ∀ y, (∃ i, M ≤ y i) → g y = 0)
    (x : I → ℕ) (ε : I → Bool) :
    ∑ y ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
        (g fun i ↦ y i + if ε i then 1 else 0) * ∏ i, (if x i ≤ y i then (1 : ℝ) else 0) =
      ∑ z ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
        g z * ∏ i, (if x i + (if ε i then 1 else 0) ≤ z i then (1 : ℝ) else 0) := by
  have hval : ∀ y : I → ℕ, (∏ i, (if x i ≤ y i then (1 : ℝ) else 0)) =
      ∏ i, (if x i + (if ε i then 1 else 0) ≤ y i + (if ε i then 1 else 0)
        then (1 : ℝ) else 0) := fun y ↦
    Finset.prod_congr rfl fun i _ ↦ by simp only [add_le_add_iff_right]
  refine Finset.sum_bij_ne_zero (fun y _ _ i ↦ y i + if ε i then 1 else 0) ?_ ?_ ?_ ?_
  · intro y _ hy
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
    by_contra hi
    exact hy (by rw [hg _ ⟨i, not_lt.mp hi⟩, zero_mul])
  · intro y _ _ y' _ _ h
    funext i
    exact Nat.add_right_cancel (congrFun h i)
  · intro z hz hz'
    have hle : ∀ i, x i + (if ε i then 1 else 0) ≤ z i := by
      by_contra hcon
      obtain ⟨i, hi⟩ := not_forall.mp hcon
      exact hz' (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero])
    have hsub : (fun i ↦ (z i - if ε i then 1 else 0) + if ε i then 1 else 0) = z :=
      funext fun i ↦ Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hle i))
    refine ⟨fun i ↦ z i - if ε i then 1 else 0, ?_, ?_, hsub⟩
    · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp (Fintype.mem_piFinset.mp hz i)))
    · rw [hval, hsub]
      have e : (fun i ↦ (z i - if ε i then 1 else 0) + if ε i then 1 else 0) = z := hsub
      simp only [congrFun e]
      exact hz'
  · intro y _ _
    rw [hval]

/-- **SUMMATION BY PARTS ON A PRODUCT OF CHAINS.** A function that vanishes when a coordinate is
    at least `M` is the sum over the corners `y` of its mixed difference at `y` times the
    indicator of the box below `y`. -/
theorem sum_cornerDiff_mul_prod (M : ℕ) (g : (I → ℕ) → ℝ)
    (hg : ∀ y, (∃ i, M ≤ y i) → g y = 0) (x : I → ℕ) :
    ∑ y ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
      cornerDiff g y * ∏ i, (if x i ≤ y i then (1 : ℝ) else 0) = g x := by
  have hdelta : ∀ z : I → ℕ, ∑ ε : I → Bool, (∏ i, if ε i then (-1 : ℝ) else 1) *
      ∏ i, (if x i + (if ε i then 1 else 0) ≤ z i then (1 : ℝ) else 0) =
        if x = z then 1 else 0 := by
    intro z
    have h1 : ∀ ε : I → Bool, (∏ i, if ε i then (-1 : ℝ) else 1) *
        ∏ i, (if x i + (if ε i then 1 else 0) ≤ z i then (1 : ℝ) else 0) =
        ∏ i, (if ε i then (-1 : ℝ) else 1) *
          (if x i + (if ε i then 1 else 0) ≤ z i then (1 : ℝ) else 0) := fun ε ↦
      Finset.prod_mul_distrib.symm
    have h2 := Finset.prod_univ_sum (fun _ : I ↦ (Finset.univ : Finset Bool))
      fun (i : I) (b : Bool) ↦ (if b then (-1 : ℝ) else 1) *
        (if x i + (if b then 1 else 0) ≤ z i then (1 : ℝ) else 0)
    rw [Fintype.piFinset_univ] at h2
    rw [Finset.sum_congr rfl fun ε _ ↦ h1 ε, ← h2]
    have h3 : ∀ i, ∑ b : Bool, (if b then (-1 : ℝ) else 1) *
        (if x i + (if b then 1 else 0) ≤ z i then (1 : ℝ) else 0) =
          if x i = z i then 1 else 0 := by
      intro i
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, one_mul]
      split_ifs <;> first | omega | norm_num
    rw [Finset.prod_congr rfl fun i _ ↦ h3 i]
    by_cases hxz : x = z
    · rw [ite_eq_left hxz]
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (congrFun hxz i)
    · rw [ite_eq_right hxz]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxz
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  calc ∑ y ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
        cornerDiff g y * ∏ i, (if x i ≤ y i then (1 : ℝ) else 0)
      = ∑ ε : I → Bool, (∏ i, if ε i then (-1 : ℝ) else 1) *
          ∑ y ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
            (g fun i ↦ y i + if ε i then 1 else 0) *
              ∏ i, (if x i ≤ y i then (1 : ℝ) else 0) := by
        simp only [cornerDiff, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
    _ = ∑ ε : I → Bool, (∏ i, if ε i then (-1 : ℝ) else 1) *
          ∑ z ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
            g z * ∏ i, (if x i + (if ε i then 1 else 0) ≤ z i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun ε _ ↦ by rw [sum_shift_corner M g hg x ε]
    _ = ∑ z ∈ Fintype.piFinset fun _ : I ↦ Finset.range M,
          g z * if x = z then 1 else 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← hdelta z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ε _ ↦ mul_left_comm _ _ _
    _ = g x := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        split_ifs with hx
        · rfl
        · refine (hg x ?_).symm
          by_contra hcon
          refine hx (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_)
          by_contra hi
          exact hcon ⟨i, not_lt.mp hi⟩

end Parts

/-! ## Section 5. General test functions of several separated points -/

section General

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {J : Type*} [Fintype J] [DecidableEq J]

/-- The indicator of the box of the sites whose coordinates lie between `c` and `b κ`. -/
def boxTest (c : ℕ) (b : Fin 4 → ℕ) (z : Site4D N) : ℝ :=
  ∏ κ, if c ≤ (z κ).val ∧ (z κ).val ≤ b κ then 1 else 0

omit [∀ μ, NeZero (N μ)] in
theorem boxTest_ne_zero {c : ℕ} {b : Fin 4 → ℕ} {z : Site4D N} (h : boxTest c b z ≠ 0)
    (κ : Fin 4) : c ≤ (z κ).val ∧ (z κ).val ≤ b κ := by
  by_contra hκ
  exact h (Finset.prod_eq_zero (Finset.mem_univ κ) (ite_eq_right hκ))

/-- A function of several sites read in the coordinates below `M`, and `0` past `M`. -/
def coordFn (M : ℕ) (g : (J → Site4D N) → ℝ) (y : J × Fin 4 → ℕ) : ℝ :=
  if ∀ p, y p < M then g fun i κ ↦ (y (i, κ) : ZMod (N κ)) else 0

/-- The sum of the sizes of the mixed differences of a function of several sites, one difference
    in each of the four coordinates of each of the sites. -/
def mixedVariation (M : ℕ) (g : (J → Site4D N) → ℝ) : ℝ :=
  ∑ y ∈ Fintype.piFinset fun _ : J × Fin 4 ↦ Finset.range M, |cornerDiff (coordFn M g) y|

/-- **A FUNCTION OF SEVERAL SITES WITH ITS SUPPORT IN THE CORE IS A SUPERPOSITION OF PRODUCTS OF
    INDICATORS OF BOXES** whose lower corner is the lower corner of the core. -/
theorem eq_sum_cornerDiff_mul_boxTest {c M : ℕ} (g : (J → Site4D N) → ℝ)
    (hg : ∀ x, g x ≠ 0 → ∀ i κ, c ≤ (x i κ).val ∧ (x i κ).val < M) (x : J → Site4D N) :
    g x = ∑ y ∈ Fintype.piFinset fun _ : J × Fin 4 ↦ Finset.range M,
      cornerDiff (coordFn M g) y * ∏ i, boxTest c (fun κ ↦ y (i, κ)) (x i) := by
  have hzero : ∀ y : J × Fin 4 → ℕ, (∃ p, M ≤ y p) → coordFn M g y = 0 := by
    rintro y ⟨p, hp⟩
    exact ite_eq_right fun h ↦ absurd (h p) (not_lt.mpr hp)
  have h := sum_cornerDiff_mul_prod M (coordFn M g) hzero fun p ↦ (x p.1 p.2).val
  by_cases hx : ∀ i κ, c ≤ (x i κ).val
  · have e : ∀ y : J × Fin 4 → ℕ, ∏ i, boxTest c (fun κ ↦ y (i, κ)) (x i) =
        ∏ p : J × Fin 4, (if (x p.1 p.2).val ≤ y p then (1 : ℝ) else 0) := by
      intro y
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun κ _ ↦ ?_
      simp only [hx i κ, true_and]
    simp only [e]
    rw [h]
    by_cases hM : ∀ p : J × Fin 4, (x p.1 p.2).val < M
    · rw [coordFn, ite_eq_left hM]
      refine congrArg g (funext fun i ↦ funext fun κ ↦ ?_)
      exact (ZMod.natCast_zmod_val (x i κ)).symm
    · rw [coordFn, ite_eq_right hM]
      by_contra hne
      exact hM fun p ↦ (hg x hne p.1 p.2).2
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    obtain ⟨κ, hκ⟩ := not_forall.mp hi
    have h0 : ∀ y : J × Fin 4 → ℕ, ∏ i, boxTest c (fun κ ↦ y (i, κ)) (x i) = 0 := fun y ↦
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        by_contra hne
        exact hκ (boxTest_ne_zero hne κ).1)
    simp only [h0, mul_zero, Finset.sum_const_zero]
    by_contra hne
    exact hκ (hg x hne i κ).1

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

theorem ymExpect4D_sum_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) {A : Type*} (S : Finset A)
    (w : A → ℝ) (f : A → (Link4D N → G) → ℝ) (hf : ∀ a, Continuous (f a)) :
    ymExpect4D G s β N (fun U ↦ ∑ a ∈ S, w a * f a U) =
      ∑ a ∈ S, w a * ymExpect4D G s β N (f a) := by
  have hν := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have h := integral_finsetSum (μ := wilsonLaw G s β N) S (f := fun a U ↦ w a * f a U)
    fun a _ ↦ (continuous_const.mul (hf a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_wilsonLaw] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, integral_wilsonLaw]

omit [T2Space G] [SecondCountableTopology G] [∀ μ, NeZero (m μ)] in
/-- The product of the centred translates of smeared fields is the sum over the sites of the
    product of the test functions times the product of the centred fields. -/
theorem prod_cellFieldSum_sub (s : G → ℝ) (β : ℝ) {σ : J → Fin 4 → ℝ}
    {O : J → Site4D N → (Link4D N → G) → ℝ} (hO : ∀ i, IsCellChannel (σ i) (O i))
    (f : J → Site4D N → ℝ) (τ : J → ∀ κ, ZMod (m κ))
    (hmean : ∀ i, ymExpect4D G s β N (cellFieldSum (O i) (f i)) =
      ∑ x, f i x * ymExpect4D G s β N (O i x)) (U : Link4D N → G) :
    ∏ i, (cellFieldSum (O i) (f i) (tileShift L (τ i) U) -
        ymExpect4D G s β N (cellFieldSum (O i) (f i))) =
      ∑ x : J → Site4D N, (∏ i, f i (x i)) *
        ∏ i, (O i (fun κ ↦ tileOff (N κ) L (τ i κ) + x i κ) U -
          ymExpect4D G s β N (O i (x i))) := by
  have h1 : ∀ i, cellFieldSum (O i) (f i) (tileShift L (τ i) U) -
      ymExpect4D G s β N (cellFieldSum (O i) (f i)) =
      ∑ x : Site4D N, f i x * (O i (fun κ ↦ tileOff (N κ) L (τ i κ) + x κ) U -
        ymExpect4D G s β N (O i x)) := by
    intro i
    rw [cellFieldSum_tileShift L (hO i), hmean i, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (mul_sub _ _ _).symm
  rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_mul_distrib

/-- **GENERAL TEST FUNCTIONS OF SEVERAL SEPARATED POINTS, WITH NO BOUND AT A SINGLE SITE.** One
    point in each of the pairwise different tiles `τ i`, a channel `O i` for each point, and a
    function `g` of the points with its support in the cores `[c, M)⁴` of the tiles. If on the
    events `E i` the excess variance of the sums of `O i` over the boxes with the lower corner `c`
    in the core is at least `-C i`, the sum of `g` against the centred functions of the channels
    at the points is at most the mixed variation of `g` times the bound for the products of
    box sums. -/
theorem abs_sum_mul_ymExpect4D_prod_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {τ : J → ∀ κ, ZMod (m κ)} (hτ : Injective τ)
    {c M : ℕ} (hc : 1 ≤ c) (hML : M < L) {σ : J → Fin 4 → ℝ}
    {O : J → Site4D N → (Link4D N → G) → ℝ} (hO : ∀ i, IsCellChannel (σ i) (O i))
    (hO_cont : ∀ i x, Continuous (O i x))
    (hO_loc : ∀ i (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) → O i x U = O i x V)
    (E : J → Set (Link4D N → G)) (hE : ∀ i, MeasurableSet (E i)) (C K : J → ℝ)
    (hC : ∀ i, 0 < C i)
    (hK : ∀ i (b : Fin 4 → ℕ), (∀ κ, b κ < M) → ∀ U,
      |cellFieldSum (O i) (boxTest c b) U| ≤ K i)
    (hV : ∀ i (b : Fin 4 → ℕ), (∀ κ, b κ < M) → ∀ W ∈ E i, ∀ r,
      |r| ≤ (Real.sqrt (C i))⁻¹ → -C i ≤ excessTranslateVar s β (innerTileLinkAt L (τ i)) m L
        (τ i) (cellFieldSum (O i) (boxTest c b)) r W)
    (g : (J → Site4D N) → ℝ)
    (hg : ∀ x, g x ≠ 0 → ∀ i κ, c ≤ (x i κ).val ∧ (x i κ).val < M) :
    |∑ x : J → Site4D N, g x * ymExpect4D G s β N fun U ↦
        ∏ i, (O i (fun κ ↦ tileOff (N κ) L (τ i κ) + x i κ) U -
          ymExpect4D G s β N (O i (x i)))| ≤
      mixedVariation M g * (∏ i, (2 * Real.exp (-(1 / 2)) * Real.sqrt (C i)) +
        (∏ i, 2 * K i) *
          ymExpect4D G s β N ({W | ∀ i, W ∈ E i}ᶜ.indicator fun _ ↦ (1 : ℝ))) := by
  have hLN : ∀ μ, L < N μ := fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))
  have hcf : ∀ x : J → Site4D N, Continuous fun U : Link4D N → G ↦
      ∏ i, (O i (fun κ ↦ tileOff (N κ) L (τ i κ) + x i κ) U -
        ymExpect4D G s β N (O i (x i))) := fun x ↦
    continuous_finsetProd _ fun i _ ↦ (hO_cont i _).sub continuous_const
  have hmean : ∀ (i : J) (f : Site4D N → ℝ), ymExpect4D G s β N (cellFieldSum (O i) f) =
      ∑ x, f x * ymExpect4D G s β N (O i x) := fun i f ↦
    ymExpect4D_sum_mul hs β Finset.univ f (O i) (hO_cont i)
  -- the sum is a superposition of products of box sums
  have hsup : ∑ x : J → Site4D N, g x * ymExpect4D G s β N (fun U ↦
        ∏ i, (O i (fun κ ↦ tileOff (N κ) L (τ i κ) + x i κ) U -
          ymExpect4D G s β N (O i (x i)))) =
      ∑ y ∈ Fintype.piFinset fun _ : J × Fin 4 ↦ Finset.range M,
        cornerDiff (coordFn M g) y * ymExpect4D G s β N (fun U ↦
          ∏ i, (cellFieldSum (O i) (boxTest c fun κ ↦ y (i, κ)) (tileShift L (τ i) U) -
            ymExpect4D G s β N (cellFieldSum (O i) (boxTest c fun κ ↦ y (i, κ))))) := by
    have h1 : ∀ y : J × Fin 4 → ℕ, ymExpect4D G s β N (fun U ↦
          ∏ i, (cellFieldSum (O i) (boxTest c fun κ ↦ y (i, κ)) (tileShift L (τ i) U) -
            ymExpect4D G s β N (cellFieldSum (O i) (boxTest c fun κ ↦ y (i, κ))))) =
        ∑ x : J → Site4D N, (∏ i, boxTest c (fun κ ↦ y (i, κ)) (x i)) *
          ymExpect4D G s β N (fun U ↦
            ∏ i, (O i (fun κ ↦ tileOff (N κ) L (τ i κ) + x i κ) U -
              ymExpect4D G s β N (O i (x i)))) := by
      intro y
      rw [← ymExpect4D_sum_mul hs β Finset.univ _ _ hcf]
      exact congrArg (ymExpect4D G s β N) (funext fun U ↦
        prod_cellFieldSum_sub s β hO (fun i ↦ boxTest c fun κ ↦ y (i, κ)) τ
          (fun i ↦ hmean i _) U)
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [eq_sum_cornerDiff_mul_boxTest g hg x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
  rw [hsup, mixedVariation, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
  rw [abs_mul]
  have hyM : ∀ p, y p < M := fun p ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hy p)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine abs_ymExpect4D_prod_family_sub_mean_le hN hm hs hs_conj hs_inv β hτ
    (fun i ↦ cellFieldSum (O i) (boxTest c fun κ ↦ y (i, κ)))
    (fun i ↦ continuous_cellFieldSum (hO_cont i) _) (fun i U V hUV ↦ ?_) E hE C K hC
    (fun i ↦ hK i _ fun κ ↦ hyM (i, κ)) fun i ↦ hV i _ fun κ ↦ hyM (i, κ)
  refine cellFieldSum_local hLN (hO_loc i) (fun x hx κ ↦ ?_) U V hUV
  have h1 := boxTest_ne_zero hx κ
  have h2 := hyM (i, κ)
  exact ⟨hc.trans h1.1, by omega⟩

/-- The sum of the sizes of the indicator of a box in the core is at most `M ^ 4`. -/
theorem sum_abs_boxTest_le {c M : ℕ} {b : Fin 4 → ℕ} (hb : ∀ κ, b κ < M) :
    ∑ z : Site4D N, |boxTest c b z| ≤ (M : ℝ) ^ 4 := by
  have h0 : ∀ z : Site4D N, |boxTest c b z| = ∏ κ,
      (if c ≤ (z κ).val ∧ (z κ).val ≤ b κ then (1 : ℝ) else 0) := fun z ↦
    abs_of_nonneg (Finset.prod_nonneg fun κ _ ↦ by split_ifs <;> norm_num)
  have h1 := Finset.prod_univ_sum (fun κ : Fin 4 ↦ (Finset.univ : Finset (ZMod (N κ))))
    fun κ a ↦ (if c ≤ a.val ∧ a.val ≤ b κ then (1 : ℝ) else 0)
  rw [Fintype.piFinset_univ] at h1
  simp only [h0]
  rw [← h1]
  have h2 : ∀ κ : Fin 4, ∑ a : ZMod (N κ),
      (if c ≤ a.val ∧ a.val ≤ b κ then (1 : ℝ) else 0) ≤ (M : ℝ) := by
    intro κ
    rw [Finset.sum_boole]
    have h3 : (Finset.univ.filter fun a : ZMod (N κ) ↦ c ≤ a.val ∧ a.val ≤ b κ).card ≤
        (Finset.range M).card :=
      Finset.card_le_card_of_injOn ZMod.val
        (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
          (lt_of_le_of_lt (Finset.mem_filter.mp ha).2.2 (hb κ))))
        fun a _ a' _ h ↦ ZMod.val_injective (N κ) h
    rw [Finset.card_range] at h3
    exact_mod_cast h3
  calc ∏ κ : Fin 4, ∑ a : ZMod (N κ),
        (if c ≤ a.val ∧ a.val ≤ b κ then (1 : ℝ) else 0)
      ≤ ∏ _κ : Fin 4, (M : ℝ) := Finset.prod_le_prod₀
        (fun κ _ ↦ Finset.sum_nonneg fun a _ ↦ by split_ifs <;> norm_num) fun κ _ ↦ h2 κ
    _ = (M : ℝ) ^ 4 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [∀ μ, NeZero (N μ)] in
/-- **THE THREE CHANNELS HAVE THE PROPERTIES ASKED FOR**: the scalar field, the pseudoscalar field
    and the components of the stress tensor are channels of cells, continuous, and read the links
    within one step of the cell. -/
theorem threeChannels {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (O : Site4D N → (Link4D N → G) → ℝ)
    (hO : O = plaqCubeCellField s ∨ O = plaqDualPseudoscalarField s ∨
      ∃ α γ, O = plaqStressTensorField s α γ) :
    (∃ σ, IsCellChannel σ O) ∧ (∀ x, Continuous (O x)) ∧
      ∀ (x : Site4D N) (U V : Link4D N → G),
        (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) → O x U = O x V := by
  rcases hO with rfl | rfl | ⟨α, γ, rfl⟩
  · exact ⟨⟨_, isCellChannel_plaqCubeCellField hs_conj hs_inv⟩,
      fun x ↦ continuous_plaqCubeCellField hs x, plaqCubeCellField_local s⟩
  · exact ⟨⟨_, isCellChannel_plaqDualPseudoscalarField hs_conj hs_inv⟩,
      fun x ↦ continuous_plaqDualPseudoscalarField hs x, plaqDualPseudoscalarField_local s⟩
  · exact ⟨⟨_, isCellChannel_plaqStressTensorField hs_conj hs_inv α γ⟩,
      fun x ↦ continuous_plaqStressTensorField hs α γ x, plaqStressTensorField_local s α γ⟩

end General

end

end Aperanton.SeparatedProductsOfSmearedFieldsFromTheExcessVarianceOfTheirTiles4D
