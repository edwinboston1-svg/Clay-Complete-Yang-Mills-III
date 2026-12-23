/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D

/-!
# Reflection positivity of the tilted law at the faces of the tiles and its largest variance

Namespace
`Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's lattice expectation `ymExpect4D` on the torus cut into closed tiles, the copies
`tilePull` of a configuration, the sum of the copies `tileSum`, the mean under Wilson's law tilted
by a function `torusTiltMean`, its covariance `torusTiltCov` and the excess conditional variance
`excessCondVar`.

## What it proves

1. `ymExpect4D_cut_nonneg`: Wilson's law is reflection positive at every hyperplane `x μ = h`.
2. `exp_tileSum_eq`: the weight of the tilt by the sum of all copies of a function of the closed
   base tile is the weight of one half of the torus times its mirror image, at every face of the
   tiles.
3. `torusTiltMean_cut_nonneg`: THE TILTED LAW IS REFLECTION POSITIVE AT EVERY FACE OF THE TILES.
4. `two_mul_torusTiltCov_mirror_le`: THE MIRROR INEQUALITY OF THE VARIANCE: for two functions `A`
   and `B` of one half, twice the variance of `A` plus the mirror image of `B` is at most the sum
   of the variances of `A` and of `B`, each with its own mirror image added.
5. `torusTiltCov_arrangement_le`: for one function of the closed base tile at each tile, the
   variance of the sum is at most the mean over the tiles of the variances of the sums of all
   copies of the one function.
6. `torusTiltCov_combination_le`: THE SUM OF THE COPIES HAS THE LARGEST VARIANCE FOR ONE TILE: the
   variance of the combination of the copies of `H` with the numbers `r t` is at most the sum of
   the `r t ^ 2` times the variance for one tile of the sum of the copies: the largest eigenvalue
   of the matrix of the covariances of the copies is the one of the constant numbers.
7. `torusTiltCov_self_le`, `excessCondVar_le`: the covariances of `H` with its copies at the other
   tiles have a sum that is not negative; the excess conditional variance is at most the
   conditional variance less the variance of `H` under the tilted law.
8. `torusTiltMean_closed_tile_chessboard`: the chessboard of closed tiles under the tilted law.

## The row

The chessboard of closed tiles (`ymExpect4D_closed_tile_chessboard`) and the calibrated bounds
(roots 2292, 2295) hold under Wilson's law; the variance for one tile in them is that of the
tilted law. Here the tilted law itself is reflection positive at the faces of the tiles, and the
variance for one tile is compared with every other combination of the copies.

## The constants

No constant enters: for `r t = 1` at every tile statement 6 is an equality, and for one tile alone
it is statement 7.

## The controls

With the tilt over the copies of one half alone, the left side of statement 3 at `β = 0` is the
product of the mean of `F` and of the mean of `F` times the weight, for `F` that does not read the
links of the two planes: it is negative when these means have two signs. For a function that changes
its sign under the reflections, its translates in the place of its copies are the combination with
the signs of the parity of the tile: statement 6 bounds their variance by that of the copies.

## The field it works towards

The lower bound of the excess conditional variance that roots 2298, 2302 and 2314 ask for: the
first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of root 1594) and the joint
moment clause in the third premise of root 1594.

## The proofs

Statement 3: statement 2 and reflection positivity of Wilson's law for the function times the
weight of the half. Statement 4: the reflection positivity of the difference `A - B` less its mean.
Statement 5: the iteration of statement 4 over the four axes and all the faces, by the arrangement
bound of the chessboard at the exponential of the variance. Statement 8: the chessboard under
Wilson's law for the functions times the weight of their tile.
-/

open Function
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeGroup4D
open Aperanton.Peristrophe Aperanton.MultiFunctionSlabChessboardJointBound4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
open Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D

namespace Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-! ## Section 1. Reflection positivity at any hyperplane -/

/-- **REFLECTION POSITIVITY OF WILSON'S LAW AT ANY HYPERPLANE** `x μ = h`. -/
theorem ymExpect4D_cut_nonneg (μ : Fin 4) {k : ℕ} (hNμ : N μ = 2 * k) (hk : 0 < k)
    (h : ZMod (N μ)) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAt μ k h e → U e = V e) → F U = F V) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (reflAtConf μ h U) * F U) := by
  have hagree : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLinkAxis μ k e → U e = V e) →
      ∀ e : Link4D N, ¬ isNegHalfLinkAt μ k h e →
        shiftConfig (axisSite μ h) U e = shiftConfig (axisSite μ h) V e := by
    rintro U V hUV ⟨x, ν⟩ he
    rw [shiftConfig_eq_sub, shiftConfig_eq_sub]
    refine hUV _ fun hneg ↦ he ?_
    change if ν = μ then k ≤ ((x - axisSite μ h) μ).val else
      k < ((x - axisSite μ h) μ).val at hneg
    rwa [sub_axisSite_apply] at hneg
  have hc : Continuous (shiftConfig (G := G) (axisSite μ h)) := continuous_shiftConfig_sub _
  have hrp := ymExpect4D_site_reflection_positive_axis G μ hNμ hk hs hs_conj hs_inv β
    (F := fun U ↦ F (shiftConfig (axisSite μ h) U)) (hF.comp hc)
    fun U V hUV ↦ hF_supp _ _ (hagree U V hUV)
  rw [← ymExpect4D_shiftConfig s β (axisSite μ h) (fun U ↦ F (reflAtConf μ h U) * F U)]
  refine le_of_le_of_eq hrp (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_))
  rw [reflAtConf_shiftConfig]

/-! ## Section 2. The weight of the tilt over one half of the torus -/

/-- A function that does not read the half of the torus behind the cut `c` of the axis `μ`. -/
def ReadsHalfFrom (n : Fin 4 → ℕ) (L : ℕ) (μ : Fin 4) (c : ZMod (m μ))
    (F : (Link4D N → G) → ℝ) : Prop :=
  ∀ U V : Link4D N → G,
    (∀ e : Link4D N, ¬ isNegHalfLinkAt μ (n μ * L) (tileOff (N μ) L c) e → U e = V e) →
      F U = F V

/-- The weight of the tilt over the tiles of the half from the cut `c` of the axis `μ`. -/
def halfWeight (n : Fin 4 → ℕ) (L : ℕ) (μ : Fin 4) (c : ZMod (m μ)) (H : (Link4D N → G) → ℝ)
    (a : ℝ) (U : Link4D N → G) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : (∀ κ, ZMod (m κ)) ↦ (t μ - c).val < n μ),
    Real.exp (a * H (tilePull L t U))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
theorem continuous_halfWeight (μ : Fin 4) (c : ZMod (m μ)) {H : (Link4D N → G) → ℝ}
    (hH : Continuous H) (a : ℝ) : Continuous (halfWeight n L μ c H a) :=
  continuous_finsetProd _ fun t _ ↦ continuous_exp_mul (hH.comp (continuous_tilePull L t)) a

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem halfWeight_reads (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) (μ : Fin 4)
    (c : ZMod (m μ)) {H : (Link4D N → G) → ℝ}
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) : ReadsHalfFrom n L μ c (halfWeight n L μ c H a) := fun U V hUV ↦
  Finset.prod_congr rfl fun t ht ↦ by
    rw [hH_loc _ _ fun e he ↦ tilePull_agree hN hm (Finset.mem_filter.mp ht).2 hUV e he]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)] in
/-- **THE WEIGHT OF THE TILT IS THE WEIGHT OF ONE HALF TIMES ITS MIRROR IMAGE**, at every face of
    the tiles. -/
theorem exp_tileSum_eq (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) (μ : Fin 4)
    (c : ZMod (m μ)) (H : (Link4D N → G) → ℝ) (a : ℝ) (U : Link4D N → G) :
    Real.exp (a * tileSum G m L H U) =
      halfWeight n L μ c H a (reflAtConf μ (tileOff (N μ) L c) U) *
        halfWeight n L μ c H a U := by
  unfold tileSum halfWeight
  rw [Finset.mul_sum, Real.exp_sum, prod_mirror_split (r := mirrorTile μ c)
    (h := fun t : (∀ κ, ZMod (m κ)) ↦ (t μ - c).val < n μ) (mirrorTile_involutive μ c)
    fun t ↦ mirrorTile_half (hm μ) c t]
  simp only [tilePull_reflAtConf hN fun μ ↦ ⟨n μ, hm μ⟩]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)] in
theorem tileSum_reflAtConf (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) (μ : Fin 4)
    (c : ZMod (m μ)) (H : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    tileSum G m L H (reflAtConf μ (tileOff (N μ) L c) U) = tileSum G m L H U := by
  unfold tileSum
  rw [← Equiv.sum_comp (mirrorTile_involutive μ c).toPerm fun t ↦ H (tilePull L t U)]
  exact Finset.sum_congr rfl fun t _ ↦ congrArg H (tilePull_reflAtConf hN h2 μ c t U)

/-! ## Section 3. The tilted law is reflection positive -/

omit [T2Space G] in
/-- The tilted law does not change under the reflection at a face of the tiles. -/
theorem torusTiltMean_reflAtConf (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (H : (Link4D N → G) → ℝ) (a : ℝ) (μ : Fin 4) (c : ZMod (m μ))
    (Φ : (Link4D N → G) → ℝ) :
    torusTiltMean G s β (tileSum G m L H) a (fun U ↦ Φ (reflAtConf μ (tileOff (N μ) L c) U)) =
      torusTiltMean G s β (tileSum G m L H) a Φ := by
  have h := ymExpect4D_reflAtConf μ (tileOff (N μ) L c) hs_conj hs_inv β
    fun U ↦ Φ U * Real.exp (a * tileSum G m L H U)
  simp only [tileSum_reflAtConf hN h2] at h
  unfold torusTiltMean
  rw [h]

/-- **THE TILTED LAW IS REFLECTION POSITIVE AT EVERY FACE OF THE TILES.** Under Wilson's law
    tilted by `a` times the sum of all copies of a function of the closed base tile, the mean of a
    function of one half times its mirror image is not negative. -/
theorem torusTiltMean_cut_nonneg (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) (μ : Fin 4) (c : ZMod (m μ)) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_half : ReadsHalfFrom n L μ c F) :
    0 ≤ torusTiltMean G s β (tileSum G m L H) a
      (fun U ↦ F (reflAtConf μ (tileOff (N μ) L c) U) * F U) := by
  have hNμ : N μ = 2 * (n μ * L) := by
    rw [hN, hm]
    ring
  have hnL : 0 < n μ * L := by
    have := NeZero.pos (N μ)
    omega
  have h := ymExpect4D_cut_nonneg μ hNμ hnL (tileOff (N μ) L c) hs hs_conj hs_inv β
    (F := fun U ↦ F U * halfWeight n L μ c H a U) (hF.mul (continuous_halfWeight μ c hH a))
    fun U V hUV ↦ by rw [hF_half U V hUV, halfWeight_reads hN hm μ c hH_loc a U V hUV]
  unfold torusTiltMean
  refine div_nonneg (le_of_le_of_eq h (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)))
    (ymExpect4D_nonneg G hs β N fun U ↦ (Real.exp_pos _).le)
  rw [exp_tileSum_eq hN hm μ c H a U]
  ring

theorem torusTiltMean_add {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (r : ℝ) {Φ Ψ : (Link4D N → G) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    torusTiltMean G s β S r (fun U ↦ Φ U + Ψ U) =
      torusTiltMean G s β S r Φ + torusTiltMean G s β S r Ψ := by
  have h := torusTiltMean_sub hs β hS r hΦ (hΨ.neg)
  have h' := torusTiltMean_const_mul s β S r (-1) Ψ
  have e : (fun U : Link4D N → G ↦ -1 * Ψ U) = fun U ↦ -Ψ U := funext fun U ↦ neg_one_mul _
  have e' : (fun U : Link4D N → G ↦ Φ U - -Ψ U) = fun U ↦ Φ U + Ψ U :=
    funext fun U ↦ sub_neg_eq_add _ _
  rw [e] at h'
  change torusTiltMean G s β S r (fun U ↦ Φ U - -Ψ U) = _ - torusTiltMean G s β S r fun U ↦ -Ψ U
    at h
  rw [e', h'] at h
  rw [h]
  ring

/-- The second moment of a sum of two functions. -/
theorem torusTiltMean_sq_add {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (r : ℝ) {Φ Ψ : (Link4D N → G) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    torusTiltMean G s β S r (fun U ↦ (Φ U + Ψ U) * (Φ U + Ψ U)) =
      torusTiltMean G s β S r (fun U ↦ Φ U * Φ U) +
        2 * torusTiltMean G s β S r (fun U ↦ Φ U * Ψ U) +
          torusTiltMean G s β S r (fun U ↦ Ψ U * Ψ U) := by
  have e : (fun U : Link4D N → G ↦ (Φ U + Ψ U) * (Φ U + Ψ U)) =
      fun U ↦ (Φ U * Φ U + 2 * (Φ U * Ψ U)) + Ψ U * Ψ U := by
    funext U
    ring
  have h1 : torusTiltMean G s β S r (fun U ↦ (Φ U * Φ U + 2 * (Φ U * Ψ U)) + Ψ U * Ψ U) =
      torusTiltMean G s β S r (fun U ↦ Φ U * Φ U + 2 * (Φ U * Ψ U)) +
        torusTiltMean G s β S r (fun U ↦ Ψ U * Ψ U) :=
    torusTiltMean_add hs β hS r ((hΦ.mul hΦ).add (continuous_const.mul (hΦ.mul hΨ)))
      (hΨ.mul hΨ)
  have h2 : torusTiltMean G s β S r (fun U ↦ Φ U * Φ U + 2 * (Φ U * Ψ U)) =
      torusTiltMean G s β S r (fun U ↦ Φ U * Φ U) +
        torusTiltMean G s β S r (fun U ↦ 2 * (Φ U * Ψ U)) :=
    torusTiltMean_add hs β hS r (hΦ.mul hΦ) (continuous_const.mul (hΦ.mul hΨ))
  rw [e, h1, h2, torusTiltMean_const_mul]

/-- **THE MIRROR INEQUALITY OF THE VARIANCE.** For two functions `A`, `B` of the half from the cut,
    under the tilted law twice the variance of `A` plus the mirror image of `B` is at most the sum
    of the variances of `A` and of `B`, each with its own mirror image added. -/
theorem two_mul_torusTiltCov_mirror_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) (μ : Fin 4) (c : ZMod (m μ)) {A B : (Link4D N → G) → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hA_half : ReadsHalfFrom n L μ c A) (hB_half : ReadsHalfFrom n L μ c B)
    (θ : (Link4D N → G) → Link4D N → G) (hθ : θ = reflAtConf μ (tileOff (N μ) L c)) :
    2 * torusTiltCov s β (tileSum G m L H) a (fun U ↦ B (θ U) + A U) (fun U ↦ B (θ U) + A U) ≤
      torusTiltCov s β (tileSum G m L H) a (fun U ↦ A (θ U) + A U) (fun U ↦ A (θ U) + A U) +
        torusTiltCov s β (tileSum G m L H) a (fun U ↦ B (θ U) + B U)
          fun U ↦ B (θ U) + B U := by
  have h2 : ∀ μ, 2 ∣ m μ := fun μ ↦ ⟨n μ, hm μ⟩
  have hS : Continuous (tileSum G m L H) := continuous_tileSum hH
  have hθc : Continuous θ := by
    rw [hθ]
    refine continuous_pi fun e ↦ ?_
    by_cases he : e.2 = μ
    · have e1 : (fun U : Link4D N → G ↦ reflAtConf μ (tileOff (N μ) L c) U e) = fun U ↦
          (U (update e.1 μ (2 * tileOff (N μ) L c - e.1 μ - 1), μ))⁻¹ :=
        funext fun U ↦ ite_eq_left he
      rw [e1]
      exact (continuous_apply _).inv
    · have e1 : (fun U : Link4D N → G ↦ reflAtConf μ (tileOff (N μ) L c) U e) = fun U ↦
          U (update e.1 μ (2 * tileOff (N μ) L c - e.1 μ), e.2) :=
        funext fun U ↦ ite_eq_right he
      rw [e1]
      exact continuous_apply _
  set E : ((Link4D N → G) → ℝ) → ℝ := torusTiltMean G s β (tileSum G m L H) a with hE
  have hinv : ∀ Φ : (Link4D N → G) → ℝ, E (fun U ↦ Φ (θ U)) = E Φ := fun Φ ↦ by
    rw [hθ]
    exact torusTiltMean_reflAtConf hN h2 hs_conj hs_inv β H a μ c Φ
  have hAθ : Continuous fun U ↦ A (θ U) := hA.comp hθc
  have hBθ : Continuous fun U ↦ B (θ U) := hB.comp hθc
  -- reflection positivity of the difference
  have hrp' : (E A - E B) ^ 2 ≤ E (fun U ↦ (A (θ U) - B (θ U)) * (A U - B U)) := by
    have h := torusTiltMean_cut_nonneg hN hm hs hs_conj hs_inv β hH hH_loc a μ c
      (F := fun U ↦ (A U - B U) - (E A - E B)) ((hA.sub hB).sub continuous_const)
      fun U V hUV ↦ by
        change A U - B U - (E A - E B) = A V - B V - (E A - E B)
        rw [hA_half U V hUV, hB_half U V hUV]
    rw [← hθ] at h
    set d : ℝ := E A - E B with hd
    have hDc : Continuous fun U ↦ A U - B U := hA.sub hB
    have hDθ : Continuous fun U ↦ A (θ U) - B (θ U) := hAθ.sub hBθ
    have e1 : E (fun U ↦ A U - B U) = d := torusTiltMean_sub hs β hS a hA hB
    have e2 : E (fun U ↦ A (θ U) - B (θ U)) = d := (hinv fun U ↦ A U - B U).trans e1
    have e3 : (fun U ↦ (A (θ U) - B (θ U) - d) * (A U - B U - d)) = fun U ↦
        ((A (θ U) - B (θ U)) * (A U - B U) - d * (A U - B U)) -
          (d * (A (θ U) - B (θ U)) - d * d) := by
      funext U
      ring
    have e4 : E (fun U ↦ ((A (θ U) - B (θ U)) * (A U - B U) - d * (A U - B U)) -
        (d * (A (θ U) - B (θ U)) - d * d)) =
        E (fun U ↦ (A (θ U) - B (θ U)) * (A U - B U) - d * (A U - B U)) -
          E (fun U ↦ d * (A (θ U) - B (θ U)) - d * d) :=
      torusTiltMean_sub hs β hS a ((hDθ.mul hDc).sub (continuous_const.mul hDc))
        ((continuous_const.mul hDθ).sub continuous_const)
    have e5 : E (fun U ↦ (A (θ U) - B (θ U)) * (A U - B U) - d * (A U - B U)) =
        E (fun U ↦ (A (θ U) - B (θ U)) * (A U - B U)) - E (fun U ↦ d * (A U - B U)) :=
      torusTiltMean_sub hs β hS a (hDθ.mul hDc) (continuous_const.mul hDc)
    have e6 : E (fun U ↦ d * (A (θ U) - B (θ U)) - d * d) =
        E (fun U ↦ d * (A (θ U) - B (θ U))) - E (fun _ ↦ d * d) :=
      torusTiltMean_sub hs β hS a (continuous_const.mul hDθ) continuous_const
    have e7 : E (fun U ↦ d * (A U - B U)) = d * d := by
      rw [hE, torusTiltMean_const_mul, ← hE, e1]
    have e8 : E (fun U ↦ d * (A (θ U) - B (θ U))) = d * d := by
      rw [hE, torusTiltMean_const_mul, ← hE, e2]
    have e9 : E (fun _ ↦ d * d) = d * d := torusTiltMean_const hs β hS a _
    change 0 ≤ E (fun U ↦ (A (θ U) - B (θ U) - d) * (A U - B U - d)) at h
    rw [e3, e4, e5, e6, e7, e8, e9] at h
    nlinarith
  -- the mixed moments
  have hsymm : E (fun U ↦ A (θ U) * B U) = E (fun U ↦ B (θ U) * A U) := by
    rw [← hinv fun U ↦ A (θ U) * B U]
    refine congrArg E (funext fun U ↦ ?_)
    have h : θ (θ U) = U := by
      rw [hθ]
      funext e
      by_cases he : e.2 = μ
      · obtain ⟨x, ν⟩ := e
        change ν = μ at he
        subst he
        rw [reflAtConf_same, reflAtConf_same, inv_inv, update_self, update_idem]
        have e1 : 2 * tileOff (N ν) L c - (2 * tileOff (N ν) L c - x ν - 1) - 1 = x ν := by ring
        rw [e1, update_eq_self]
      · obtain ⟨x, ν⟩ := e
        change ν ≠ μ at he
        rw [reflAtConf_of_ne he, reflAtConf_of_ne he, update_self, update_idem]
        have e1 : 2 * tileOff (N μ) L c - (2 * tileOff (N μ) L c - x μ) = x μ := by ring
        rw [e1, update_eq_self]
    change A (θ (θ U)) * B (θ U) = B (θ U) * A U
    rw [h, mul_comm]
  have hexp : E (fun U ↦ (A (θ U) - B (θ U)) * (A U - B U)) =
      E (fun U ↦ A (θ U) * A U) + E (fun U ↦ B (θ U) * B U) -
        2 * E (fun U ↦ B (θ U) * A U) := by
    have e1 : (fun U ↦ (A (θ U) - B (θ U)) * (A U - B U)) = fun U ↦
        (A (θ U) * A U + B (θ U) * B U) - (A (θ U) * B U + B (θ U) * A U) := by
      funext U
      ring
    have e2 : E (fun U ↦ (A (θ U) * A U + B (θ U) * B U) - (A (θ U) * B U + B (θ U) * A U)) =
        E (fun U ↦ A (θ U) * A U + B (θ U) * B U) - E (fun U ↦ A (θ U) * B U + B (θ U) * A U) :=
      torusTiltMean_sub hs β hS a ((hAθ.mul hA).add (hBθ.mul hB))
        ((hAθ.mul hB).add (hBθ.mul hA))
    have e3 : E (fun U ↦ A (θ U) * A U + B (θ U) * B U) =
        E (fun U ↦ A (θ U) * A U) + E (fun U ↦ B (θ U) * B U) :=
      torusTiltMean_add hs β hS a (hAθ.mul hA) (hBθ.mul hB)
    have e4 : E (fun U ↦ A (θ U) * B U + B (θ U) * A U) =
        E (fun U ↦ A (θ U) * B U) + E (fun U ↦ B (θ U) * A U) :=
      torusTiltMean_add hs β hS a (hAθ.mul hB) (hBθ.mul hA)
    rw [e1, e2, e3, e4, hsymm]
    ring
  have v1 : ∀ {Φ Ψ : (Link4D N → G) → ℝ}, Continuous Φ → Continuous Ψ →
      torusTiltCov s β (tileSum G m L H) a (fun U ↦ Ψ (θ U) + Φ U) (fun U ↦ Ψ (θ U) + Φ U) =
        E (fun U ↦ Ψ U * Ψ U) + 2 * E (fun U ↦ Ψ (θ U) * Φ U) + E (fun U ↦ Φ U * Φ U) -
          (E Ψ + E Φ) * (E Ψ + E Φ) := by
    intro Φ Ψ hΦ hΨ
    have hΨθ : Continuous fun U ↦ Ψ (θ U) := hΨ.comp hθc
    have e1 := torusTiltMean_sq_add hs β hS a hΨθ hΦ
    have e2 := torusTiltMean_add hs β hS a hΨθ hΦ
    have e3 : E (fun U ↦ Ψ (θ U)) = E Ψ := hinv Ψ
    have e4 : E (fun U ↦ Ψ (θ U) * Ψ (θ U)) = E (fun U ↦ Ψ U * Ψ U) := hinv fun U ↦ Ψ U * Ψ U
    rw [← hE] at e1 e2
    unfold torusTiltCov
    rw [← hE, e1, e2, e3, e4]
  rw [v1 hA hB, v1 hA hA, v1 hB hB]
  rw [hexp] at hrp'
  nlinarith

/-! ## Section 4. The largest variance of the copies -/

/-- **THE VARIANCE OF AN ARRANGEMENT.** Under Wilson's law tilted by `a` times the sum of all copies
    of `H`, for functions `g t` of the closed base tile, one for each tile: the variance of the
    sum of the `g t` read from the tiles `t` is at most the mean over the tiles `t` of the
    variances of the sums of all copies of `g t`. -/
theorem torusTiltCov_arrangement_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) (g : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hg : ∀ t, Continuous (g t))
    (hg_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      g t U = g t V) :
    torusTiltCov s β (tileSum G m L H) a (fun U ↦ ∑ t, g t (tilePull L t U))
        (fun U ↦ ∑ t, g t (tilePull L t U)) ≤
      ∑ t, (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
        torusTiltCov s β (tileSum G m L H) a (tileSum G m L (g t)) (tileSum G m L (g t)) := by
  have h2 : ∀ μ, 2 ∣ m μ := fun μ ↦ ⟨n μ, hm μ⟩
  have hK : (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set X : ((∀ κ, ZMod (m κ)) → ∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ :=
    fun σ U ↦ ∑ t, g (σ t) (tilePull L t U) with hX
  set Q : ((∀ κ, ZMod (m κ)) → ∀ κ, ZMod (m κ)) → ℝ :=
    fun σ ↦ torusTiltCov s β (tileSum G m L H) a (X σ) (X σ) with hQ
  have hmirror : ∀ (μ : Fin 4) (c : ZMod (m μ)) (σ : (∀ κ, ZMod (m κ)) → ∀ κ, ZMod (m κ)),
      2 * Q σ ≤ Q (keepTile n μ c σ) + Q (otherTile n μ c σ) := by
    intro μ c σ
    set r := mirrorTile (m := m) μ c with hr
    set h : (∀ κ, ZMod (m κ)) → Prop := fun t ↦ (t μ - c).val < n μ with hh
    have hrr : Involutive r := mirrorTile_involutive μ c
    have hhr : ∀ t, h (r t) ↔ ¬ h t := fun t ↦ mirrorTile_half (hm μ) c t
    have split : ∀ φ : (∀ κ, ZMod (m κ)) → ℝ, ∑ t, φ t =
        ∑ t ∈ Finset.univ.filter h, φ (r t) + ∑ t ∈ Finset.univ.filter h, φ t := by
      intro φ
      have hmir : ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ h t), φ t =
          ∑ t ∈ Finset.univ.filter h, φ (r t) := by
        refine Finset.sum_nbij' r r (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t _ ↦ hrr t)
          (fun t _ ↦ hrr t) fun t _ ↦ by rw [hrr t]
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hhr t).mpr (Finset.mem_filter.mp ht).2⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h' ↦ (hhr t).mp h' (Finset.mem_filter.mp ht).2⟩
      rw [← hmir, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ h φ).symm
    set A : (Link4D N → G) → ℝ :=
      fun U ↦ ∑ t ∈ Finset.univ.filter h, g (σ t) (tilePull L t U) with hAdef
    set B : (Link4D N → G) → ℝ :=
      fun U ↦ ∑ t ∈ Finset.univ.filter h, g (σ (r t)) (tilePull L t U) with hBdef
    have hcont : ∀ ρ : (∀ κ, ZMod (m κ)) → ∀ κ, ZMod (m κ), Continuous fun U : Link4D N → G ↦
        ∑ t ∈ Finset.univ.filter h, g (ρ t) (tilePull L t U) := fun ρ ↦
      continuous_finsetSum _ fun t _ ↦ (hg _).comp (continuous_tilePull L t)
    have hhalf : ∀ ρ : (∀ κ, ZMod (m κ)) → ∀ κ, ZMod (m κ),
        ReadsHalfFrom (m := m) n L μ c fun U : Link4D N → G ↦
          ∑ t ∈ Finset.univ.filter h, g (ρ t) (tilePull L t U) := fun ρ U V hUV ↦
      Finset.sum_congr rfl fun t ht ↦ hg_loc _ _ _ fun e he ↦
        tilePull_agree hN hm (Finset.mem_filter.mp ht).2 hUV e he
    have hθ : ∀ (ρ : (∀ κ, ZMod (m κ)) → ∀ κ, ZMod (m κ)) (U : Link4D N → G),
        ∑ t ∈ Finset.univ.filter h, g (ρ t) (tilePull L t (reflAtConf μ (tileOff (N μ) L c) U)) =
          ∑ t ∈ Finset.univ.filter h, g (ρ t) (tilePull L (r t) U) := fun ρ U ↦
      Finset.sum_congr rfl fun t _ ↦ by rw [tilePull_reflAtConf hN h2 μ c t U]
    have key := two_mul_torusTiltCov_mirror_le hN hm hs hs_conj hs_inv β hH hH_loc a μ c
      (hcont σ) (hcont fun t ↦ σ (r t)) (hhalf σ) (hhalf fun t ↦ σ (r t)) _ rfl
    have x1 : X σ = fun U ↦ B (reflAtConf μ (tileOff (N μ) L c) U) + A U := by
      funext U
      rw [hBdef]
      change ∑ t, g (σ t) (tilePull L t U) = _
      rw [split fun t ↦ g (σ t) (tilePull L t U)]
      exact congrArg (· + A U) (hθ (fun t ↦ σ (r t)) U).symm
    have x2 : X (keepTile n μ c σ) =
        fun U ↦ A (reflAtConf μ (tileOff (N μ) L c) U) + A U := by
      funext U
      change ∑ t, g (keepTile n μ c σ t) (tilePull L t U) = _
      rw [split fun t ↦ g (keepTile n μ c σ t) (tilePull L t U)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Eq.trans ?_ (hθ σ U).symm
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have e : keepTile n μ c σ (r t) = σ t := by
          unfold keepTile
          rw [ite_eq_right fun h' ↦ (hhr t).mp h' (Finset.mem_filter.mp ht).2]
          exact congrArg σ (hrr t)
        rw [e]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have e : keepTile n μ c σ t = σ t := ite_eq_left (Finset.mem_filter.mp ht).2
        rw [e]
    have x3 : X (otherTile n μ c σ) =
        fun U ↦ B (reflAtConf μ (tileOff (N μ) L c) U) + B U := by
      funext U
      change ∑ t, g (otherTile n μ c σ t) (tilePull L t U) = _
      rw [split fun t ↦ g (otherTile n μ c σ t) (tilePull L t U)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Eq.trans ?_ (hθ (fun t ↦ σ (r t)) U).symm
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have e : otherTile n μ c σ (r t) = σ (r t) :=
          ite_eq_right fun h' ↦ (hhr t).mp h' (Finset.mem_filter.mp ht).2
        rw [e]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have e : otherTile n μ c σ t = σ (r t) := ite_eq_left (Finset.mem_filter.mp ht).2
        rw [e]
    simp only [hQ]
    rw [x1, x2, x3]
    exact key
  have hexp := tile_arrangement_le_prod hm (fun σ ↦ Real.exp (Q σ)) (fun σ ↦ (Real.exp_pos _).le)
    (fun μ c σ ↦ by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by exact_mod_cast hmirror μ c σ))
    (fun t ↦ Real.exp ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * Q fun _ ↦ t))
    (fun _ ↦ Real.exp_pos _)
    (fun t ↦ by
      rw [← Real.exp_nat_mul, mul_inv_cancel_left₀ hK]) id
  rw [← Real.exp_sum] at hexp
  exact Real.exp_le_exp.mp hexp

/-- **THE SUM OF THE COPIES HAS THE LARGEST VARIANCE FOR ONE TILE.** Under the tilted law the
    variance of the combination of the copies of `H` with the numbers `r t` is at most the sum of
    the `r t ^ 2` times the variance for one tile of the sum of the copies. -/
theorem torusTiltCov_combination_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) (r : (∀ κ, ZMod (m κ)) → ℝ) :
    torusTiltCov s β (tileSum G m L H) a (fun U ↦ ∑ t, r t * H (tilePull L t U))
        (fun U ↦ ∑ t, r t * H (tilePull L t U)) ≤
      (∑ t, r t ^ 2) * ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
        torusTiltVar G s β (tileSum G m L H) a) := by
  have h := torusTiltCov_arrangement_le hN hm hs hs_conj hs_inv β hH hH_loc a
    (fun t U ↦ r t * H U) (fun t ↦ continuous_const.mul hH)
    fun t U V hUV ↦ by rw [hH_loc U V hUV]
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have e : tileSum G m L (fun U ↦ r t * H U) = fun U ↦ r t * tileSum G m L H U :=
    funext fun U ↦ (Finset.mul_sum ..).symm
  have e1 : (fun U ↦ r t * tileSum G m L H U * (r t * tileSum G m L H U)) =
      fun U ↦ r t ^ 2 * tileSum G m L H U ^ 2 := by
    funext U
    ring
  rw [e]
  unfold torusTiltCov torusTiltVar
  rw [e1, torusTiltMean_const_mul, torusTiltMean_const_mul]
  ring

/-- **THE COVARIANCES OF A FUNCTION WITH ITS COPIES AT THE OTHER TILES HAVE A SUM THAT IS NOT
    NEGATIVE**: the variance of `H` under the tilted law is at most the variance for one tile of
    the sum of its copies. -/
theorem torusTiltCov_self_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) :
    torusTiltCov s β (tileSum G m L H) a H H ≤
      (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * torusTiltVar G s β (tileSum G m L H) a := by
  classical
  have h := torusTiltCov_combination_le hN hm hs hs_conj hs_inv β hH hH_loc a
    fun t ↦ if t = 0 then 1 else 0
  have e1 : ∀ U : Link4D N → G,
      ∑ t : (∀ κ, ZMod (m κ)), (if t = 0 then (1 : ℝ) else 0) * H (tilePull L t U) = H U := by
    intro U
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), tilePull_zero]
  have e2 : ∑ t : (∀ κ, ZMod (m κ)), (if t = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  simp only [e1, e2, one_mul] at h
  exact h

/-- **THE EXCESS CONDITIONAL VARIANCE IS AT MOST THE CONDITIONAL VARIANCE LESS THE VARIANCE** of the
    function under the tilted law, at every region and every configuration. -/
theorem excessCondVar_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) (W : Link4D N → G) :
    excessCondVar G s β P m L t H a W ≤
      condTiltVar G s β P (fun V ↦ H (tilePull L t V)) a W -
        torusTiltCov s β (tileSum G m L H) a H H := by
  unfold excessCondVar
  linarith [torusTiltCov_self_le hN hm hs hs_conj hs_inv β hH hH_loc a]

/-! ## Section 5. The chessboard under the tilted law -/

/-- **THE CHESSBOARD OF CLOSED TILES UNDER THE TILTED LAW.** -/
theorem torusTiltMean_closed_tile_chessboard (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) (g : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hg : ∀ t, Continuous (g t))
    (hg_nn : ∀ t U, 0 ≤ g t U)
    (hg_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      g t U = g t V) :
    torusTiltMean G s β (tileSum G m L H) a (fun U ↦ ∏ t, g t (tilePull L t U)) ≤
      ∏ t, torusTiltMean G s β (tileSum G m L H) a
        (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) ^
          ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := by
  have hK : Fintype.card (∀ κ, ZMod (m κ)) ≠ 0 := Fintype.card_ne_zero
  have hexp : ∀ U : Link4D N → G, ∏ t : (∀ κ, ZMod (m κ)), Real.exp (a * H (tilePull L t U)) =
      Real.exp (a * tileSum G m L H U) := fun U ↦ by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    rfl
  set Z : ℝ := ymExpect4D G s β N (fun U ↦ Real.exp (a * tileSum G m L H U)) with hZ
  have hZ0 : 0 < Z := ymExpect4D_pos_of_pos hs β
    (continuous_exp_mul (continuous_tileSum hH) a) fun _ ↦ Real.exp_pos _
  have h := ymExpect4D_closed_tile_chessboard hN hm hs hs_conj hs_inv β
    (fun t U ↦ g t U * Real.exp (a * H U)) (fun t ↦ (hg t).mul (continuous_exp_mul hH a))
    (fun t U ↦ mul_nonneg (hg_nn t U) (Real.exp_pos _).le)
    fun t U V hUV ↦ by rw [hg_loc t U V hUV, hH_loc U V hUV]
  simp only [Finset.prod_mul_distrib, hexp] at h
  have hnn : ∀ t, 0 ≤ ymExpect4D G s β N (fun U ↦
      (∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) *
        Real.exp (a * tileSum G m L H U)) := fun t ↦
    ymExpect4D_nonneg G hs β N fun U ↦
      mul_nonneg (Finset.prod_nonneg fun t' _ ↦ hg_nn _ _) (Real.exp_pos _).le
  have hprod : ∏ _t : (∀ κ, ZMod (m κ)), Z ^ ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) = Z := by
    rw [Finset.prod_const, Finset.card_univ, Real.rpow_inv_natCast_pow hZ0.le hK]
  unfold torusTiltMean
  rw [← hZ]
  have e : ∏ t : (∀ κ, ZMod (m κ)), (ymExpect4D G s β N (fun U ↦
      (∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) *
        Real.exp (a * tileSum G m L H U)) / Z) ^
          ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) =
      (∏ t : (∀ κ, ZMod (m κ)), ymExpect4D G s β N (fun U ↦
        (∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) *
          Real.exp (a * tileSum G m L H U)) ^
            ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹)) / Z := by
    conv_rhs => rw [← hprod]
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ Real.div_rpow (hnn t) hZ0.le _
  rw [e]
  exact div_le_div_of_nonneg_right h hZ0.le

end

end Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D
