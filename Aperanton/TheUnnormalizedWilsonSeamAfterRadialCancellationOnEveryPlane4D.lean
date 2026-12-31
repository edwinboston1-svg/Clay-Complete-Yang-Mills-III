/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RadialCancellationAtTheWilsonPlaquetteWithEveryExteriorTest4D
import Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D
import Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D

/-!
# The signed Wilson seam after radial cancellation on each plane

Add two to the centered seam to dominate its absolute value. Its
mean is two. The weight is unchanged by all link changes inside
the propagation region and its collar. Apply the local heat estimate
there to the three terminal heat terms and take the polynomial degree
large enough to absorb the last power uniformly.

The signed comparison retains the fourth power of the side. Its
error is summable over the dyadic levels, uniformly from arbitrarily
small positive coupling up to the level index.
-/

namespace Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
open Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D

open Aperanton.Psychrotes (linkMul)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D hiding terminal
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (even_overlap)

open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (heatStep)
open Filter
open Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D
open Aperanton.RadialCancellationAtTheWilsonPlaquetteWithEveryExteriorTest4D hiding radial
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
open Aperanton.SliceInsertionTrace4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.Klitys (defectSlope)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D (dominate)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ

section Site

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (z : Site4D N)
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

/-- A degree uniform on the interval from zero to j. -/
def degree (j : ℕ) := 30 * j * (16*j+1)

theorem uniform_coeff (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j) :
    lastCoeff t (degree j) 0 ≤ Real.exp (-30 * (j:ℝ)) := by
  refine (last_bound ht _ _).2.trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_iff₀ (by positivity)]
  unfold degree
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) j)]

theorem local_return (U : Ω) (i l : Fin 4) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + depth j t ≤ b) :
    |localReturn z i l (runLength j t) U| ≤ factor r b j t U := by
  have hw : Within r (r z) (seed z i l U) := by
    intro x hx
    have hn : x ≠ z := by intro hh; subst x; omega
    simp [seed,pin_val,spike,hn]
  have he : mass (seed z i l U) ≤ 1 := by
    rw [seed_mass]
    linarith only [sq_nonneg (2 * fraction z i l U - 1)]
  rw [localReturn,runLength,even_overlap,abs_of_nonneg (mass_nn _)]
  exact (local_terminal U j ht hr (seed_pure z i l U) hw hb).trans
    (mul_le_of_le_one_right (factor_nn _ _ _ _ _) he)

def cost (R : ℕ) (t : ℝ) :=
  8*t + (16*t+1)*(2*t*R + 3/2) + 16*t*(16*t+1)/4

theorem cost_nn (R : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cost R t := by
  unfold cost
  positivity

theorem terminal_bound (U : Ω) (i l : Fin 4) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b) :
    |terminal z i l (runLength j t) (degree j) t U| ≤
      cost (region r b).card t * factor r b j t U := by
  let y := fraction z i l U
  let n := runLength j t
  let m := degree j
  let f := factor r b j t U
  have hy : y ∈ Set.Icc 0 1 := fraction_range z i l U
  obtain ⟨hw,hv,hd,he⟩ := weight_bounds ht hy m 0
  have ha : |8*t * lastCoeff t m 0 * y^(m+2)| ≤ 8*t * f := by
    have hy' := hy.1
    have hp := (last_bound ht m 0).1
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.1 hy.2)).trans ?_
    exact mul_le_mul_of_nonneg_left ((uniform_coeff j ht hj).trans
      (le_add_of_nonneg_right (risk_nn _ _ _ _ _))) (by positivity)
  have hg : |derivWeight t m 0 y * localReturn z i l n U / 4| ≤
      16*t*(16*t+1) * f / 4 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_mul,abs_of_nonneg hd]
    exact div_le_div_of_nonneg_right
      (mul_le_mul he (local_return z U i l j ht hr (b := b) (by omega))
        (abs_nonneg _) (by positivity)) (by norm_num)
  have hs : |(1-2*y) * returns z n U / 2| ≤ 3 * f / 2 := by
    have hy' : |1-2*y| ≤ 1 := abs_le.mpr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hy').trans
        (local_returns z U j ht hr (b := b) (by omega))) (by norm_num)
  have hc : |weight t m 0 y * (2*t * boundary z i l n U - (1-2*y) * returns z n U / 2)| ≤
      (16*t+1) * (2*t * ((region r b).card * f) + 3*f/2) := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hw)]
    refine mul_le_mul hv ((abs_sub _ _).trans (add_le_add ?_ hs)) (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    exact mul_le_mul_of_nonneg_left (local_boundary z U i l j ht hr hb) (by positivity)
  unfold terminal
  refine (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hc)) hg).trans_eq ?_)
  unfold cost f
  ring

theorem terminal_sum_bound (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b) :
    |terminalSum z (runLength j t) (degree j) t U| ≤
      6 * cost (region r b).card t * factor r b j t U := by
  unfold terminalSum
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
    terminal_bound z U p.val.1 p.val.2 j ht hj hr hb).trans_eq ?_)
  rw [sum_planes]
  ring

theorem exterior_terminal (hN : ∀ i, 2 ≤ N i) {j : ℕ} (hk : ∀ i, radius j ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j) {H W : Ω → ℝ} (hc : Continuous H)
    (hw : Continuous W) (hn : ∀ U, |H U| ≤ W U)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b)
    (hoff : OffLinks r (b + 2 * radius j) W) :
    E t N (fun U ↦ |H U * terminalSum z (runLength j t) (degree j) t U|) ≤
      6 * cost (region r b).card t * (1 + (region r b).card) *
        Real.exp (-30 * j) * E t N W := by
  have hχ := continuous_charPlaq G su2FundRep
  let c := 6 * cost (region r b).card t
  have hcc : 0 ≤ c := mul_nonneg (by norm_num) (cost_nn _ ht)
  have hW (U : Ω) : 0 ≤ W U := (abs_nonneg _).trans (hn U)
  have ha : Continuous (fun U : Ω ↦ Real.exp (-30 * j) * W U) := continuous_const.mul hw
  have hd : Continuous (fun U : Ω ↦ W U * risk r b (radius j) t U) :=
    hw.mul (risk_cont _ _ _ ht)
  have hg : Continuous (fun U : Ω ↦ c *
      (Real.exp (-30 * j) * W U + W U * risk r b (radius j) t U)) :=
    continuous_const.mul (ha.add hd)
  refine (ymExpect4D_mono G hχ t N (hc.mul (terminal_sum_cont z _ _ _)).abs hg ?_).trans ?_
  · intro U
    rw [Pi.mul_apply,abs_mul]
    refine (mul_le_mul (hn U) (terminal_sum_bound z U j ht hj hr hb)
      (abs_nonneg _) (hW U)).trans_eq ?_
    unfold factor c
    ring
  rw [ymExpect4D_const_mul,ymExpect4D_add G hχ t N ha hd,ymExpect4D_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (weighted_risk hN hk ht hw hW hr hoff)) hcc).trans_eq ?_
  unfold c
  ring

theorem cost_bound (R : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cost R t ≤ 64 * (1+t)^2 * (1+(R:ℝ)) := by
  apply sub_nonneg.mp
  unfold cost
  ring_nf
  positivity

theorem terminal_scale (hN : ∀ i, 2 ≤ N i) {j B : ℕ} (hk : ∀ i, radius j ≤ N i)
    (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j)
    {H W : Ω → ℝ} (hc : Continuous H) (hw : Continuous W)
    (hn : ∀ U, |H U| ≤ W U) (hm : E t N W = 2)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b)
    (hoff : OffLinks r (b + 2 * radius j) W) :
    E t N (fun U ↦ |H U * terminalSum z (runLength j t) (degree j) t U|) ≤
      768 * (1+(B:ℝ)^4)^2 * Real.exp (-22 * j) := by
  have he := exterior_terminal z hN hk ht hj hc hw hn hr hb hoff
  rw [hm] at he
  let R := (region r b).card
  have hs : (R:ℝ) ≤ V := by exact_mod_cast card_le_univ (region r b)
  have hu : 1 + (R:ℝ) ≤ (1+(B:ℝ)^4) * Real.exp (3*j) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp_iff.mpr (by positivity)) (hs.trans (volume_le hv))
  have hd : 1+t ≤ Real.exp j := by linarith only [hj,Real.add_one_le_exp (j:ℝ)]
  have hp := (cost_bound R ht).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
      (by norm_num)) hu (by positivity) (by positivity))
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0:ℝ) ≤ 6)) hu (by positivity) (by positivity))
        (Real.exp_pos _).le) (by norm_num)).trans_eq ?_)
  have he' : Real.exp (-22 * (j:ℝ)) =
      (Real.exp j)^2 * (Real.exp (3 * j))^2 * Real.exp (-30 * j) := by
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he']
  ring

end Site

variable {m : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S
local notation "Ω" => (Link4D P → G)

theorem seam_off (t : ℝ) {n : ℕ} (hn : n < m / 2) :
    OffLinks radial n (seam m t) := by
  intro x hx i g U
  let V := linkMul (x,i) g U
  have hswap : swapInner χ t S m V = swapInner χ t S m U := by
    have he (k : Fin (m + 1)) (hk : k.val = 0 ∨ k.val = m) (y : Site3D S) (l : Fin 4) :
        V (consSite4D (timeOf m k) y,l) = U (consSite4D (timeOf m k) y,l) := by
      have hne : (consSite4D (timeOf m k) y,l) ≠ (x,i) := by
        intro h
        have h1 := congrArg Prod.fst h
        change consSite4D (timeOf m k) y = x at h1
        rw [← h1,radial_slice] at hx
        omega
      simp only [V,linkMul,ite_eq_right hne]
    let v := (selfEquiv G S m).symm V
    let u := (selfEquiv G S m).symm U
    have hb (k : Fin (m + 1)) (hk : k.val = 0 ∨ k.val = m) : bS v k = bS u k := by
      funext e
      change (selfEquiv G S m).symm V (Sum.inl (k,e)) = (selfEquiv G S m).symm U (Sum.inl (k,e))
      rw [selfEquiv_symm_apply,selfEquiv_symm_apply,selfLinkEquiv_slice]
      exact he k hk e.1 e.2.succ
    have hc : bC v = bC u := by
      funext y
      change (selfEquiv G S m).symm V (Sum.inr (Sum.inr y)) =
        (selfEquiv G S m).symm U (Sum.inr (Sum.inr y))
      rw [selfEquiv_symm_apply,selfEquiv_symm_apply,selfLinkEquiv_cut]
      exact he (Fin.last m) (Or.inr rfl) y 0
    simpa only [v,u,MeasurableEquiv.apply_symm_apply] using
      swapInner_congr_boundary G χ t S m (hb 0 (Or.inl rfl)) (hb (Fin.last m) (Or.inr rfl)) hc
  change seam m t V = seam m t U
  rw [seam,seam,hswap]

theorem seam_domination (t : ℝ) (U : Ω) :
    |seam m t U| ≤ seam m t U + 2 := by
  have hc := continuous_charPlaq G su2FundRep
  have hnn : 0 ≤ swapInner χ t S m U := by
    refine ymExpect4D_nonneg G hc t P fun V ↦ ?_
    unfold swapWeight swapW
    refine div_nonneg ?_ (mul_nonneg (kSelf_wilsonP_pos χ t _).le (kSelf_wilsonP_pos χ t _).le)
    unfold kRaw tempW
    exact mul_nonneg (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have h : -1 ≤ seam m t U := by
    unfold seam
    linarith only [mul_nonneg (Real.exp_pos (swapDefect4D G χ t (m + 1))).le hnn]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem side_bounds (hm : 0 < m) (i : Fin 4) : 2 ≤ P i ∧ m + 1 ≤ P i ∧
    P i ≤ 2 * (m + 1) := by
  cases i using Fin.cases with
  | zero => change 2 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ m + 1 ≤ 2 * (m + 1); omega
  | succ i =>
    change 2 ≤ 2 * (m + 1) ∧ m + 1 ≤ 2 * (m + 1) ∧ 2 * (m + 1) ≤ 2 * (m + 1)
    omega

theorem radial_mid (hm : 0 < m) : radial (mid m hm) = 0 := by
  rw [mid,radial_slice]
  change m / 2 - min (m / 2) (m - m / 2) = 0
  omega

theorem terminal_seam (hm : 0 < m) {j B : ℕ}
    (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j)
    (hn : 3 * depth j t + 2 * radius j < m / 2) :
    E t P (fun U ↦ |seam m t U * terminalSum (mid m hm) (runLength j t) (degree j) t U|) ≤
      768 * (1+(B:ℝ)^4)^2 * Real.exp (-22 * j) := by
  have hw : Continuous (fun U ↦ seam m t U + 2) := (seam_cont m t).add continuous_const
  have he : E t P (fun U ↦ seam m t U + 2) = 2 := by
    have hc := continuous_charPlaq G su2FundRep
    rw [ymExpect4D_add G hc t P (seam_cont m t) continuous_const,
      ymExpect4D_const G hc,seam_mean m ht,zero_add]
  refine terminal_scale (mid m hm) (fun i ↦ (side_bounds hm i).1)
    (fun i ↦ hk.trans (side_bounds hm i).2.1) (fun i ↦ (side_bounds hm i).2.2.trans hv)
    ht hj (seam_cont m t) hw (seam_domination t) he (radial_radius hm)
    (b := 3 * depth j t) (by rw [radial_mid,zero_add]) ?_
  intro x hx i g U
  exact congrArg (· + 2) (seam_off t hn x hx i g U)

def angularSlope (hm : 0 < m) (n d : ℕ) (t : ℝ) :=
  64 * ((m + 1 : ℕ) : ℝ)^4 / damping t d 0 *
    E t P (fun U ↦ seam m t U * angularSum (mid m hm) n d t U)

theorem slope_balance (hm : 0 < m) {n : ℕ} (hn : n < m / 2)
    (d : ℕ) {t : ℝ} (ht : 0 < t) :
    defectSlope χ t (m + 1) - angularSlope hm n d t =
      64 * ((m + 1 : ℕ) : ℝ)^4 / damping t d 0 *
        E t P (fun U ↦ seam m t U * terminalSum (mid m hm) n d t U) := by
  have hh : Beyond radial (radial (mid m hm) + n) (seam m t) := by
    rw [radial_mid,zero_add]
    intro i x hx a s U
    unfold seam
    rw [seam_exterior t hn i x hx a s U]
  have he := exterior_angular (mid m hm) (fun i ↦ (side_bounds hm i).1) ht n d
    (radial_radius hm) (seam_cont m t) hh
  rw [seam_mean m ht.le,mul_zero,zero_add] at he
  have hp : 0 < damping t d 0 := lt_of_lt_of_le (by positivity) (damping_lower ht.le d 0)
  rw [seam_loss hm ht.le,angularSlope]
  apply mul_right_cancel₀ hp.ne'
  rw [sub_mul,mul_right_comm (_ / _) _ (damping t d 0),div_mul_cancel₀ _ hp.ne',
    mul_right_comm (_ / _) _ (damping t d 0),div_mul_cancel₀ _ hp.ne']
  linear_combination 16 * ((m + 1 : ℕ) : ℝ)^4 * he

def allowance (B j : ℕ) :=
  12288 * (B:ℝ)^4 * (1+(B:ℝ)^4)^2 * Real.exp (j * (-19:ℝ))

theorem allowance_summable (B : ℕ) : Summable (allowance B) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-19:ℝ) < 0)).mul_left
    (12288 * (B:ℝ)^4 * (1+(B:ℝ)^4)^2)

theorem signed_seam_bound (hm : 0 < m) {j B : ℕ}
    (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 < t) (hj : t ≤ j)
    (hn : 3 * depth j t + 2 * radius j < m / 2) :
    |defectSlope χ t (m + 1) - angularSlope hm (runLength j t) (degree j) t| ≤
      allowance B j := by
  have hp : 1/2 ≤ damping t (degree j) 0 :=
    (le_add_of_nonneg_left (by positivity)).trans (damping_lower ht.le _ _)
  have hd : 0 < damping t (degree j) 0 := lt_of_lt_of_le (by norm_num) hp
  have hV : 8 * ((m+1:ℕ):ℝ)^4 ≤ (B:ℝ)^4 * Real.exp (3*j) := by
    have hu := volume_le (N := P) (fun i ↦ (side_bounds hm i).2.2.trans hv)
    have hcard : Fintype.card (Site4D P) = 8 * (m+1)^4 := by
      rw [Fintype.card_pi]
      simp_rw [ZMod.card]
      rw [Fin.prod_univ_four]
      change (m+1) * (2*(m+1)) * (2*(m+1)) * (2*(m+1)) = _
      ring
    rw [hcard,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hu
    exact hu
  have ha : 64 * ((m+1:ℕ):ℝ)^4 / damping t (degree j) 0 ≤
      16 * ((B:ℝ)^4 * Real.exp (3*j)) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp).trans ?_
    linarith only [hV]
  have hc := ((seam_cont m t).mul
    (terminal_sum_cont (mid m hm) (runLength j t) (degree j) t))
  have he := (dominate t hc hc.abs (fun _ ↦ le_rfl)).trans (terminal_seam hm hk hv ht.le hj hn)
  rw [slope_balance hm (by unfold runLength; omega) _ ht,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 64 * ((m+1:ℕ):ℝ)^4 / damping t (degree j) 0)]
  refine (mul_le_mul ha he (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold allowance
  rw [show (j:ℝ)*(-19) = 3*j + -22*j by ring,Real.exp_add]
  ring

theorem eventually_inside_collar :
    ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 2 ^ j ≤ m + 1 → ∀ t : ℝ, t ≤ j →
      radius j ≤ m + 1 ∧ 3 * depth j t + 2 * radius j < m / 2 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000000000000000))]
    with j hj hsmall
  intro m hm t ht
  have hp := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp hsmall
  have hlarge : 1000000000000000000 * j^3 < m + 1 := by
    have hx : 1000000000000000000 * (j : ℝ)^3 < 2^j := by linarith only [hp]
    exact lt_of_lt_of_le (by exact_mod_cast hx) hm
  have hr : radius j ≤ 32776 * j := by
    unfold radius side
    have hs := Nat.sqrt_le_self (4096*j)
    omega
  have hc : j ≤ j^3 := Nat.le_self_pow (by decide) j
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hc' : (j : ℝ) ≤ (j : ℝ)^2 := by nlinarith only [hj']
  have hr' : (radius j : ℝ)^2 ≤ (32776 * (j : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 2
  have hd : depth j t ≤ 100000000000000000 * j^3 := by
    apply Nat.ceil_le.mpr
    push_cast
    unfold price
    linarith only [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) j),hc',Nat.cast_nonneg (α := ℝ) j]
  omega

theorem uniform_angular_slope (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (m : ℕ) (hm : 0 < m), 2 ^ j ≤ m + 1 →
      2 * (m + 1) ≤ 2 ^ j * B → ∀ t : ℝ, 0 < t → t ≤ j →
      |defectSlope χ t (m + 1) - angularSlope hm (runLength j t) (degree j) t| ≤
        allowance B j := by
  filter_upwards [eventually_inside_collar] with j h
  intro m hm hl hv t ht ht'
  obtain ⟨hk,hn⟩ := h m hl t ht'
  exact signed_seam_bound hm hk hv ht ht' hn

end
end Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D
