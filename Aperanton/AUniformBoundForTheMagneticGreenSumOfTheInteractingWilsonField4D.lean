/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D
import Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D

/-!
# Summability of the magnetic Green energy on the four-dimensional Wilson torus

At scale k the slice average has second moment of order 8^(-k).
To reach the next scale we move three times a distance 2 ⋅ 2^k.
Apply duality with multiplier 3^k. The squared field and Dirichlet
terms then have ratios 3/4 and 2/3. Both series converge.
All parallel transports are those of the field under the Wilson integral.
-/

namespace Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont Plane quat_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.LatticeGroup4D
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (terminalPart residue)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (terminal_cont)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (same_step field_mean mass_green fall_green after_green green_pos)
open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (potential potential_cont)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (identity)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.Peristrophe (shiftConfig shiftConfig_apply ymExpect4D_shiftConfig)

open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D renaming moment → avgMass

open Aperanton.OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (Axes axes_of nat_eq)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (even_lower)
open Aperanton.VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D
open Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "F" => ((Link4D N → G) → Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

variable [∀ a, NeZero (N a)]

omit [∀ a, NeZero (N a)] in
theorem half_field {X : F} (hx : Regular X) (i : Fin 4) (r : ℕ) :
    Regular (halfShift i r X) := mid_field hx (forward_field hx _ _)

theorem half_decrease {X : F} (hx : Regular X) (t : ℝ) (i : Fin 4) (r : ℕ) :
    avgMass t (halfShift i r X) ≤ avgMass t X := by
  have hy := forward_field hx i r
  have hh := young hy.cont hx.cont t (show (0 : ℝ) ≤ 1 by norm_num)
  have hm : avgMass t (forwardN i r X) = avgMass t X := by
    unfold avgMass
    simp only [forward_mass]
  unfold halfShift
  linarith only [moment_mid hx hy t,hh,hm,le_abs_self (bracket t (forwardN i r X) X)]

theorem half_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (i : Fin 4) (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    4 * c * (bracket t X Z - bracket t (halfShift i r X) Z) ≤
      r * (c^2 * avgMass t X + g) := by
  have hh := forward_cost hx hz i r hc
  rw [abs_sub_comm] at hh
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2*c)).trans hh
  rw [halfShift,bracket_mid hx (forward_field hx _ _) hz.cont]
  linarith only [ha]

theorem sample_cost {X Z : F} (hx : Regular X) {t g : ℝ} (hz : Budget t Z g)
    (A : Axes) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    4 * c * (bracket t (sample A k X) Z - bracket t (sample A (k+1) X) Z) ≤
      6 * 2^k * (c^2 * avgMass t (sample A k X) + g) := by
  let r := 2 * 2^k
  have ha := sample_field A k hx
  have hb := half_field ha A.a r
  have hd := half_field hb A.b r
  have hm := half_decrease ha t A.a r
  have hn := (half_decrease hb t A.b r).trans hm
  have hf {Y' : F} (hy : Regular Y') (d : Fin 4) (hm' : avgMass t Y' ≤ avgMass t (sample A k X)) :
      4 * c * (bracket t Y' Z - bracket t (halfShift d r Y') Z) ≤
        2 * 2^k * (c^2 * avgMass t (sample A k X) + g) := by
    refine (half_cost hy hz d r hc).trans ?_
    have hr : (r : ℝ) = 2 * 2^k := by unfold r; push_cast; rfl
    rw [hr]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hm' (sq_nonneg c)) _) (by positivity)
  rw [sample_next]
  linarith only [hf ha A.a le_rfl,hf hb A.b hm,hf hd A.c hn]

omit [∀ a, NeZero (N a)] in
theorem geometric_step {t m g c v a : ℝ} (ht : 0 < t) (hg : 0 ≤ g)
    {k : ℕ} (hm : t * 8 ^ k * m ≤ 3 * v)
    (ha : 4 * (3 ^ k * c) * a ≤ 6 * 2 ^ k * ((3 ^ k * c) ^ 2 * m + g)) :
    4 * c * t * a ≤ 6 * (3/4 : ℝ)^k * (3 * c^2 * v + t * g) := by
  have hp : (2 : ℝ)^k ≤ 3^k * (3/4 : ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have he : (2 : ℝ)^k * 3^k = (3/4 : ℝ)^k * 8^k := by
    rw [← mul_pow,← mul_pow]
    norm_num
  have hq : (2:ℝ)^k * 3^k * t * m ≤ (3/4:ℝ)^k * (3*v) := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (3/4 : ℝ)^k)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^k)
  linarith only [mul_le_mul_of_nonneg_left ha ht.le,
    mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ t*g),
    mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3^k*c^2)]

theorem sample_small (A : Axes) (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i) :
    t * 8^k * avgMass (N := N) t (sample A k (centre A.r (raw A.r j))) ≤ 3 * V := by
  obtain ⟨m,hn,_⟩ := he A.r
  linarith only [spatial A (even_lower he) ht h hn hk,show 0 ≤ V by positivity]

theorem all_shifts (A : Axes) (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i)
    {Z : F} {g : ℝ} (hz : Budget t Z g) (hg : 0 ≤ g) {c : ℝ} (hc : 0 ≤ c) :
    4 * c * t * (bracket t (centre A.r (raw A.r j)) Z -
      bracket t (sample A k (centre A.r (raw A.r j))) Z) ≤
      24 * (1 - (3/4 : ℝ)^k) * (3 * c^2 * V + t * g) := by
  induction k with
  | zero => simp [sample_zero]
  | succ k ih =>
    have hl (i : Fin 4) : 2 * 2^k ≤ N i := by
      have := hk i
      rw [pow_succ] at this
      omega
    have hx := centre_field (raw_field (N := N) A.r j) A.r
    have hh := geometric_step ht hg (sample_small A he ht h hl)
      (sample_cost hx hz A k (by positivity : 0 ≤ 3^k*c))
    rw [pow_succ]
    linarith only [ih hl,hh]

theorem last_shift (A : Axes) (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i)
    {Z : F} {g : ℝ} (hz : Budget t Z g) (hm : avgMass t Z ≤ 4 ^ k * g)
    {c : ℝ} (hc : 0 ≤ c) :
    2 * c * t * bracket t (sample A k (centre A.r (raw A.r j))) Z ≤
      3 * c^2 * V + t * g := by
  have hx := sample_field A k (centre_field (raw_field (N := N) A.r j) A.r)
  have hp : 0 < (4:ℝ)^k := by positivity
  have hh := young hx.cont hz.cont t (mul_nonneg hp.le hc)
  have hb := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
    0 ≤ 2 * (4 ^ k * c))).trans hh
  have hs : t * 4^k * avgMass (N := N) t (sample A k (centre A.r (raw A.r j))) ≤ 3 * V := by
    refine le_trans ?_ (sample_small A he ht h hk)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) ht.le)
      (moment_nn hx.cont t)
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hb ht.le,mul_le_mul_of_nonneg_left hm ht.le,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hp.le (sq_nonneg c))]

theorem magnetic_duality (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i)
    {Z : F} {g : ℝ} (hz : Budget t Z g) (hg : 0 ≤ g)
    (hm : avgMass t Z ≤ 4 ^ k * g) {c : ℝ} (hc : 0 ≤ c) :
    4 * c * t * bracket t (raw i j) Z ≤ 27 * (3 * c^2 * V + t * g) := by
  obtain ⟨A,rfl⟩ := axes_of i
  have hp : 0 ≤ (3/4:ℝ)^k * (3 * c^2 * V + t * g) := by positivity
  have hu := centre_cost (raw_field (N := N) A.r j) hz A.r hc
  have hb : t * avgMass (N := N) t (raw A.r j) ≤ 3 * V := field_mean he ht _ _
  linarith only [mul_le_mul_of_nonneg_left hu ht.le,
    mul_le_mul_of_nonneg_left hb (sq_nonneg c),all_shifts A he ht h hk hz hg hc,
    last_shift A he ht h hk hz hm hc,hp]

theorem uniform_green (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    t * responseEnergy (N := N) t i j p ≤ 547 * V := by
  have hh := magnetic_duality he ht h hk (response_budget t i j p)
    (response_nn t i j p) (response_mass t i j hp) (by norm_num : (0:ℝ) ≤ 27/2)
  unfold responseEnergy at hh ⊢
  linarith only [hh,show 0 ≤ V by positivity]

theorem uniform_heat_mass (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hl : ∀ i, 2 * 2 ^ k ≤ N i)
    {n : ℕ} (hn : 8 * 4 ^ k ≤ n) :
    4 ^ k * t * E t N (terminalPart i j n) ≤ 547 * V := by
  let p := 16 * 4 ^ k
  have hc : Continuous (fun U : Ω ↦ 4 ^ k * terminalPart i j n U) :=
    continuous_const.mul (terminal_cont i j n)
  have hh (U : Ω) : 4 ^ k * terminalPart i j n U ≤ pairing (raw i j U) (potential i j p U) := by
    have hx : (p / 16 : ℝ) = 4 ^ k := by unfold p; push_cast; ring
    rw [← hx]
    exact after_green U (magnetic U i j) (by unfold p; omega)
  have hb := ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N hc
    (pairing_cont (X := raw i j) (Z := potential i j p)
      (raw_field _ _).cont (potential_cont _ _ _)) hh
  rw [ymExpect4D_const_mul] at hb
  rw [mul_comm _ t,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb ht.le).trans
    (uniform_green he ht h hl (p := p) le_rfl)

theorem uniform_six_planes (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hl : ∀ i, 2 * 2 ^ k ≤ N i) {n : ℕ} (hn : 8 * 4 ^ k ≤ n) :
    4 ^ k * t * E t N (residue n) ≤ 3282 * V := by
  let f (p : Plane) := terminalPart (N := N) p.val.1 p.val.2 n
  have hc (p : Plane) (_ : p ∈ univ) : Continuous (f p) := terminal_cont _ _ _
  unfold residue
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc,mul_sum]
  refine (sum_le_sum (fun p _ ↦ uniform_heat_mass he ht p.property.ne hl hn)).trans_eq ?_
  rw [sum_planes]
  ring

open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D (evolve)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (even_overlap primitive_pair)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D (decreasing)

theorem time_integral (U : Ω) (X : Y) (p : ℕ) :
    ∑ s ∈ range p, mass (evolve U 0 s X) ≤ 16 * pairing X (resolver U p X) := by
  rw [resolver_val,primitive_pair,← mul_assoc,show (16:ℝ) * (1/16) = 1 by norm_num,one_mul]
  exact sum_le_sum fun s _ ↦ by
    rw [← even_overlap]
    exact decreasing U X (by omega : s ≤ s+s)

theorem integrated_residual (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    t * ∑ s ∈ range p, E t N (terminalPart i j s) ≤ 8752 * V := by
  have hs (s : ℕ) (_ : s ∈ range p) := terminal_cont (N := N) i j s
  have hc := continuous_charPlaq G su2FundRep
  have hh := ymExpect4D_mono G hc t N
    (continuous_finsetSum (range p) hs)
    (continuous_const.mul (pairing_cont (X := raw i j) (Z := potential i j p)
      (raw_field i j).cont (potential_cont _ _ _)))
    (fun U ↦ time_integral U (magnetic U i j) p)
  change _ ≤ E t N (fun U ↦ 16 * pairing (raw i j U) (potential i j p U)) at hh
  rw [Peristrophe.ymExpect4D_sum hc t (range p) (terminalPart i j) hs,
    ymExpect4D_const_mul] at hh
  have hu := uniform_green he ht h hk hp
  unfold responseEnergy bracket at hu
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,hu]

end
end Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D
