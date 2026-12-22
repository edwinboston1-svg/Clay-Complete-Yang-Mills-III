/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D
import Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D

/-!
# The displaced projection controlled by the diagonal harmonic energy

For two cubes separated by at least 4s + 3 the Wilson covariance is
bounded by the second moment of the exterior prediction at radius s.
Use a sequence of auxiliary tori on which both sides have quantified
limits after multiplication by the square of the coupling. The
limiting inequality has constant one and concerns only the infinite
lattice. It gives an inverse fourth power for every projection entry.

-/

namespace Aperanton.TheDisplacedProjectionBoundFromTwoWilsonBalls4D

open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (width atSite)
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D (chart_outside)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D (energyAt two_cubes)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D (kernelEnergy totalPrice)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
  (simultaneous_kernel)
open Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D (all_pairs)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D
  (pairKernel pairKernel_entry entry cubePairCost)
open Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
  (entryPrice energy_growth)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

variable {s t : ℕ} {x : SiteZ4}

theorem comparison (hs : 1 ≤ s) (hx : 4 * s + 3 ≤ infNormZ4 x)
    (ht : infNormZ4 x ≤ t) :
    (t : ℝ) * (pairKernel x - kernelEnergy s) ≤ cubePairCost 1 6 1 / 4 + totalPrice 1 6 1 1 := by
  let M := 16 * t ^ 36
  let m := 8 * t ^ 36
  let β := (t : ℝ) ^ 300
  have ht' : 2 ≤ t := by omega
  have hu : t ≤ t ^ 36 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < t by omega) (show 1 ≤ 36 by decide)
  have hm : 2 ≤ m := by unfold m; omega
  have he : M = 2 * m := by unfold M m; ring
  have : NeZero M := ⟨by omega⟩
  let z := (0 : Site4D (cube4 M))
  let w := atSite z x
  let A := β ^ 2 * cubeCubeCov G₂ χ β z w
  let B := β ^ 2 * energyAt M β s
  have hd : 4 * s + 3 ≤ torusInfDist M z w := by
    have hM : width t ≤ M := by unfold width M; omega
    exact chart_outside hM z ht (show 4 * s + 2 < infNormZ4 x by omega)
  have hab : A ≤ B := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (two_cubes β z w hs hd)) (sq_nonneg _)
  have h₁ : (t : ℝ) ^ 18 * |A - pairKernel x| ≤ cubePairCost 1 6 1 / 4 :=
    all_pairs he hm ht' le_rfl (le_refl β) z (x := x) (by omega)
  have h₂ : (t : ℝ) ^ 10 * |B - kernelEnergy s| ≤ totalPrice 1 6 1 1 :=
    simultaneous_kernel (s := s) he hm ht' (by omega) le_rfl (le_refl β)
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h (k : ℕ) (hk : 1 ≤ k) : (t : ℝ) ≤ (t : ℝ) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ ht₁ hk
  have ha := (mul_le_mul (h 18 (by decide)) le_rfl (abs_nonneg (A - pairKernel x))
    (by positivity)).trans h₁
  have hb := (mul_le_mul (h 10 (by decide)) le_rfl (abs_nonneg (B - kernelEnergy s))
    (by positivity)).trans h₂
  have hc : pairKernel x - kernelEnergy s ≤ |A - pairKernel x| + |B - kernelEnergy s| := by
    linarith only [hab,neg_le_abs (A - pairKernel x),le_abs_self (B - kernelEnergy s)]
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg t)).trans
    ((mul_add _ _ _).trans_le (add_le_add ha hb))

theorem pairKernel_le_kernelEnergy (hs : 1 ≤ s) (hx : 4 * s + 3 ≤ infNormZ4 x) :
    pairKernel x ≤ kernelEnergy s := by
  by_contra! hh
  let C := cubePairCost 1 6 1 / 4 + totalPrice 1 6 1 1
  have hd := sub_pos.mpr hh
  obtain ⟨u,hu⟩ := exists_nat_gt (C / (pairKernel x - kernelEnergy s))
  let t := max (infNormZ4 x) u
  have ht : (u : ℝ) ≤ t := by exact_mod_cast le_max_right (infNormZ4 x) u
  exact (not_lt_of_ge (comparison hs hx (le_max_left (infNormZ4 x) u)))
    ((div_lt_iff₀ hd).mp (hu.trans_le ht))

theorem pairKernel_upper (hs : 1 ≤ s) (hx : 4 * s + 3 ≤ infNormZ4 x) :
    (s : ℝ) ^ 8 * pairKernel x ≤ (3/8) * entryPrice ^ 2 :=
  (mul_le_mul_of_nonneg_left ((pairKernel_le_kernelEnergy hs hx).trans (le_abs_self _))
    (by positivity)).trans (energy_growth s)

theorem global_projection_entry_decay (hs : 1 ≤ s) (hx : 4 * s + 3 ≤ infNormZ4 x)
    (q p : CubeFace4D) : (s : ℝ) ^ 4 * |entry x q p| ≤ 24 * entryPrice := by
  have h := (mul_le_mul_of_nonneg_left (pairKernel_entry x q p)
    (show 0 ≤ (s : ℝ) ^ 8 by positivity)).trans (pairKernel_upper hs hx)
  refine le_of_sq_le_sq ?_ (by unfold entryPrice; positivity)
  rw [mul_pow,sq_abs,←pow_mul,show 4 * 2 = 8 by decide]
  linarith only [h]

end
end Aperanton.TheDisplacedProjectionBoundFromTwoWilsonBalls4D
