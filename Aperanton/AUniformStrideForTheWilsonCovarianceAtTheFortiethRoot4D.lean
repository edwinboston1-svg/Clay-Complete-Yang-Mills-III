/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DisplacedWilsonPairAtThePriceOfTwoPowers4D

/-!
# An exponential lower bound with a stride proportional to the fortieth root

Use the separated covariance on one annulus near distance 16s to
start a progression of stride 2s. Enlarge the enclosing ball by one
fixed factor so that the error pays at most half the lower bound.
The estimate for the preceding height and the propagated ratio
then use exactly the same constants as for a fixed displacement.

-/

namespace Aperanton.AUniformStrideForTheWilsonCovarianceAtTheFortiethRoot4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (width atSite)
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D (chart_outside)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (cont raw raw_full shell_eq raw_nonneg)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (power_window uniformConstant uniformConstant_pos)
open Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D
  (kernel_lower pairFloor pairFloor_pos)
open Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D

open Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D
  (energyAt initial initial_pos ratio ratio_ge last_height height_energy)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (pairKernel)
open Aperanton.DisplacedWilsonPairAtThePriceOfTwoPowers4D (pairPrice all_pairs)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M m t s R : ℕ} [NeZero M] {β : ℝ}

def enlargement : ℕ := max 80 ⌈pairPrice / initial⌉₊

theorem enlargement_ge : 80 ≤ enlargement := le_max_left _ _

theorem enlargement_pays : pairPrice ≤ (enlargement : ℝ) ^ 4 * initial := by
  have h : pairPrice / initial ≤ enlargement :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h₁ : (1 : ℝ) ≤ enlargement := by
    exact_mod_cast ((show 1 ≤ 80 by decide).trans enlargement_ge)
  exact (div_le_iff₀ initial_pos).mp (h.trans (le_self_pow₀ h₁ (by decide)))

theorem separated (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (ht : enlargement * s ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    ∃ x : SiteZ4, 16 * s + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 32 * s + 5 ∧
      initial ≤ (s : ℝ) ^ 8 * (β ^ 2 * cubeCubeCov G₂ χ β
        (0 : Site4D (cube4 M)) (atSite 0 x)) := by
  have ht' := (Nat.mul_le_mul_right s enlargement_ge).trans ht
  obtain ⟨x,hx,hy,hp⟩ := kernel_lower (show 1 ≤ 16 * s by omega)
  refine ⟨x,hx,by omega,?_⟩
  have hc : 2 * initial ≤ (s : ℝ) ^ 8 * pairKernel x := by
    unfold initial
    push_cast at hp
    linarith only [hp]
  have h := (all_pairs he hm hs (x := x) (by omega) (by omega) hM hb).trans enlargement_pays
  have hw : (enlargement : ℝ) ^ 4 * (s : ℝ) ^ 8 ≤ (s : ℝ) ^ 4 * (t : ℝ) ^ 4 := by
    have ha : (enlargement : ℝ) * s ≤ t := by exact_mod_cast ht
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ha 4) (by positivity : 0 ≤ (s : ℝ) ^ 4))
    ring
  have hh := (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans h
  rw [mul_assoc] at hh
  have hE : 0 < enlargement := (by decide : 0 < 80).trans_le enlargement_ge
  have hw' := le_of_mul_le_mul_left hh (by positivity : 0 < (enlargement : ℝ) ^ 4)
  rw [←abs_of_nonneg (show 0 ≤ (s : ℝ) ^ 8 by positivity),←abs_mul,mul_sub] at hw'
  linarith only [hc,(abs_le.mp hw').1]

theorem stride_ratio (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (ht : enlargement * s ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    ∃ a : ℕ, 6 * s ≤ a ∧ a ≤ 14 * s + 2 ∧
      initial ≤ (s : ℝ) ^ 8 * (β ^ 2 * height M χ β (a + 2 * s)) ∧
      height M χ β a ≤ ratio * height M χ β (a + 2 * s) := by
  have ht' := (Nat.mul_le_mul_right s enlargement_ge).trans ht
  have hh : t ≤ t ^ 4 := Nat.le_self_pow (by decide) _
  obtain ⟨x,hx,hy,hp⟩ := separated he hm hs ht hM hb
  obtain ⟨k,_,h₁,h₂,hc⟩ := axial_height he cont (charPlaq_conj G₂ su2FundRep)
    (charPlaq_inv G₂ su2FundRep) β (0 : Site4D (cube4 M)) x (by omega) (by omega)
  have hlo := hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (sq_nonneg β)) (by positivity))
  let a := k - 2 * s
  have heq : a + 2 * s = k := by unfold a; omega
  have hs' : s ≤ t := by omega
  have hβ : (s : ℝ) ^ 40 ≤ β :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs' : (s : ℝ) ≤ t) _).trans hb
  have hpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hu := height_energy (M := M) (k := a) β hs (by omega) (by omega)
  have hd := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (sq_nonneg β))
    (show (0 : ℝ) ≤ (s : ℝ) ^ 8 by positivity)).trans
      (power_window he hm hs ((Nat.pow_le_pow_left hs' 4).trans (by omega)) hβ)
  have hl : uniformConstant ≤ ratio * initial :=
    (div_le_iff₀ initial_pos).mp (le_max_right _ _)
  have hf := (hd.trans hl).trans (mul_le_mul_of_nonneg_left hlo (zero_le_one.trans ratio_ge))
  refine ⟨a,by omega,by omega,by rw [heq]; exact hlo,?_⟩
  rw [heq]
  apply le_of_mul_le_mul_left _ (show 0 < (s : ℝ) ^ 8 * β ^ 2 by positivity)
  linarith only [hf]

theorem power_stride_floor (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (ht : enlargement * s ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β)
    (hR : 1 ≤ R) (hr : 16 * R ≤ M) :
    initial ≤ (s : ℝ) ^ 8 * (β ^ 2 * (ratio ^ (R / s) * energyAt M β R)) := by
  have ht' := (Nat.mul_le_mul_right s enlargement_ge).trans ht
  have hh' : t ≤ t ^ 4 := Nat.le_self_pow (by decide) _
  obtain ⟨a,ha,ha',h₀,h₁⟩ := stride_ratio he hm hs ht hM hb
  have hh := last_height hs (by omega : 256 * s ≤ M) hr ha ha'
  have hu := height_energy β hR hh.1 hh.2
  have hv : a + (R / s + 1) * (2 * s) < m := by
    have := hh.2
    omega
  have hp := propagate he cont (charPlaq_conj G₂ su2FundRep)
    (charPlaq_inv G₂ su2FundRep) β hv (zero_le_one.trans ratio_ge) h₁
  exact h₀.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans ratio_ge) _)))
    (sq_nonneg β)) (by positivity))

end
end Aperanton.AUniformStrideForTheWilsonCovarianceAtTheFortiethRoot4D
