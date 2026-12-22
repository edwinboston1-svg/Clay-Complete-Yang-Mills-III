/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D
import Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D
import Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
import Aperanton.WilsonShellEnergyFromOneSeparatedPair4D

/-!
# Propagating a lower bound on conditional Wilson energy

On the even SU(2) torus, use a covariance on the annulus of scale
16t to obtain an axial reading at height at least 8t. One stride of
length 2t earlier, two disjoint balls of radius t give the complementary
upper estimate. The ratio of these estimates is a fixed constant.

Reflection positivity propagates that ratio to a distance of order R.
The two-ball estimate in the other direction then supplies a strictly
positive lower bound on the actual squared conditional mean at every
radius R up to a fixed fraction of the side. The number of factors
is the integer quotient R / t. No two-point matching input is used.
-/

namespace Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D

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
  (start separated pairFloor pairFloor_pos)
open Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M m t R k : ℕ} [NeZero M] {β : ℝ}

abbrev energyAt (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  raw β (Set.univ : Set (Link4D (cube4 M) → SU2Group)) r

/-! ## Two separated cube readings on the torus -/

theorem two_cubes (β : ℝ) (x y : Site4D (cube4 M)) (hR : 1 ≤ R)
    (hs : 4 * R + 3 ≤ torusInfDist M x y) :
    |cubeCubeCov G₂ χ β x y| ≤ energyAt M β R := by
  let σ : Fin 2 → Site4D (cube4 M) := ![x,y]
  have hh (i j : Fin 2) (hij : i ≠ j) :
      4 * R + 3 ≤ torusInfDist M (σ i) (σ j) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hs
    · exact hs.trans_eq (torusInfDist_symm M x y)
    exact (hij rfl).elim
  have h := abs_ymExpect4D_centred_prod_le_annulus_moment G₂ cont β
    (by decide : 1 ≤ 2) hR hR σ hh (plaqCubeCellField χ)
    (fun z ↦ continuous_plaqCubeCellField cont z) (plaqCubeCellField_shift χ)
    (plaqCubeCellField_local χ)
  have he : ymExpect4D G₂ χ β (cube4 M)
      (fun U ↦ ∏ i : Fin 2, centred χ β (cube4 M) (plaqCubeCellField χ) (σ i) U) =
      cubeCubeCov G₂ χ β x y := by
    have h' := faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov G₂ F₂ 1 β (cube4 M) x y
    simp only [faithfulRescaledCubeField,aff,one_pow,one_mul] at h'
    simp only [Fin.prod_univ_two]
    exact h'
  rw [he] at h
  simp only [sq_abs] at h
  rw [energyAt,← raw_full]
  refine h.trans ?_
  simp_rw [shell_eq]
  exact ymExpect4D_sq_annulusCondCentred_le G₂ cont β hR 0
    (ψ := plaqCubeCellField χ) (continuous_plaqCubeCellField cont 0)

theorem tick_separation {n : ℕ} (hn : 2 * n + 4 ≤ M) :
    n ≤ torusInfDist M 0 (tick M n) := by
  let x : SiteZ4 := fun i ↦ if i = 0 then n else 0
  have hx : infNormZ4 x = n := by
    apply le_antisymm
    · rw [infNormZ4,Finset.sup_le_iff]
      intro i _
      unfold x
      split <;> simp
    have h : (x 0).natAbs ≤ infNormZ4 x :=
      Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ _)
    simpa [x] using h
  have ht : tick M n = atSite (0 : Site4D (cube4 M)) x := by
    funext i
    by_cases hi : i = 0 <;> simp [tick,x,atSite,hi]
  rw [ht]
  by_contra! h
  have hh := chart_outside (r := n) hn (0 : Site4D (cube4 M)) hx.le (h.trans_eq hx.symm)
  exact lt_irrefl _ hh

theorem height_energy (β : ℝ) (hR : 1 ≤ R) (hk : 4 * R + 3 ≤ k + k + 1)
    (hM : 2 * (k + k + 1) + 4 ≤ M) :
    height M χ β k ≤ energyAt M β R :=
  (le_abs_self _).trans (two_cubes β _ _ hR (hk.trans (tick_separation hM)))

/-! ## The first ratio on a progression of stride 2t -/

def initial := pairFloor / 16 ^ 8
def ratio := max 1 (uniformConstant / initial)

theorem initial_pos : 0 < initial := div_pos pairFloor_pos (by norm_num)

theorem ratio_ge : 1 ≤ ratio := le_max_left _ _

omit [NeZero M] in
theorem available (ht : 1 ≤ t) (hM : 16 * (16 * t) ^ 36 ≤ M) :
    256 * t ≤ M ∧ t ^ 4 ≤ M := by
  have ha : 256 * t ≤ M :=
    (le_of_eq (by ring : 256 * t = 16 * (16 * t))).trans
      ((Nat.mul_le_mul_left 16 (Nat.le_self_pow (by decide) _)).trans hM)
  have hb : t ^ 4 ≤ (16 * t) ^ 36 :=
    (Nat.pow_le_pow_left (by omega : t ≤ 16 * t) 4).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨ha,hb.trans (le_trans (by omega : (16 * t) ^ 36 ≤ 16 * (16 * t) ^ 36) hM)⟩

theorem first_height (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hs : start ≤ 16 * t) (hM : 16 * (16 * t) ^ 36 ≤ M) (hb : (16 * (t : ℝ)) ^ 300 ≤ β) :
    ∃ k : ℕ, 8 * t ≤ k ∧ k ≤ 16 * t + 2 ∧
      initial ≤ (t : ℝ) ^ 8 * (β ^ 2 * height M χ β k) := by
  have hside := (available ht hM).1
  have hβ : (↑(16 * t : ℕ) : ℝ) ^ 300 ≤ β := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hb
  obtain ⟨x,hx,hy,hp⟩ := separated he hm hs hM hβ
  obtain ⟨k,_,h₁,h₂,hc⟩ := axial_height he cont (charPlaq_conj G₂ su2FundRep)
    (charPlaq_inv G₂ su2FundRep) β (0 : Site4D (cube4 M)) x (by omega) (by omega)
  refine ⟨k,by omega,by omega,?_⟩
  have h := (hp 0).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (sq_nonneg β)) (by positivity))
  unfold initial
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16 ^ 8)]
  push_cast at h
  linarith only [h]

theorem first_ratio (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hs : start ≤ 16 * t) (hM : 16 * (16 * t) ^ 36 ≤ M) (hb : (16 * (t : ℝ)) ^ 300 ≤ β) :
    ∃ a : ℕ, 6 * t ≤ a ∧ a ≤ 14 * t + 2 ∧
      initial ≤ (t : ℝ) ^ 8 * (β ^ 2 * height M χ β (a + 2 * t)) ∧
      height M χ β a ≤ ratio * height M χ β (a + 2 * t) := by
  obtain ⟨k,hk,hk',hlo⟩ := first_height he hm ht hs hM hb
  let a := k - 2 * t
  have heq : a + 2 * t = k := by unfold a; omega
  obtain ⟨hside,hMt⟩ := available ht hM
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hc : (t : ℝ) ^ 40 ≤ β := by
    refine le_trans ?_ hb
    exact (pow_le_pow_right₀ ht' (show 40 ≤ 300 by decide)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [ht']) 300)
  have hu := height_energy (M := M) (k := a) β ht (by omega) (by omega)
  have hd := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (sq_nonneg β))
    (show (0 : ℝ) ≤ (t : ℝ) ^ 8 by positivity)).trans (power_window he hm ht hMt hc)
  have hl : uniformConstant ≤ ratio * initial :=
    (div_le_iff₀ initial_pos).mp (le_max_right _ _)
  have hf := (hd.trans hl).trans (mul_le_mul_of_nonneg_left hlo (zero_le_one.trans ratio_ge))
  refine ⟨a,by omega,by omega,by rw [heq]; exact hlo,?_⟩
  rw [heq]
  apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ) ^ 8 * β ^ 2 by positivity)
  linarith only [hf]

/-! ## Propagation to the outer radius -/

omit [NeZero M] in
theorem last_height (ht : 1 ≤ t) (hM : 256 * t ≤ M) (hr : 16 * R ≤ M)
    {a : ℕ} (_ha : 6 * t ≤ a) (ha' : a ≤ 14 * t + 2) :
    let k := a + (R / t + 1) * (2 * t)
    4 * R + 3 ≤ k + k + 1 ∧ 2 * (k + k + 1) + 4 ≤ M := by
  intro k
  have hl := Nat.mod_add_div R t
  have hh := Nat.mod_lt R ht
  have e : k = a + 2 * (t * (R / t)) + 2 * t := by unfold k; ring
  omega

theorem energy_lower (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hs : start ≤ 16 * t) (hM : 16 * (16 * t) ^ 36 ≤ M) (hb : (16 * (t : ℝ)) ^ 300 ≤ β)
    (hR : 1 ≤ R) (hr : 16 * R ≤ M) :
    initial ≤ (t : ℝ) ^ 8 * (β ^ 2 * (ratio ^ (R / t) * energyAt M β R)) := by
  obtain ⟨a,ha,ha',h₀,h₁⟩ := first_ratio he hm ht hs hM hb
  have hh := last_height ht (available ht hM).1 hr ha ha'
  have hu := height_energy β hR hh.1 hh.2
  have hv : a + (R / t + 1) * (2 * t) < m := by
    have := hh.2
    omega
  have hp := propagate he cont (charPlaq_conj G₂ su2FundRep)
    (charPlaq_inv G₂ su2FundRep) β hv (zero_le_one.trans ratio_ge) h₁
  exact h₀.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans ratio_ge) _)))
    (sq_nonneg β)) (by positivity))

theorem energy_positive (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hs : start ≤ 16 * t) (hM : 16 * (16 * t) ^ 36 ≤ M) (hb : (16 * (t : ℝ)) ^ 300 ≤ β)
    (hR : 1 ≤ R) (hr : 16 * R ≤ M) : 0 < energyAt M β R := by
  by_contra! h
  have hz : energyAt M β R = 0 := le_antisymm h (raw_nonneg β MeasurableSet.univ _)
  have hh := energy_lower he hm ht hs hM hb hR hr
  rw [hz,mul_zero,mul_zero,mul_zero] at hh
  exact initial_pos.not_ge hh

/-- In particular a single fixed physical-fraction cutoff suffices for an
arbitrarily small exponential loss per lattice spacing. -/
theorem exponential_floor (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hs : start ≤ 16 * t) (hM : 16 * (16 * t) ^ 36 ≤ M) (hb : (16 * (t : ℝ)) ^ 300 ≤ β)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : Real.log ratio ≤ δ * t)
    (hR : 1 ≤ R) (hr : 16 * R ≤ M) :
    initial * Real.exp (-(δ * R)) ≤ (t : ℝ) ^ 8 * (β ^ 2 * energyAt M β R) := by
  have hp : 0 < ratio := zero_lt_one.trans_le ratio_ge
  have hh : ratio ^ (R / t) ≤ Real.exp (δ * R) := by
    rw [← Real.exp_log (pow_pos hp _),Real.log_pow,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (R / t))).trans ?_
    rw [mul_left_comm,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)) hd
  have hu := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ energyAt M β R from raw_nonneg β MeasurableSet.univ _)
  have h := (energy_lower he hm ht hs hM hb hR hr).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (sq_nonneg β)) (by positivity))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact h.trans_eq (by ring)

end
end Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D
