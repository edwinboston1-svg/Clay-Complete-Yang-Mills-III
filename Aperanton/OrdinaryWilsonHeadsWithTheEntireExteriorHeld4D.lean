/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D

/-!
# Ordinary prediction of both Wilson heads with the whole exterior held

Apply root 2927 to the actual probability Haar patch integral, using
root 2803 to remove the auxiliary kernel. Every required BallLink must
be free. In particular a periodic one-face mean does not suffice.
Take a common radius and constant before the choice of exterior or
stencil. The ordinary periodic subtraction cancels between exteriors.

This proves the fixed-threshold held estimate of the signed scalar
calculation. It gives no tilted rarity estimate. It does not assert
the quantitative choice of radius in the paper or close CG418 (51).
-/

namespace Aperanton.OrdinaryWilsonHeadsWithTheEntireExteriorHeld4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.Peristrophe
open Aperanton.RegionConditionalExpectation4D
  (patchLinks continuous_patchLinks_left patchLinks_of_not_mem)
open Aperanton.WilsonContactHead (electric magnetic raw raw_cont raw_eq)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
  (deficit deficit_cont)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (curvBilinear_charPlaq_trace_and_deficit_le)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.ClayCompleteJaffeWittenTarget4D (orientedPlaqHolonomy4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (icnrParTransSpatialPlaq)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (su2_rough_chance_le)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (stepSetCondExpectW_zero)
open Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D (mean den_pos)
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D (pin centeredHead electricMagnetic)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

local notation "G" => SU2Group
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "L" => Link4D N
local notation "Ω" => (L → G)
local notation "Λ" => Site4D N

variable (T : Link4D (cube4 M) → Prop) [DecidablePred T]

def patchMean (β : ℝ) (U : Ω) (f : Ω → ℝ) :=
  mean (Measure.pi fun _ : Subtype T ↦ probHaar G)
    (fun u ↦ wilsonBoltzmann4D chi β (patchLinks T u U)) (fun u ↦ f (patchLinks T u U))

omit [NeZero M] in
theorem pin_preserved (h : L → Option G) (e : L) (z : G) (U : Ω)
    (he : ¬ T e) (hh : ∀ l, T l → h l = none) (u : Subtype T → G) :
    pin h e z (patchLinks T u U) = patchLinks T u (pin h e z U) := by
  funext l
  by_cases hl : T l
  · have hn : l ≠ e := fun hle ↦ he (hle ▸ hl)
    simp [pin, hn, hh l hl, patchLinks, hl]
  rw [show pin h e z (patchLinks T u U) l = pin h e z U l by
    simp only [pin, patchLinks_of_not_mem T u U hl]]
  exact (patchLinks_of_not_mem T u (pin h e z U) hl).symm

def bad (d : ℝ) (p : Plaquette4D N) (U : Ω) :=
  {g : G | d ≤ 2 - chi g}.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U p)

omit [NeZero M] in
theorem bad_eq (d : ℝ) (p : Plaquette4D N) (U : Ω) :
    bad d p U = if d ≤ deficit p U then (1 : ℝ) else 0 := by
  simp only [bad, Set.indicator, Set.mem_ofPred_eq, deficit]
  rfl

theorem held_face {d : ℝ} (hd : 0 < d) :
    ∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (m : ℕ) [NeZero m]
      (S : Link4D (cube4 m) → Prop) [DecidablePred S] (U : Link4D (cube4 m) → G)
      (β : ℝ) (p : Plaquette4D (cube4 m)),
      0 ≤ β → 2*r < m → (∀ l, BallLink p.1 r l → S l) →
      patchMean S β U (bad d p) ≤ C * Real.exp (-(β*(d/4))) := by
  obtain ⟨r,C,hC,hall⟩ := su2_rough_chance_le hd
  refine ⟨r,C,hC,?_⟩
  intro m hm S inst U β p hb hn hs
  have hh := hall (cube4 m) (cube4 m) p S (fun _ ↦ 1) β 0 1 U
    (fun _ ↦ hn) hs continuous_const (fun _ ↦ zero_lt_one) hb (fun _ _ _ ↦ by simp)
  rw [stepSetCondExpectW_zero G continuous_const] at hh
  simp only [mul_one, zero_sub] at hh
  exact hh

omit [NeZero M] in
theorem raw_small {d : ℝ} {k l : Fin 4} (hkl : k < l) (x : Λ) (U : Ω)
    (h₀ : deficit (electric x) U ≤ d)
    (h₁ : deficit (magnetic hkl x) U ≤ d)
    (h₂ : deficit (magnetic hkl (shiftSite4D x 0)) U ≤ d) :
    |raw k l x U| ≤ 16*d := by
  have bound (A B : G) :
      |curvBilinear chi A B| ≤ 2 * ((2 - chi A) + (2 - chi B)) := by
    simpa only [Nat.cast_ofNat] using
      (curvBilinear_charPlaq_trace_and_deficit_le su2FundRep A B).2
  have htop := bound (orientedPlaqHolonomy4D U x 0 1) (icnrParTransSpatialPlaq U x k l)
  have hc : chi (icnrParTransSpatialPlaq U x k l) =
      chi (orientedPlaqHolonomy4D U (shiftSite4D x 0) k l) :=
    charPlaq_conj G su2FundRep (U (x, 0)) _
  rw [hc] at htop
  have hbase := bound (orientedPlaqHolonomy4D U x 0 1) (orientedPlaqHolonomy4D U x k l)
  change 2 - chi (orientedPlaqHolonomy4D U x 0 1) ≤ d at h₀
  change 2 - chi (orientedPlaqHolonomy4D U x k l) ≤ d at h₁
  change 2 - chi (orientedPlaqHolonomy4D U (shiftSite4D x 0) k l) ≤ d at h₂
  rw [raw_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [htop,hbase,h₀,h₁,h₂]

omit [NeZero M] in
theorem raw_any (k l : Fin 4) (x : Λ) (U : Ω) : |raw k l x U| ≤ 16 := by
  have hc (p q : G) : |2 * curvBilinear chi p q| ≤ 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : |curvBilinear chi p q| ≤ 4 :=
      ((abs_sub _ _).trans (add_le_add (su2_abs_charPlaq_le_two (p⁻¹*q))
        (su2_abs_charPlaq_le_two (p*q)))).trans (by norm_num)
    linarith only [h]
  rw [raw_eq]
  exact ((abs_sub _ _).trans (add_le_add (hc _ _) (hc _ _))).trans (by norm_num)

omit [NeZero M] in
theorem raw_free {d : ℝ} (hd : 0 < d) {k l : Fin 4} (hkl : k < l) (x : Λ) (U : Ω) :
    |raw k l x U| ≤ 16*(d + bad d (electric x) U + bad d (magnetic hkl x) U +
      bad d (magnetic hkl (shiftSite4D x 0)) U) := by
  have hn (p : Plaquette4D N) : 0 ≤ bad d p U := by
    rw [bad_eq]
    split <;> norm_num
  have hc : |raw k l x U| ≤ 16 := raw_any _ _ _ _
  by_cases h : 1 ≤ bad d (electric x) U + bad d (magnetic hkl x) U +
      bad d (magnetic hkl (shiftSite4D x 0)) U
  · linarith only [hd,h,hc]
  have hl (p : Plaquette4D N) (hp : bad d p U < 1) : deficit p U ≤ d := by
    rw [bad_eq] at hp
    split at hp
    · exact False.elim (lt_irrefl _ hp)
    exact (lt_of_not_ge (by assumption)).le
  have h₀ := hn (electric x)
  have h₁ := hn (magnetic hkl x)
  have h₂ := hn (magnetic hkl (shiftSite4D x 0))
  have hh := raw_small (d := d) hkl x U (hl _ (by linarith only [h,h₁,h₂]))
    (hl _ (by linarith only [h,h₀,h₂])) (hl _ (by linarith only [h,h₀,h₁]))
  linarith only [hh,h₀,h₁,h₂]

local notation "μ" => (Measure.pi fun _ : Subtype T ↦ probHaar G)

set_option maxHeartbeats 1000000 in
-- Normalize the integrals of the three face indicators.
theorem patch_raw {d b : ℝ} (hd : 0 < d) {k l : Fin 4} (hkl : k < l)
    (β : ℝ) (x : Λ) (U : Ω)
    (h₀ : patchMean T β U (bad d (electric x)) ≤ b)
    (h₁ : patchMean T β U (bad d (magnetic hkl x)) ≤ b)
    (h₂ : patchMean T β U (bad d (magnetic hkl (shiftSite4D x 0))) ≤ b) :
    |patchMean T β U (raw k l x)| ≤ 16*(d+3*b) := by
  let W := fun (u : Subtype T → G) ↦ wilsonBoltzmann4D chi β (patchLinks T u U)
  have cp := continuous_patchLinks_left T U
  have cw : Continuous W :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp cp
  have hp (u) : 0 < W u := wilsonBoltzmann4D_pos _ _ _
  let B := fun (p : Plaquette4D N) u ↦ W u * bad d p (patchLinks T u U)
  have ci (p : Plaquette4D N) : Integrable (B p) μ := by
    let S := {u | d ≤ deficit p (patchLinks T u U)}
    have hm : MeasurableSet S :=
      (isClosed_le continuous_const ((deficit_cont p).comp cp)).measurableSet
    have he : B p = S.indicator W := by
      funext u
      by_cases h : d ≤ deficit p (patchLinks T u U) <;>
        simp [B, bad_eq, Set.indicator, S, h]
    rw [he]
    exact (intC cw).indicator hm
  let p := electric x
  let q := magnetic hkl x
  let r := magnetic hkl (shiftSite4D x 0)
  have hz := den_pos μ cw hp
  have hi : |∫ u, W u * raw k l x (patchLinks T u U) ∂μ| ≤
      ∫ u, 16 * (W u * d + B p u + B q u + B r u) ∂μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono
      (intC (cw.mul ((raw_cont _ _ _).comp cp)).abs)
      (((((intC (cw.mul continuous_const)).add (ci p)).add (ci q)).add (ci r)).const_mul _) ?_)
    intro u
    change |W u * raw k l x (patchLinks T u U)| ≤ 16 * (W u * d + B p u + B q u + B r u)
    rw [abs_mul, abs_of_pos (hp u)]
    refine (mul_le_mul_of_nonneg_left (raw_free hd hkl x _) (hp u).le).trans_eq ?_
    unfold B p q r
    ring
  have cd : Integrable (fun u ↦ W u * d) μ := intC (cw.mul continuous_const)
  erw [integral_const_mul, integral_add ((cd.add (ci p)).add (ci q)) (ci r),
    integral_add (cd.add (ci p)) (ci q), integral_add cd (ci p), integral_mul_const] at hi
  have ha (j : Plaquette4D N) (h : patchMean T β U (bad d j) ≤ b) :
      (∫ u, B j u ∂μ) ≤ b * ∫ u, W u ∂μ := (div_le_iff₀ hz).mp h
  change |(∫ u, W u * raw k l x (patchLinks T u U) ∂μ) / (∫ u, W u ∂μ)| ≤ _
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
  linarith only [hi,ha p h₀,ha q h₁,ha r h₂]

/-- The same threshold, constant and radius work before the head pair,
the size and the entire held configuration are specified. -/
theorem held_heads {d : ℝ} (hd : 0 < d) :
    ∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (m : ℕ) [NeZero m]
      (S : Link4D (cube4 m) → Prop) [DecidablePred S] (U : Link4D (cube4 m) → G)
      (β : ℝ) (x : Site4D (cube4 m)) (k l : Fin 4),
      0 ≤ β → 2*r < m → k < l → (∀ e, BallLink x r e → S e) →
      (∀ e, BallLink (shiftSite4D x 0) r e → S e) →
      |patchMean S β U (raw k l x)| ≤ 16*(d+3*C*Real.exp (-(β*(d/4)))) := by
  obtain ⟨r,C,hC,hall⟩ := held_face hd
  refine ⟨r,C,hC,?_⟩
  intro m hm S inst U β x k l hb hn hkl h₀ h₁
  rw [mul_assoc (3:ℝ)]
  exact patch_raw S hd hkl β x U (hall m S U β _ hb hn h₀)
    (hall m S U β _ hb hn h₀) (hall m S U β _ hb hn h₁)

theorem patch_center (β : ℝ) (b : Bool) (x : Λ) (U : Ω) :
    patchMean T β U (centeredHead β b x) =
      patchMean T β U (electricMagnetic b x) -
        ymExpect4D G chi β N (electricMagnetic b 0) := by
  let W := fun (u : Subtype T → G) ↦ wilsonBoltzmann4D chi β (patchLinks T u U)
  have cp := continuous_patchLinks_left T U
  have cw : Continuous W :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp cp
  have hz := den_pos μ cw (fun u ↦ wilsonBoltzmann4D_pos _ _ _)
  have cf := (Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D.head_cont b x).comp cp
  unfold patchMean mean centeredHead
  simp only [mul_sub]
  erw [integral_sub (intC (cw.mul cf)) (intC (cw.mul continuous_const)),
    integral_mul_const, sub_div, mul_div_cancel_left₀ _ hz.ne']
  rfl

theorem oscillation (β : ℝ) (b : Bool) (x : Λ) (U V : Ω) {A : ℝ}
    (hu : |patchMean T β U (electricMagnetic b x)| ≤ A)
    (hv : |patchMean T β V (electricMagnetic b x)| ≤ A) :
    |patchMean T β U (centeredHead β b x) - patchMean T β V (centeredHead β b x)| ≤
      2*A := by
  rw [patch_center, patch_center, sub_sub_sub_cancel_right]
  exact ((abs_sub _ _).trans (add_le_add hu hv)).trans_eq (by ring)

end
end Aperanton.OrdinaryWilsonHeadsWithTheEntireExteriorHeld4D
