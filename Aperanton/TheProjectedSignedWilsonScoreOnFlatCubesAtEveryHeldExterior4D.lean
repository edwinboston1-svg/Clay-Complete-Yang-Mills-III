/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OppositeLinkRotationsAndTheCostOfFlatWilsonCubes4D

/-!
# The part of a conditional score carried by flat cubes

The marginal partition is retained. Every exterior is allowed, on any
set leaving the selected links free. Small energy here is for the sampled
fine field. Sources on the free links would change the comparison.
The response supported on the complementary energies is not estimated.
-/

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.RegionConditionalExpectation4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
  (regionCondExpect_pos)
open Aperanton.LeastFramesOnABox4D (energy)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
  (cubeBox boxField)
open Aperanton.OppositeLinkRotationsAndTheCostOfFlatWilsonCubes4D
namespace Aperanton.TheProjectedSignedWilsonScoreOnFlatCubesAtEveryHeldExterior4D

noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
local notation "Ω" => (Link4D N → G)

/-- Transfer an integrated test against all continuous exterior weights
to the normalized filling at *every* exterior, using full support. -/
theorem all_exteriors (P : Link4D N → Prop) [DecidablePred P] {β c : ℝ}
    {X Y : Ω → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (ht : ∀ H : Ω → ℝ, Continuous H → (∀ U, 0 ≤ H U) →
      (∀ U V, (∀ e, ¬ P e → U e = V e) → H U = H V) →
      c * ymExpect4D G χ β N (fun U ↦ H U * X U) ≤
        ymExpect4D G χ β N (fun U ↦ H U * Y U)) (W : Ω) :
    c * regionCondExpect G χ β P X W ≤ regionCondExpect G χ β P Y W := by
  let A := regionCondExpect G χ β P X
  let B := regionCondExpect G χ β P Y
  let H := fun U ↦ max 0 (c * A U - B U)
  have hs := continuous_charPlaq G su2FundRep
  have ha : Continuous A := (continuous_regionCondExpect G hs β P hx).2
  have hb : Continuous B := (continuous_regionCondExpect G hs β P hy).2
  have hc : Continuous H := continuous_const.max ((continuous_const.mul ha).sub hb)
  have hd : ∀ U V, (∀ e, ¬ P e → U e = V e) → H U = H V := by
    intro U V h
    unfold H A B
    rw [regionCondExpect_congr_exterior G χ β P X h, regionCondExpect_congr_exterior G χ β P Y h]
  have h := ht H hc (fun _ ↦ le_max_left _ _) hd
  rw [ymExpect4D_mul_regionCondExpect_eq G hs β P hc hx hd,
    ymExpect4D_mul_regionCondExpect_eq G hs β P hc hy hd] at h
  let Z := fun U ↦ c * (H U * A U) - H U * B U
  have hz : Continuous Z := (continuous_const.mul (hc.mul ha)).sub (hc.mul hb)
  have hn : ∀ U, Z U = H U ^ 2 := by
    intro U
    unfold Z H
    rcases le_total 0 (c * A U - B U) with hu|hu
    · rw [max_eq_right hu]
      ring
    · rw [max_eq_left hu]
      ring
  have hzero : ymExpect4D G χ β N Z ≤ 0 := by
    unfold Z
    rw [ymExpect4D_sub G hs β N (F := fun U ↦ c * (H U * A U)) (F' := fun U ↦ H U * B U)
      (continuous_const.mul (hc.mul ha)) (hc.mul hb), ymExpect4D_const_mul G χ β N]
    exact sub_nonpos.mpr h
  by_contra! hbad
  have hw : 0 < H W := lt_max_of_lt_right (sub_pos.mpr hbad)
  have hμ : (linkHaar4D G N).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hprod : Continuous (fun U ↦ wilsonBoltzmann4D χ β U * Z U) :=
    (continuous_wilsonBoltzmann4D G hs β).mul hz
  apply hzero.not_gt
  unfold ymExpect4D
  refine div_pos ?_ (wilsonPartition4D_pos G hs β N)
  refine integral_pos_of_integrable_nonneg_nonzero (x := W) hprod
    (integrable_continuous_linkHaar4D G hprod) ?_ ?_
  · intro U
    change 0 ≤ wilsonBoltzmann4D χ β U * Z U
    rw [hn]
    exact mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (sq_nonneg _)
  · rw [hn]
    exact (mul_pos (wilsonBoltzmann4D_pos _ _ _) (pow_pos hw 2)).ne'

variable {L : ℕ} {Nc : Fin 4 → ℕ}

theorem conditional_laplace (hL : 0 < L) (hf : ∀ μ, N μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    {F : Ω → ℝ} (hF : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hi : ∀ (i : Fin 4 → Fin L) g U, F (linkMul (edge y i) g U) = F U)
    {β : ℝ} (hb : 0 ≤ β) (P : Link4D N → Prop) [DecidablePred P]
    (hfree : ∀ j : Fin 4 → Fin L, P (edge y j)) (W : Ω) :
    (1 + toll) ^ (L ^ 4) * regionCondExpect G χ β P (fun U ↦
      F U * Real.exp (-(64 * (1 + β)) * energy (cubeBox L) (boxField L y U))) W ≤
        regionCondExpect G χ β P F W := by
  refine all_exteriors P
    (hF.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_cube L y)))) hF ?_ W
  intro H hc h0 he
  have hfix : ∀ (i : Fin 4 → Fin L) g U, H (linkMul (edge y i) g U) = H U := by
    intro i g U
    apply he
    intro e hen
    have hne : e ≠ edge y i := fun h ↦ hen (h.symm ▸ hfree i)
    simp [linkMul, hne]
  have h := laplace_cube hL hf h4 y (F := fun U ↦ H U * F U) (hc.mul hF)
    (fun U ↦ mul_nonneg (h0 U) (hn U)) (fun i g U ↦ by rw [hi, hfix]) hb
  simp only [mul_assoc] at h ⊢
  exact h

/-- The whole contribution of an arbitrary bounded signed test supported
on the small energies. Its center can be the global one. -/
theorem hidden_score (hL : 0 < L) (hf : ∀ μ, N μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    {F : Ω → ℝ} (hF : Continuous F) (hn : ∀ U, 0 < F U)
    (hi : ∀ (i : Fin 4 → Fin L) g U, F (linkMul (edge y i) g U) = F U)
    {β : ℝ} (hb : 0 ≤ β) (a : ℝ) (ha : 64 * (1 + β) * a ≤ rate * L ^ 4)
    (P : Link4D N → Prop) [DecidablePred P]
    (hfree : ∀ j : Fin 4 → Fin L, P (edge y j))
    {X : Ω → ℝ} {K : ℝ} (hx : ∀ U, |X U| ≤ K) (W : Ω) :
    0 < regionCondExpect G χ β P F W ∧
    |regionCondExpect G χ β P
      ({U : Ω | energy (cubeBox L) (boxField L y U) ≤ a}.indicator (fun U ↦ F U * X U)) W /
        regionCondExpect G χ β P F W| ≤ K * Real.exp (-(rate * L ^ 4)) := by
  let E := {U : Ω | energy (cubeBox L) (boxField L y U) ≤ a}
  let A := rate * (L : ℝ) ^ 4
  let B := fun U : Ω ↦ Real.exp (-(64 * (1 + β)) * energy (cubeBox L) (boxField L y U))
  have hs := continuous_charPlaq G su2FundRep
  have hd := regionCondExpect_pos hs β P hF hn W
  have hk : 0 ≤ K := (abs_nonneg _).trans (hx W)
  refine ⟨hd, ?_⟩
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have heq : Real.exp A = Real.exp (-A) * (1 + toll) ^ (L ^ 4) := by
    have ht := toll_pos
    rw [← Real.exp_log (by positivity : 0 < 1 + toll), ← Real.exp_nat_mul, ← Real.exp_add,
      Nat.cast_pow]
    congr 1
    unfold A rate
    ring
  have ht := conditional_laplace hL hf h4 y hF (fun U ↦ (hn U).le) hi hb P hfree W
  refine le_trans (b := K * Real.exp A *
    regionCondExpect G χ β P (fun U ↦ F U * B U) W) ?_ ?_
  · let J := E.indicator (fun U ↦ F U * X U)
    have hpoint : ∀ U, |J U| ≤ K * Real.exp A * (F U * B U) := by
      intro U
      by_cases hU : U ∈ E
      · have h1 : 1 ≤ Real.exp A * B U := by
          unfold B
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have hm := (mul_le_mul_of_nonneg_left (show energy (cubeBox L) (boxField L y U) ≤ a
            from hU) (by positivity : 0 ≤ 64 * (1 + β))).trans ha
          unfold A
          linarith only [hm]
        unfold J
        rw [Set.indicator_of_mem hU, abs_mul, abs_of_pos (hn U)]
        calc
          _ ≤ F U * K := mul_le_mul_of_nonneg_left (hx U) (hn U).le
          _ ≤ F U * K * (Real.exp A * B U) :=
            le_mul_of_one_le_right (mul_nonneg (hn U).le hk) h1
          _ = _ := by ring
      · unfold J
        rw [Set.indicator_of_notMem hU, abs_zero]
        exact mul_nonneg (mul_nonneg hk (Real.exp_pos _).le)
          (mul_nonneg (hn U).le (Real.exp_pos _).le)
    have hb' : Continuous B := Real.continuous_exp.comp
      (continuous_const.mul (continuous_cube L y))
    let u := fun V : Subtype P → G ↦ patchLinks P V W
    have hu : Continuous u := continuous_patchLinks_left P W
    have hw : Continuous (fun V ↦ wilsonBoltzmann4D χ β (u V) * (F (u V) * B (u V))) :=
      ((continuous_wilsonBoltzmann4D G hs β).comp hu).mul ((hF.mul hb').comp hu)
    have hD := regionCondPartition_pos G hs β P W
    unfold regionCondExpect
    rw [abs_div, abs_of_pos hD, ← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right ?_ hD.le
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ (Filter.Eventually.of_forall ?_))
    · exact (continuous_const.mul hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro V
      change |wilsonBoltzmann4D χ β (u V) * J (u V)| ≤
        K * Real.exp A * (wilsonBoltzmann4D χ β (u V) * (F (u V) * B (u V)))
      have hp := wilsonBoltzmann4D_pos χ β (u V)
      rw [abs_mul, abs_of_pos hp, mul_left_comm (K * Real.exp A)]
      exact mul_le_mul_of_nonneg_left (hpoint _) hp.le
  · rw [heq, ← mul_assoc K, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg hk (Real.exp_pos _).le)

open Aperanton.Peristrophe (cube4)
open Aperanton.WilsonContactHead (raw raw_cont)
open Aperanton.FineFibreGaussianShift4D (ymExpect4D_pos_of_pos)
open Aperanton.UVCompositeOperatorLocalization4D (ballLinkPred)
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
  (coreSum)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (sourceSum coreBoxAt torusInfDist_le_of_mem_coreBoxAt)
open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D (raw_reads abs_raw)

variable {J : Type*} [Fintype J] {M : ℕ} [NeZero M]

/-- Signed cores with the unaltered full denominator, including any
strictly positive continuous record weight missing the designated edges.
The number, signs and magnitudes of all coefficients are unrestricted. -/
theorem signed_wall (hL : 0 < L) (hf : ∀ μ, cube4 M μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    (R : ℕ) (z : J → Site4D (cube4 M)) (k l : J → Fin 4) (v : J → ℝ) (t : ℝ)
    (hmiss : ∀ i (j : Fin 4 → Fin L), ¬ ballLinkPred M (R / 2 + 2) (z i) (edge y j))
    {W : (Link4D (cube4 M) → G) → ℝ} (hw : Continuous W) (hp : ∀ U, 0 < W U)
    (hi : ∀ (i : Fin 4 → Fin L) g U, W (linkMul (edge y i) g U) = W U)
    {β : ℝ} (hb : 0 ≤ β) (a : ℝ) (ha : 64 * (1 + β) * a ≤ rate * L ^ 4)
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (hfree : ∀ j : Fin 4 → Fin L, P (edge y j))
    (W₀ : Link4D (cube4 M) → G) (m : ℝ) :
    let T := sourceSum (fun i ↦ coreSum (raw (k i) (l i)) (coreBoxAt M R (z i))) v
    let F := fun U ↦ W U * Real.exp (t * T U)
    0 < regionCondExpect G χ β P F W₀ ∧
    |regionCondExpect G χ β P
      ({U | energy (cubeBox L) (boxField L y U) ≤ a}.indicator (fun U ↦ F U * (T U - m))) W₀ /
        regionCondExpect G χ β P F W₀| ≤
      ((∑ i, |v i| * ((coreBoxAt M R (z i)).card * (16 : ℝ))) + |m|) *
        Real.exp (-(rate * L ^ 4)) := by
  intro T F
  have ht : Continuous T := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun x _ ↦ raw_cont _ _ x)
  have hc : Continuous F := hw.mul (Real.continuous_exp.comp (continuous_const.mul ht))
  have hn : ∀ U, 0 < F U := fun U ↦ mul_pos (hp U) (Real.exp_pos _)
  have hx : ∀ U, |T U - m| ≤ (∑ i, |v i| * ((coreBoxAt M R (z i)).card * (16 : ℝ))) + |m| := by
    intro U
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    unfold T sourceSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold coreSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ ↦ abs_raw (k i) (l i) x U).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine hidden_score hL hf h4 y hc hn ?_ hb a ha P hfree (X := fun U ↦ T U - m) hx W₀
  intro j g U
  have he : T (linkMul (edge y j) g U) = T U := by
    unfold T sourceSum
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun d ↦ v i * d) ?_
    unfold coreSum
    refine Finset.sum_congr rfl fun x hx ↦ raw_reads (torusInfDist_le_of_mem_coreBoxAt hx) _ _ ?_
    intro e he
    have hne : e ≠ edge y j := fun h ↦ hmiss i j (h ▸ he)
    simp only [linkMul, ite_eq_right hne]
  unfold F
  rw [hi, he]

end
end Aperanton.TheProjectedSignedWilsonScoreOnFlatCubesAtEveryHeldExterior4D
