/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DiffusionOfTheWilsonShellsAndThePhysicalJointCap4D
import Aperanton.WilsonPredictableEntropyAndTheExactInnerPressure4D
import Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D

/-!
# A simultaneous bound on the error in the ordinary prediction

At any held exterior use an arbitrary finite adaptive tree of the noisy
bits of root 2962 outside the inner ball. Stop on the first large change
in one or more normalized posterior means. One continuous function of
the held exterior bounds the mass of that stop for every such tree.
Its ordinary periodic integral is exponentially small at the fifth
power, with both signed heads on the same record. There is no bound
here on the unchanged part or on the likelihood of a tilted record.
-/

namespace Aperanton.WilsonShellHeat
noncomputable section
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (cube4)
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.WilsonTimeSymmetries4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.Klitys
open Aperanton.WilsonPredictableEntropyAndTheExactInnerPressure4D
  (Q Q_pos Q_const Outside pressure_insert Config Bit headField continuous_headField)
open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D (raw_reads abs_raw)
open Aperanton.WilsonContactHead (raw raw_cont)
open Real (exp exp_pos)

variable {M : ℕ} [NeZero M] {J : Type} [Fintype J]
local notation "Ω" => Config M
local notation "S" => Site4D (cube4 M)

inductive Policy (M : ℕ) where
  | done
  | ask (i : Bit (Config M)) (yes no : Policy M)

def legal (R : ℕ) (z : S) : Policy M → Prop
  | .done => True
  | .ask i y n => Outside R z i.plus ∧ legal R z y ∧ legal R z n

def exceeded (E : (Ω → ℝ) → ℝ) (X : J → Ω → ℝ) (η : ℝ) (A : Ω → ℝ) : Prop :=
  ∃ j, η < |E (fun U ↦ A U * X j U) / E A|

open scoped Classical in
/-- The mass is relative to the original field law. A includes all
the observed signs up to the current node, including free observations. -/
def stopped (E : (Ω → ℝ) → ℝ) (X : J → Ω → ℝ) (η : ℝ) :
    Policy M → (Ω → ℝ) → ℝ
  | .done, A => if exceeded E X η A then E A else 0
  | .ask i y n, A =>
    if exceeded E X η A then E A else
      stopped E X η y (fun U ↦ A U * i.plus U) +
      stopped E X η n (fun U ↦ A U * (1 - i.plus U))

section Stop
variable (β : ℝ) {R L : ℕ} (z : Site4D (cube4 M)) (W : Config M)

private theorem hcChi : Continuous chi := continuous_charPlaq SU2Group su2FundRep

omit [Fintype J] in
/-- Optional stopping by direct summation over both actual children.
The posterior denominator at a node is the Wilson integral at that node. -/
theorem stopped_price (hr : R ≤ L) (X : J → Ω → ℝ) (hx : ∀ j, Continuous (X j))
    {H : Ω → ℝ} (hh : Continuous H) (h0 : ∀ U, 0 ≤ H U)
    (hu : ∀ j U, |Q β R z U (X j)| ≤ H U) (η : ℝ) (p : Policy M) (hp : legal R z p)
    {A : Ω → ℝ} (ha : Continuous A) (ha0 : ∀ U, 0 < A U) (he : Outside R z A) :
    η * stopped (Q β L z W) X η p A ≤ Q β L z W (fun U ↦ A U * H U) := by
  classical
  have hit (A : Ω → ℝ) (ha : Continuous A) (ha0 : ∀ U, 0 < A U) (he : Outside R z A) :
      exceeded (Q β L z W) X η A →
      η * Q β L z W A ≤ Q β L z W (fun U ↦ A U * H U) := by
    rintro ⟨j, hj⟩
    have hpos := Q_pos β L z W ha ha0
    rw [abs_div, abs_of_pos hpos, lt_div_iff₀ hpos] at hj
    refine hj.le.trans ?_
    rw [← pressure_insert β z W hr ha (hx j) he]
    have hm : Continuous (fun U ↦ Q β R z U (X j)) :=
      (continuous_ballCondExpect SU2Group hcChi β M R z (hx j)).2
    refine (abs_ballCondExpect_le_ballCondExpect_abs SU2Group hcChi β (r := L) z
      (ha.mul hm) W).trans ?_
    refine ballCondExpect_mono SU2Group hcChi β z (ha.mul hm).abs (ha.mul hh) ?_ W
    intro U
    change |A U * Q β R z U (X j)| ≤ A U * H U
    rw [abs_mul, abs_of_pos (ha0 U)]
    exact mul_le_mul_of_nonneg_left (hu j U) (ha0 U).le
  induction p generalizing A with
  | done =>
    rw [stopped]
    split
    · exact hit A ha ha0 he (by assumption)
    · rw [mul_zero]
      exact ballCondExpect_nonneg_of_nonneg SU2Group hcChi β z (ha.mul hh)
        (fun U ↦ mul_nonneg (ha0 U).le (h0 U)) W
  | ask i y n iy ino =>
    obtain ⟨hi, hy, hn⟩ := hp
    rw [stopped]
    split
    · rename_i h
      exact hit A ha ha0 he h
    have hi' := (continuous_const (y := (1 : ℝ))).sub i.cont
    have hp' := iy hy (A := fun U ↦ A U * i.plus U) (ha.mul i.cont)
      (fun U ↦ mul_pos (ha0 U) (by linarith [(i.range U).1]))
      (fun U V h ↦ by simp only [he U V h, hi U V h])
    have hm' := ino hn (A := fun U ↦ A U * (1 - i.plus U)) (ha.mul hi')
      (fun U ↦ mul_pos (ha0 U) (by linarith [(i.range U).2]))
      (fun U V h ↦ by simp only [he U V h, hi U V h])
    rw [mul_add]
    refine (add_le_add hp' hm').trans_eq ?_
    have hh' := ballCondExpect_add_const_mul SU2Group hcChi β (r := L) z
      (f := fun U ↦ A U * i.plus U * H U) (g := fun U ↦ A U * (1 - i.plus U) * H U)
      ((ha.mul i.cont).mul hh) ((ha.mul hi').mul hh) 1 W
    simp only [one_mul] at hh'
    refine hh'.symm.trans ?_
    have heq : (fun U ↦ A U * i.plus U * H U + A U * (1 - i.plus U) * H U) =
        fun U ↦ A U * H U := by funext U; ring
    rw [heq]
    rfl

/-- Only one majorant, including the initial observation and the last
posterior. No loss for the number of visits or for adaptive branching. -/
theorem heat_stop (hr : R ≤ L) {r : ℕ} (hd : 2 * r + 10 ≤ R)
    (f : J → Ω → ℝ) (hf : ∀ i, Continuous (f i)) (hl : ∀ i, inside z r (f i))
    {γ : ℝ} (hg : 0 < γ) (ha : ∀ i U, |f i U| ≤ 2 * exp (γ * R))
    (t : J → ℕ) (ht : ∀ i, 2000 * γ * t i ≤ (R : ℝ)) :
    let X := fun i U ↦ heat chi β z (t i) (f i) U - f i U
    ∃ B : Ω → ℝ, Continuous B ∧ (∀ W, 0 ≤ B W) ∧
      ymExpect4D SU2Group chi β (cube4 M) B ≤ Fintype.card J * (41 * exp (-(γ * R))) ∧
      ∀ W (p : Policy M), legal R z p →
        stopped (Q β L z W) X (exp (-(γ * R))) p (fun _ ↦ 1) ≤ B W := by
  intro X
  let u := γ * R
  let Y := fun j ↦ ballCondExpect SU2Group chi β M R z (X j)
  let H := fun U ↦ ∑ i, |Y i U|
  have hx (j) : Continuous (X j) :=
    (heat_cont hcChi β z (hf j) _).sub (hf j)
  have hy (j) : Continuous (Y j) :=
    (continuous_ballCondExpect SU2Group hcChi β M R z (hx j)).2
  have hh : Continuous H := continuous_finsetSum _ fun j _ ↦ (hy j).abs
  have h0 (U) : 0 ≤ H U := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hu (j U) : |Q β R z U (X j)| ≤ H U :=
    Finset.single_le_sum (f := fun i ↦ |Y i U|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
  have hq : Continuous (fun W ↦ Q β L z W H) :=
    (continuous_ballCondExpect SU2Group hcChi β M L z hh).2
  refine ⟨fun W ↦ exp u * Q β L z W H, continuous_const.mul hq,
    fun W ↦ mul_nonneg (exp_pos u).le
      (ballCondExpect_nonneg_of_nonneg SU2Group hcChi β z hh h0 W), ?_, ?_⟩
  · have hp (j) : exp (2 * u) * ymExpect4D SU2Group chi β (cube4 M) (fun U ↦ |Y j U|) ≤
        41 * exp (-2 * u) := by
      rw [← ymExpect4D_const_mul]
      exact price_one hcChi β (hy j) (square_price hcChi β (hf j) (hl j) hg (ha j) hd (ht j))
    have h1 (j) : exp u * ymExpect4D SU2Group chi β (cube4 M) (fun U ↦ |Y j U|) ≤
        41 * exp (-u) := by
      have h2 : 0 ≤ u := mul_nonneg hg.le (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : u ≤ 2 * u))
        (ymExpect4D_nonneg SU2Group hcChi β _ (fun U ↦ abs_nonneg (Y j U)))).trans
        ((hp j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)))
    change ymExpect4D SU2Group chi β _ (fun W ↦ exp u *
      ballCondExpect SU2Group chi β M L z H W) ≤ _
    rw [ymExpect4D_const_mul, ymExpect4D_ballCondExpect_eq SU2Group hcChi β z hh]
    unfold H
    rw [Aperanton.Peristrophe.ymExpect4D_sum hcChi β Finset.univ
      (fun i U ↦ |Y i U|) (fun j _ ↦ (hy j).abs), Finset.mul_sum]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h1 j)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro W p hp
    have h := stopped_price β z W hr X hx hh h0 hu (exp (-u)) p hp
      (A := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos) (fun _ _ _ ↦ rfl)
    simp only [one_mul] at h
    have ht' := mul_le_mul_of_nonneg_left h (exp_pos u).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at ht'
    exact ht'

/-- Both 112 and 123 at both signs are allowed in J, as are multiple
times for each sign. The resampling error uses the full fifth power. -/
theorem head_stop (hr : R ≤ L) (hd : 14 ≤ R) (k l : J → Fin 4) (a : J → ℝ)
    {γ : ℝ} (hg : 0 < γ) (ha : ∀ i, 16 * |a i| * (R : ℝ) ^ 5 ≤ exp (γ * R))
    (t : J → ℕ) (ht : ∀ i, 2000 * γ * t i ≤ (R : ℝ)) :
    let f := fun i U ↦ a i * (R : ℝ) ^ 5 * headField β (k i) (l i) z U
    let X := fun i U ↦ heat chi β z (t i) (f i) U - f i U
    ∃ B : Ω → ℝ, Continuous B ∧ (∀ W, 0 ≤ B W) ∧
      ymExpect4D SU2Group chi β (cube4 M) B ≤ Fintype.card J * (41 * exp (-(γ * R))) ∧
      ∀ W (p : Policy M), legal R z p →
        stopped (Q β L z W) X (exp (-(γ * R))) p (fun _ ↦ 1) ≤ B W := by
  intro f _
  refine heat_stop β z hr (r := 2) hd f
    (fun i ↦ continuous_const.mul (continuous_headField β (k i) (l i) z)) ?_ hg ?_ t ht
  · intro i U V h
    have he := raw_reads (R := 0) (x := z) (z := z) (torusInfDist_self M z).le (k i) (l i) h
    unfold f headField
    unfold raw at he
    rw [he]
  · intro i U
    have h0 := abs_ymExpect4D_le SU2Group hcChi β (cube4 M)
      (raw_cont (k i) (l i) 0) (abs_raw (k i) (l i) 0)
    have he : |headField β (k i) (l i) z U| ≤ 32 :=
      (abs_sub _ _).trans ((add_le_add (abs_raw (k i) (l i) z U) h0).trans_eq (by norm_num))
    unfold f
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R : ℝ) ^ 5)]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |a i| * (R : ℝ) ^ 5)).trans ?_
    linarith only [ha i]

end Stop

end
end Aperanton.WilsonShellHeat
