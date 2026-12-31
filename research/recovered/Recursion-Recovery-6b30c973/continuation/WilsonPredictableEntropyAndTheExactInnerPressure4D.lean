/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SingleShellGoodEventSubGammaRiccati4D
import Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

/-!
# Predictable relative entropy of the noisy Wilson readings

The bit probabilities at a node are ratios of the actual ordinary and tilted
Wilson integrals at that prefix. No conditional independence after marginalizing
the field is used. For any list of readings outside an inner ball, the square
root of its exact inner source partition ratio pays a fixed exponential moment
of the accumulated predictable entropy, at every held exterior. The estimate
also starts at an arbitrary positive exterior likelihood. Zero-weight readings
still update both posteriors.

Removing the pressure factor on one sufficiently large common event remains
an estimate on the interacting field. No uniform unweighted bound or continuum
limit is asserted here.
-/

namespace Aperanton.WilsonPredictableEntropyAndTheExactInnerPressure4D

open Real LatticeGaugeModel4D ClayYangMillsDefs Peristrophe
open UVCompositeOperatorLocalization4D RescaledOffDiagShellBound4D
open NestedBallConditionalTowerLaw4D BallConditionalJensenAndAllOrderMoments4D
open AnnulusMeanWeightedExponentialMomentInnerRadius4D SingleShellGoodEventSubGammaRiccati4D
open IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D QuotientCoverAndUVEquiv4D
open SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
open MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D

noncomputable section

/-- Ordinary-to-tilted binary relative entropy, in nats. -/
def cost (p q : ℝ) : ℝ :=
  p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

private lemma atom {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ 4 * q) :
    p * log (p / q) ≤ p - q + 5 * (√p - √q) ^ 2 := by
  have h := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 hp) (sqrt_pos.2 hq))
  rw [log_div (sqrt_pos.2 hp).ne' (sqrt_pos.2 hq).ne', log_sqrt hp.le, log_sqrt hq.le] at h
  rw [log_div hp.ne' hq.ne']
  have he : √p ≤ 2 * √q := by
    nlinarith [sq_sqrt hp.le, sq_sqrt hq.le, sqrt_nonneg p, sqrt_nonneg q]
  calc
    _ ≤ 2 * p * (√p / √q - 1) := by nlinarith [mul_le_mul_of_nonneg_left h hp.le]
    _ ≤ _ := by
      have ht := sqrt_pos.2 hq
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.2 he) (sq_nonneg (√p - √q)),
        congrArg (fun x : ℝ ↦ x * √p) (sq_sqrt hp.le),
        congrArg (fun x : ℝ ↦ x * √q) (sq_sqrt hp.le),
        congrArg (fun x : ℝ ↦ x * √p) (sq_sqrt hq.le),
        congrArg (fun x : ℝ ↦ x * √q) (sq_sqrt hq.le)]

/-- One bit, including any predictable fraction of its charge. -/
theorem binary_affinity {p q w : ℝ}
    (hp : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hq : q ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    exp (w * cost p q / 10) * (√p * √q + √(1-p) * √(1 - q)) ≤ 1 := by
  obtain ⟨p₁,p₂⟩ := hp
  obtain ⟨q₁,q₂⟩ := hq
  have a := atom (p := p) (q := q) (by linarith) (by linarith) (by linarith)
  have d := atom (p := 1-p) (q := 1-q) (by linarith) (by linarith) (by linarith)
  let A := √p * √q + √(1-p) * √(1 - q)
  have hA : A ≤ 1 := by
    unfold A
    nlinarith [sq_nonneg (√p - √q), sq_nonneg (√(1-p) - √(1 - q)),
      sq_sqrt (show 0 ≤ p by linarith), sq_sqrt (show 0 ≤ q by linarith),
      sq_sqrt (show 0 ≤ 1-p by linarith), sq_sqrt (show 0 ≤ 1-q by linarith)]
  have hk : cost p q ≤ 10 * (1-A) := by
    unfold cost A
    nlinarith [sq_sqrt (show 0 ≤ p by linarith), sq_sqrt (show 0 ≤ q by linarith),
      sq_sqrt (show 0 ≤ 1-p by linarith), sq_sqrt (show 0 ≤ 1-q by linarith)]
  have hle : A ≤ exp (-(w * cost p q / 10)) := by
    apply le_trans _ (add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_left hk hw.1,
      mul_le_mul_of_nonneg_right hw.2 (sub_nonneg.mpr hA)]
  exact (mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans
    (by rw [← exp_add, add_neg_cancel, exp_zero])

/-- One transition of the retention estimate. If the tilted failure probabilities
at the parent and its two children are v*m, v*a, v*b, the tilted transition
has mean m while the actual sampling transition has probability p. This bound
is under the latter law. It charges the squared mismatch, not the number of bits. -/
theorem retention_compensator {p q m a b : ℝ}
    (hp : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (he : m = q * a + (1 - q) * b) :
    exp ((a-b)^2/32 - 8*(p-q)^2) * (p*(2-a^2) + (1-p)*(2-b^2)) ≤ 2-m^2 := by
  have hm2 : m^2 ≤ 1 := by nlinarith [hm.1, hm.2]
  have hp2 : 3/16 ≤ p*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have hcross : 0 ≤ (a-b)^2/8 + 8*(p-q)^2 + 2*m*(p-q)*(a-b) := by
    nlinarith only [sq_nonneg (a-b+8*m*(p-q)),
      mul_nonneg (sub_nonneg.mpr hm2) (sq_nonneg (p-q))]
  have hid : p*a^2 + (1-p)*b^2 - m^2 =
      p*(1-p)*(a-b)^2 + 2*m*(p-q)*(a-b) + ((p-q)*(a-b))^2 := by
    rw [he]
    ring
  have hd : (a-b)^2/16 - 8*(p-q)^2 ≤ p*a^2+(1-p)*b^2-m^2 := by
    linarith only [hid, hcross, sq_nonneg ((p-q)*(a-b)),
      mul_le_mul_of_nonneg_right hp2 (sq_nonneg (a-b))]
  let t := (a-b)^2/32 - 8*(p-q)^2
  have ht : p*(2-a^2)+(1-p)*(2-b^2) ≤ exp (-t)*(2-m^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (by linarith))
    unfold t
    linarith only [hd, mul_nonneg (sq_nonneg (a-b)) (sq_nonneg m),
      mul_nonneg (sq_nonneg (p-q)) (sub_nonneg.mpr hm2)]
  exact (mul_le_mul_of_nonneg_left ht (exp_pos t).le).trans
    (by rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul])

/-- A noisy observation. A zero charge does not omit the observation. -/
structure Bit (Ω : Type) [TopologicalSpace Ω] where
  plus : Ω → ℝ
  cont : Continuous plus
  range : ∀ x, plus x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
  w : ℝ
  weight : w ∈ Set.Icc (0 : ℝ) 1

section Tree

variable {Ω : Type} [TopologicalSpace Ω]

/-- The probability of a plus sign after including all incoming evidence. -/
def predict (E : (Ω → ℝ) → ℝ) (A : Ω → ℝ) (i : Bit Ω) : ℝ :=
  E (fun x ↦ A x * i.plus x) / E A

/-- Conditional on the original field, integrate exp of one tenth the future
predictable entropy over the actual noisy bits. A is the incoming likelihood.
F is the simultaneous source density up to a constant. -/
def future (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) : List (Bit Ω) → (Ω → ℝ) → Ω → ℝ
  | [], _, _ => 1
  | i :: l, A, x =>
    exp (i.w * cost (predict E A i) (predict E (fun y ↦ A y * F y) i) / 10) *
      (i.plus x * future E F l (fun y ↦ A y * i.plus y) x +
        (1 - i.plus x) * future E F l (fun y ↦ A y * (1 - i.plus y)) x)

theorem continuous_future (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) (l : List (Bit Ω)) (A : Ω → ℝ) :
    Continuous (future E F l A) := by
  induction l generalizing A with
  | nil => simpa only [show future E F [] A = (fun _ ↦ (1 : ℝ)) from rfl] using
      (continuous_const : Continuous (fun _ : Ω ↦ (1 : ℝ)))
  | cons i l ih =>
    simp only [show future E F (i :: l) A = fun x ↦
        exp (i.w * cost (predict E A i) (predict E (fun y ↦ A y * F y) i) / 10) *
        (i.plus x * future E F l (fun y ↦ A y * i.plus y) x +
         (1 - i.plus x) * future E F l (fun y ↦ A y * (1 - i.plus y)) x) from rfl]
    exact continuous_const.mul ((i.cont.mul (ih _)).add
      ((continuous_const.sub i.cont).mul (ih _)))

private lemma scaled_affinity {a b p q w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hq : q ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    exp (w * cost p q / 10) * (√(a*p) * √(b*q) + √(a*(1-p)) * √(b*(1 - q))) ≤
      √a * √b := by
  rw [sqrt_mul ha, sqrt_mul hb, sqrt_mul ha, sqrt_mul hb]
  convert mul_le_mul_of_nonneg_left (binary_affinity hp hq hw)
    (mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)) using 1 <;> ring

end Tree

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
private theorem hχ : Continuous χ := continuous_charPlaq G su2FundRep

variable {M : ℕ} [NeZero M]
abbrev Config (M : ℕ) := Link4D (cube4 M) → G

/-- Wilson's law held off a ball, with the original unhalved character. -/
def Q (β : ℝ) (R : ℕ) (z : Site4D (cube4 M)) (W : Config M) (f : Config M → ℝ) : ℝ :=
  ballCondExpect G χ β M R z f W

section Law

variable (β : ℝ) (R : ℕ) (z : Site4D (cube4 M)) (W : Config M)
local notation "E" => Q β R z W

theorem Q_const (a : ℝ) : E (fun _ ↦ a) = a := by
  simpa [Q] using ballCondExpect_affine G hχ β (r := R) z
    (continuous_const : Continuous fun _ : Config M ↦ (1 : ℝ)) a 0 W

private lemma Q_scale {f : Config M → ℝ} (hf : Continuous f) (a : ℝ) :
    E (fun x ↦ a * f x) = a * E f := by
  simpa [Q] using ballCondExpect_affine G hχ β (r := R) z hf 0 a W

private lemma Q_add {f g : Config M → ℝ} (hf : Continuous f) (hg : Continuous g) :
    E (fun x ↦ f x + g x) = E f + E g := by
  simpa [Q] using ballCondExpect_add_const_mul G hχ β (r := R) z hf hg 1 W

private lemma Q_mono {f g : Config M → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) : E f ≤ E g :=
  ballCondExpect_mono G hχ β z hf hg hle W

theorem Q_pos {f : Config M → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) : 0 < E f := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have h := Q_mono β R z W (f := fun _ ↦ f x) continuous_const hf
    (fun y ↦ hx (Set.mem_univ y))
  rw [Q_const] at h
  exact (hp x).trans_le h

theorem predict_range {f : Config M → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (i : Bit (Config M)) :
    predict E f i ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have h := Q_pos β R z W hf hp
  refine ⟨(le_div_iff₀ h).2 ?_, (div_le_iff₀ h).2 ?_⟩
  · rw [← Q_scale β R z W hf]
    exact Q_mono β R z W (continuous_const.mul hf) (hf.mul i.cont)
      fun x ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (i.range x).1 (hp x).le
  · rw [← Q_scale β R z W hf]
    exact Q_mono β R z W (hf.mul i.cont) (continuous_const.mul hf)
      fun x ↦ by rw [mul_comm (3 / 4 : ℝ)]; exact mul_le_mul_of_nonneg_left (i.range x).2 (hp x).le

private lemma Q_split {f : Config M → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (i : Bit (Config M)) :
    E (fun x ↦ f x * i.plus x) = E f * predict E f i ∧
    E (fun x ↦ f x * (1 - i.plus x)) = E f * (1 - predict E f i) := by
  have h : E f * predict E f i = E (fun x ↦ f x * i.plus x) :=
    mul_div_cancel₀ _ (Q_pos β R z W hf hp).ne'
  refine ⟨h.symm, ?_⟩
  rw [mul_one_sub, h]
  have he : (fun x ↦ f x * (1 - i.plus x)) = fun x ↦ f x - f x * i.plus x := by
    funext x; ring
  rw [he]
  exact ballCondExpect_sub G hχ β z hf (hf.mul i.cont) W

end Law

/-- A function constant when links in the inner ball are changed. -/
def Outside (r : ℕ) (z : Site4D (cube4 M)) (A : Config M → ℝ) : Prop :=
  ∀ U V, (∀ e, ¬ ballLinkPred M r z e → U e = V e) → A U = A V

section Estimate

variable (β : ℝ) {r R : ℕ} (z : Site4D (cube4 M)) (W : Config M)
local notation "E" => Q β R z W

/-- The exact interior pressure can be inserted after every exterior likelihood. -/
theorem pressure_insert (hr : r ≤ R) {A F : Config M → ℝ}
    (hA : Continuous A) (hF : Continuous F) (ha : Outside r z A) :
    E (fun U ↦ A U * Q β r z U F) = E (fun U ↦ A U * F U) := by
  have eq : ∀ U, A U * Q β r z U F = Q β r z U (fun V ↦ A V * F V) := by
    intro U
    rw [← Q_scale β r z U hF]
    unfold Q ballCondExpect
    congr 1
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    have he : A U = A (patchBallLinks M r z u U) :=
      ha _ _ fun e h ↦ by simp [patchBallLinks, h]
    rw [he]
  simp_rw [eq]
  exact ballCondExpect_tower G hχ β hr z (hA.mul hF) W

private lemma leaf (hr : r ≤ R) {A F : Config M → ℝ}
    (hA : Continuous A) (hF : Continuous F) (ha : Outside r z A)
    (ap : ∀ x, 0 < A x) (fp : ∀ x, 0 < F x) :
    E (fun x ↦ A x * √(Q β r z x F)) ≤ √(E A) * √(E (fun x ↦ A x * F x)) := by
  let T := fun x ↦ Q β r z x F
  have ht : Continuous T := (continuous_ballCondExpect G hχ β M r z hF).2
  have tp : ∀ x, 0 < T x := fun x ↦ Q_pos β r z x hF fp
  have h := ballCondExpect_mul_sq_le G hχ β (r := R) z hA.sqrt (hA.sqrt.mul ht.sqrt) W
  have h1 : (fun x ↦ √(A x) * (√(A x) * √(T x))) = fun x ↦ A x * √(T x) := by
    funext x; rw [← mul_assoc, mul_self_sqrt (ap x).le]
  have h2 : (fun x ↦ √(A x) ^ 2) = A := funext fun x ↦ sq_sqrt (ap x).le
  have h3 : (fun x ↦ (√(A x) * √(T x)) ^ 2) = fun x ↦ A x * T x := by
    funext x; rw [mul_pow, sq_sqrt (ap x).le, sq_sqrt (tp x).le]
  simp only [Pi.mul_apply] at h
  rw [h1, h2, h3] at h
  rw [← sqrt_mul (Q_pos β R z W hA ap).le, ← pressure_insert β z W hr hA hF ha]
  exact le_sqrt_of_sq_le h

/-- Conditional affinity bound on the entire observation tree. The right side reads
both incoming masses. The left side uses the exact smaller-ball integral, even at
a word that has exceptionally low probability under the held Wilson law. -/
theorem prefix_affinity (hr : r ≤ R) {A F : Config M → ℝ}
    (hA : Continuous A) (hF : Continuous F) (ha : Outside r z A)
    (ap : ∀ x, 0 < A x) (fp : ∀ x, 0 < F x)
    (l : List (Bit (Config M))) (hl : ∀ i ∈ l, Outside r z i.plus) :
    E (fun x ↦ A x * √(Q β r z x F) * future E F l A x) ≤
      √(E A) * √(E (fun x ↦ A x * F x)) := by
  induction l generalizing A with
  | nil =>
    simpa only [future, mul_one] using leaf β z W hr hA hF ha ap fp
  | cons i l ih =>
    let B := fun x ↦ A x * F x
    let C := fun x ↦ A x * i.plus x
    let D := fun x ↦ A x * (1 - i.plus x)
    let T := fun x ↦ √(Q β r z x F)
    let p := predict E A i
    let q := predict E B i
    let K := exp (i.w * cost p q / 10)
    have hc : Continuous C := hA.mul i.cont
    have hd : Continuous D := hA.mul (continuous_const.sub i.cont)
    have ht : Continuous T := (continuous_ballCondExpect G hχ β M r z hF).2.sqrt
    have hb : Continuous B := hA.mul hF
    have bp : ∀ x, 0 < B x := fun x ↦ mul_pos (ap x) (fp x)
    have hi := hl i (by simp)
    have ht' : ∀ j ∈ l, Outside r z j.plus := fun j hj ↦ hl j (List.mem_cons_of_mem i hj)
    have hC := ih hc (fun x y e ↦ by unfold C; rw [ha x y e, hi x y e])
      (fun x ↦ mul_pos (ap x) (lt_of_lt_of_le (by norm_num) (i.range x).1)) ht'
    have hD := ih hd (fun x y e ↦ by unfold D; rw [ha x y e, hi x y e])
      (fun x ↦ mul_pos (ap x) (sub_pos.mpr (lt_of_le_of_lt (i.range x).2 (by norm_num)))) ht'
    have ec : E (fun x ↦ C x * F x) = E B * q := by
      rw [show (fun x ↦ C x * F x) = fun x ↦ B x * i.plus x by funext x; unfold B C; ring]
      exact (Q_split β R z W hb bp i).1
    have ed : E (fun x ↦ D x * F x) = E B * (1 - q) := by
      rw [show (fun x ↦ D x * F x) = fun x ↦ B x * (1 - i.plus x) by funext x; unfold B D; ring]
      exact (Q_split β R z W hb bp i).2
    rw [ec, show E C = E A * p from (Q_split β R z W hA ap i).1] at hC
    rw [ed, show E D = E A * (1-p) from (Q_split β R z W hA ap i).2] at hD
    let L := fun x ↦ C x * T x * future E F l C x
    let J := fun x ↦ D x * T x * future E F l D x
    have hL : Continuous L := (hc.mul ht).mul (continuous_future _ _ _ _)
    have hJ : Continuous J := (hd.mul ht).mul (continuous_future _ _ _ _)
    have eq : (fun x ↦ A x * √(Q β r z x F) * future E F (i :: l) A x) =
        fun x ↦ K * (L x + J x) := by
      funext x
      change A x * T x * (K * (i.plus x * future E F l C x +
        (1 - i.plus x) * future E F l D x)) =
          K * (C x * T x * future E F l C x + D x * T x * future E F l D x)
      unfold C D; ring
    have hLJ : Continuous (fun x ↦ L x + J x) := hL.add hJ
    rw [eq, Q_scale β R z W hLJ, Q_add β R z W hL hJ]
    exact (mul_le_mul_of_nonneg_left (add_le_add hC hD) (exp_pos _).le).trans
      (scaled_affinity (Q_pos β R z W hA ap).le (Q_pos β R z W hb bp).le
        (predict_range β R z W hA ap i) (predict_range β R z W hb bp i) i.weight)

end Estimate

section Starts

variable (β : ℝ) {r R : ℕ} (z : Site4D (cube4 M)) (W : Config M)
local notation "E" => Q β R z W

/-- At a physical start, F = exp(S-b). This is exp(H/10) averaged over the
original signs given the field. The initial price is minus log of the actual mass. -/
def entropyMoment (F : Config M → ℝ) (l : List (Bit (Config M))) (x : Config M) : ℝ :=
  exp (-log (E F) / 10) * future E F l (fun _ ↦ 1) x

/-- Every held exterior, every number and order of outer bits. The exact inner
pressure compensates the predictable entropy at an absolute positive rate. -/
theorem entropy_pressure (hr : r ≤ R) {F : Config M → ℝ}
    (hF : Continuous F) (fp : ∀ x, 0 < F x) (hb : E F ≤ 1)
    (l : List (Bit (Config M))) (hl : ∀ i ∈ l, Outside r z i.plus) :
    E (fun x ↦ √(Q β r z x F) * entropyMoment β (R := R) z W F l x) ≤ 1 := by
  have h := prefix_affinity β z W hr (A := fun _ ↦ 1) continuous_const hF
    (fun _ _ _ ↦ rfl) (fun _ ↦ one_pos) fp l hl
  simp only [Q_const, sqrt_one, one_mul] at h
  have hc : Continuous (fun x ↦ √(Q β r z x F) * future E F l (fun _ ↦ 1) x) :=
    (continuous_ballCondExpect G hχ β M r z hF).2.sqrt.mul (continuous_future _ _ _ _)
  have hp := Q_pos β R z W hF fp
  have he : (fun x ↦ √(Q β r z x F) * entropyMoment β (R := R) z W F l x) =
      fun x ↦ exp (-log (E F) / 10) * (√(Q β r z x F) * future E F l (fun _ ↦ 1) x) :=
    funext fun x ↦ mul_left_comm _ _ _
  rw [he]
  rw [Q_scale β R z W hc]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  have hs : √(E F) = exp (log (E F) / 2) := by rw [exp_half, exp_log hp]
  rw [hs, ← exp_add, exp_le_one_iff]
  linarith [log_nonpos hp.le hb]

/-- At fixed signs this is the same observation with half the entropy charge. -/
def Bit.half {Ω : Type} [TopologicalSpace Ω] (i : Bit Ω) : Bit Ω :=
  { i with w := i.w / 2, weight := ⟨by linarith [i.weight.1], by linarith [i.weight.2]⟩ }

private lemma avg_sq {p a b : ℝ} (hp : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (p * a + (1 - p) * b) ^ 2 ≤ p * a ^ 2 + (1 - p) * b ^ 2 := by
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ p by linarith [hp.1])
    (show 0 ≤ 1 - p by linarith [hp.2])) (sq_nonneg (a - b))]

/-- Jensen before integrating the underlying field. Every likelihood stays unchanged. -/
theorem half_future_sq {Ω : Type} [TopologicalSpace Ω] (law : (Ω → ℝ) → ℝ)
    (F : Ω → ℝ) (l : List (Bit Ω)) (A : Ω → ℝ) (x : Ω) :
    future law F (l.map Bit.half) A x ^ 2 ≤ future law F l A x := by
  induction l generalizing A with
  | nil => simp [future]
  | cons i l ih =>
    let k := cost (predict law A i) (predict law (fun y ↦ A y * F y) i)
    have hh : exp (i.w / 2 * k / 10) ^ 2 = exp (i.w * k / 10) := by
      rw [sq, ← exp_add]
      congr 1
      ring
    let C := fun y ↦ A y * i.plus y
    let D := fun y ↦ A y * (1 - i.plus y)
    change (exp (i.w / 2 * k / 10) *
        (i.plus x * future law F (l.map Bit.half) C x +
        (1 - i.plus x) * future law F (l.map Bit.half) D x)) ^ 2 ≤
      exp (i.w * k / 10) *
        (i.plus x * future law F l C x + (1 - i.plus x) * future law F l D x)
    rw [mul_pow, hh]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (avg_sq (i.range x)).trans ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _) (by linarith [(i.range x).1]))
      (mul_le_mul_of_nonneg_left (ih _) (by linarith [(i.range x).2]))

/-- The true 1/20 entropy moment, averaged over the original signs. -/
def halfMoment (F : Config M → ℝ) (l : List (Bit (Config M))) (x : Config M) : ℝ :=
  exp (-log (E F) / 20) * future E F (l.map Bit.half) (fun _ ↦ 1) x

private lemma half_sq (F : Config M → ℝ) (l : List (Bit (Config M))) (x : Config M) :
    halfMoment β (R := R) z W F l x ^ 2 ≤ entropyMoment β (R := R) z W F l x := by
  unfold halfMoment entropyMoment
  have h : exp (-log (E F) / 20) ^ 2 = exp (-log (E F) / 10) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [mul_pow, h]
  exact mul_le_mul_of_nonneg_left (half_future_sq _ _ _ _ _) (exp_pos _).le

open MeasureTheory in
private lemma on_event {f g h : Config M → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {A : Set (Config M)} (hA : MeasurableSet A) (hle : ∀ x ∈ A, 2 * f x - g x ≤ h x)
    (h0 : ∀ x, 0 ≤ h x) :
    2 * E (A.indicator f) - E (A.indicator g) ≤ E h := by
  have prob : IsProbabilityMeasure (ballLinkHaar G M R z) := by
    unfold ballLinkHaar
    infer_instance
  let patch := fun u : Subtype (ballLinkPred M R z) → G ↦ patchBallLinks M R z u W
  have hp : Continuous patch := by
    refine continuous_pi fun e ↦ ?_
    unfold patch patchBallLinks
    by_cases he : ballLinkPred M R z e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M R z))
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  let wt := fun u ↦ wilsonBoltzmann4D χ β (patch u)
  have hw : Continuous wt := (continuous_wilsonBoltzmann4D G hχ β).comp hp
  have integr : ∀ v : Config M → ℝ, Continuous v →
      Integrable (fun u ↦ wt u * v (patch u)) (ballLinkHaar G M R z) :=
    fun _ hv ↦ (hw.mul (hv.comp hp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cut : ∀ v : Config M → ℝ, Continuous v →
      Integrable (fun u ↦ wt u * A.indicator v (patch u)) (ballLinkHaar G M R z) := by
    intro v hv
    have eq : (fun u ↦ wt u * A.indicator v (patch u)) =
        (patch ⁻¹' A).indicator (fun u ↦ wt u * v (patch u)) := by
      funext u
      by_cases hu : patch u ∈ A <;> simp [Set.indicator, hu]
    rw [eq]
    exact (integr v hv).indicator (hp.measurable hA)
  unfold Q ballCondExpect
  rw [← mul_div_assoc, ← sub_div, ← integral_const_mul, ← integral_sub ((cut f hf).const_mul 2)
    (cut g hg)]
  refine div_le_div_of_nonneg_right
    (integral_mono (((cut f hf).const_mul 2).sub (cut g hg)) (integr h hh) ?_)
    (ballCondPartition_pos G hχ β M R z W).le
  intro u
  change 2 * (wt u * A.indicator f (patch u)) - wt u * A.indicator g (patch u) ≤
    wt u * h (patch u)
  rw [mul_left_comm, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (wilsonBoltzmann4D_pos χ β _).le
  by_cases hu : patch u ∈ A
  · simpa [Set.indicator, hu] using hle (patch u) hu
  · simpa [Set.indicator, hu] using h0 (patch u)

/-- A common field event with an inverse half-moment of the inner pressure suffices.
The two indicator integrals use the original normalized Wilson conditional law.
No division by the probability of A is made. -/
theorem restricted_entropy (hr : r ≤ R) {F : Config M → ℝ}
    (hF : Continuous F) (fp : ∀ x, 0 < F x) (hb : E F ≤ 1)
    (l : List (Bit (Config M))) (hl : ∀ i ∈ l, Outside r z i.plus)
    {A : Set (Config M)} (hA : MeasurableSet A) :
    2 * E (A.indicator (halfMoment β (R := R) z W F l)) ≤
      1 + E (A.indicator (fun x ↦ (√(Q β r z x F))⁻¹)) := by
  let T := fun x ↦ √(Q β r z x F)
  let Y := entropyMoment β (R := R) z W F l
  let X := halfMoment β (R := R) z W F l
  have ht : Continuous T := (continuous_ballCondExpect G hχ β M r z hF).2.sqrt
  have hp : ∀ x, 0 < T x := fun x ↦ sqrt_pos.2 (Q_pos β r z x hF fp)
  have hx : Continuous X := continuous_const.mul (continuous_future _ _ _ _)
  have hy : Continuous Y := continuous_const.mul (continuous_future _ _ _ _)
  have hs : ∀ x, X x ^ 2 ≤ Y x := half_sq β z W F l
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ (entropy_pressure β z W hr hF fp hb l hl)
  refine on_event β z W hx (ht.inv₀ (fun x ↦ (hp x).ne')) (ht.mul hy) hA
    (fun x _ ↦ ?_) (fun x ↦ mul_nonneg (hp x).le ((sq_nonneg _).trans (hs x)))
  change 2 * X x - (T x)⁻¹ ≤ T x * Y x
  have h := hp x
  have hi : T x * (T x)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  apply le_of_mul_le_mul_left _ h
  linarith only [hi, sq_nonneg (T x * X x - 1),
    mul_le_mul_of_nonneg_left (hs x) (sq_nonneg (T x))]

end Starts

/-! ## The actual SU(2) channel and the two signed sources -/

open ClayCompleteJaffeWittenTarget4D

/-- The four real coordinates of the unit first column. -/
def component (j : Fin 2) (im : Bool) (u : G) : ℝ :=
  if im then (u.1.1 j 0).im else (u.1.1 j 0).re

theorem component_range (j : Fin 2) (im : Bool) (u : G) :
    component j im u ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := su2_col0_normSq_sum u
  simp only [Complex.normSq_apply] at h
  have h' : (component j im u) ^ 2 ≤ 1 := by
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> cases im <;>
      simp only [component, Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg (u.1.1 0 0).re, sq_nonneg (u.1.1 0 0).im,
        sq_nonneg (u.1.1 1 0).re, sq_nonneg (u.1.1 1 0).im]
  exact ⟨by nlinarith [sq_nonneg (component j im u + 1)],
    by nlinarith [sq_nonneg (component j im u - 1)]⟩

/-- The sign channel at a positive link. The list may contain all repetitions. -/
def reading (e : Link4D (cube4 M)) (j : Fin 2) (im : Bool) (w : ℝ)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : Bit (Config M) where
  plus U := 1/2 + component j im (U e) / 4
  cont := by
    have hv : Continuous (fun U : Config M ↦ (U e).1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply e))
    have hc : Continuous (fun U : Config M ↦ (U e).1.1 j 0) :=
      (continuous_apply 0).comp ((continuous_apply j).comp hv)
    cases im <;> simp only [component, Bool.false_eq_true, ↓reduceIte]
    · exact continuous_const.add ((Complex.continuous_re.comp hc).div_const _)
    · exact continuous_const.add ((Complex.continuous_im.comp hc).div_const _)
  range U := by
    obtain ⟨h₁,h₂⟩ := component_range j im (U e)
    exact ⟨by linarith, by linarith⟩
  w := w
  weight := hw

omit [NeZero M] in
theorem reading_outside {r : ℕ} {z : Site4D (cube4 M)} {e : Link4D (cube4 M)}
    (he : ¬ ballLinkPred M r z e) (j : Fin 2) (im : Bool) (w : ℝ)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : Outside r z (reading e j im w hw).plus := by
  intro U V h
  simp only [reading, h e he]

/-- The 112 and 123 fields with the original, unconditioned centering. -/
def headField (β : ℝ) (k l : Fin 4) (x : Site4D (cube4 M)) (U : Config M) : ℝ :=
  icnrCurvQuadCovDerivRem su2FundRep 1 k l x U -
    ymExpect4D G χ β (cube4 M) (icnrCurvQuadCovDerivRem su2FundRep 1 k l 0)

theorem continuous_headField (β : ℝ) (k l : Fin 4) (x : Site4D (cube4 M)) :
    Continuous (headField β k l x) := by
  have h := (curvQuadRaw_all256_cellRefl0_and_loopCombo (N := cube4 M)
    su2FundRep).2.2.2.1 1 k l
  have he := h.2.2.2.2 x
  unfold headField
  simp_rw [← he]
  exact (continuous_closedLoopPolyCombo su2FundRep _ _ x).sub continuous_const

/-- The actual growing source with the same subtraction b at every exterior. -/
def source (β : ℝ) (R : ℕ) (z : Site4D (cube4 M)) (k l : Fin 4)
    (ε c b : ℝ) (U : Config M) : ℝ :=
  exp (ε * 32 * R / c * coreSum (headField β k l) (coreBoxAt M R z) U - b)

theorem continuous_source (β : ℝ) (R : ℕ) (z : Site4D (cube4 M)) (k l : Fin 4)
    (ε c b : ℝ) : Continuous (source β R z k l ε c b) := by
  unfold source coreSum
  have hc : Continuous fun U : Config M ↦ ε * 32 * R / c *
      (∑ x ∈ coreBoxAt M R z, headField β k l x U) - b :=
    (continuous_const.mul (continuous_finsetSum (coreBoxAt M R z) fun x _ ↦
      continuous_headField β k l x)).sub continuous_const
  exact Real.continuous_exp.comp hc

/-- The local subtraction b can be chosen to be sharp. This chooses it before
all exteriors, sign histories and deletion events at this volume. -/
theorem attained_pressure (β : ℝ) (R : ℕ) (z : Site4D (cube4 M))
    (k l : Fin 4) (ε c : ℝ) :
    ∃ (b : ℝ) (V : Config M),
      Q β (2 * R + 1) z V (source β R z k l ε c b) = 1 ∧
      ∀ W, Q β (2 * R + 1) z W (source β R z k l ε c b) ≤ 1 := by
  let f := source β R z k l ε c 0
  have hf : Continuous f := continuous_source β R z k l ε c 0
  let p := fun W ↦ Q β (2 * R + 1) z W f
  have hp : Continuous p := (continuous_ballCondExpect G hχ β M (2 * R + 1) z hf).2
  obtain ⟨V, _, hV⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp.continuousOn
  have hv : 0 < p V := Q_pos β (2 * R + 1) z V hf (fun _ ↦ exp_pos _)
  have he : ∀ W, Q β (2 * R + 1) z W (source β R z k l ε c (log (p V))) =
      p W / p V := by
    intro W
    have eq : source β R z k l ε c (log (p V)) = fun x ↦ (p V)⁻¹ * f x := by
      funext x
      unfold f source
      rw [exp_sub, exp_log hv, sub_zero, div_eq_mul_inv, mul_comm]
    rw [eq, Q_scale β (2 * R + 1) z W hf, mul_comm, ← div_eq_mul_inv]
  refine ⟨log (p V), V, ?_, fun W ↦ ?_⟩
  · rw [he, div_self hv.ne']
  · rw [he, div_le_one hv]
    exact hV (Set.mem_univ W)

/-- Hold the outside of the (2R+1)-ball. Keep every bit outside R.
The ceiling b is chosen once for the whole exterior family. -/
theorem growing_head_entropy (β : ℝ) (R : ℕ) (z : Site4D (cube4 M))
    (k l : Fin 4) (ε c b : ℝ)
    (hb : ∀ W, Q β (2 * R + 1) z W (source β R z k l ε c b) ≤ 1)
    (bits : List (Bit (Config M))) (hout : ∀ i ∈ bits, Outside R z i.plus)
    (W : Config M) :
    Q β (2 * R + 1) z W (fun U ↦ √(Q β R z U (source β R z k l ε c b)) *
      entropyMoment β (R := 2 * R + 1) z W (source β R z k l ε c b) bits U) ≤ 1 :=
  entropy_pressure β z W (by omega) (continuous_source β R z k l ε c b)
    (fun _ ↦ exp_pos _) (hb W) bits hout

end

end Aperanton.WilsonPredictableEntropyAndTheExactInnerPressure4D
