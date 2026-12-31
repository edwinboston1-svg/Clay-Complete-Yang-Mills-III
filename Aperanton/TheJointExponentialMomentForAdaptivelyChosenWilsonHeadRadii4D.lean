/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheLargestWilsonPredictionOverAllNestedBallRadii4D
import Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D

/-!
# Joint maximal estimates for ordinary SU(2) electric and magnetic predictions

Use the reversed Wilson filtration in each of a family of separated balls.
A weighted square maximal estimate transfers the whole product to the raw
fields. Each of their faces is charged only once. This permits the choice
of every radius after seeing the entire configuration, at no loss in the
coefficient of beta. The price is four per centre.

The coefficient is beta / 384. It does not reach the physical powers of
the annulus radius in the continuum problem.
-/

namespace Aperanton.WilsonHeadMaxima
noncomputable section

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.WilsonLastCrossing (centered_projection)

section Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "S" => Site4D (cube4 M)
variable {s : G → ℝ} {β : ℝ} {H W : (Link4D (cube4 M) → G) → ℝ}

/-- Maximum of zero and the conditional means over [b,b + d). -/
def peak (s : G → ℝ) (β : ℝ) (z : S) (H : Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | _, 0, _ => 0
  | b, d + 1, U => max (ballCondExpect G s β M b z H U) (peak s β z H (b + 1) d U)

theorem peak_cont (hs : Continuous s) (β : ℝ) (z : S) (hH : Continuous H)
    (b d : ℕ) : Continuous (peak s β z H b d) := by
  induction d generalizing b with
  | zero => exact continuous_const
  | succ d ih =>
    exact ((continuous_ballCondExpect G hs β M b z hH).2).max (ih (b + 1))

omit [T2Space G] [SecondCountableTopology G] in
theorem peak_nonneg (s : G → ℝ) (β : ℝ) (z : S) (H : Ω → ℝ) (b d : ℕ) (U : Ω) :
    0 ≤ peak s β z H b d U := by
  induction d generalizing b with
  | zero => exact le_rfl
  | succ d ih => exact le_max_of_le_right (ih (b + 1))

omit [T2Space G] [SecondCountableTopology G] in
theorem peak_upper (s : G → ℝ) (β : ℝ) (z : S) (H : Ω → ℝ)
    {b d r : ℕ} (hb : b ≤ r) (hd : r < b + d) (U : Ω) :
    ballCondExpect G s β M r z H U ≤ peak s β z H b d U := by
  induction d generalizing b with
  | zero => omega
  | succ d ih =>
    rw [peak]
    rcases hb.eq_or_lt with he | he
    · subst r
      exact le_max_left _ _
    · exact le_max_of_le_right (ih (b := b + 1) (by omega) (by omega))

omit [T2Space G] [SecondCountableTopology G] in
theorem peak_outside (s : G → ℝ) (β : ℝ) (z : S) (H : Ω → ℝ)
    (b d : ℕ) {U V : Ω} (hag : ∀ e, ¬ ballLinkPred M b z e → U e = V e) :
    peak s β z H b d U = peak s β z H b d V := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    rw [peak, peak, ballCondExpect_congr_exterior G s β z H hag,
      ih (b + 1) (fun e he ↦ hag e fun h ↦ he (ballLinkPred_mono (by omega) z h))]

omit [T2Space G] [SecondCountableTopology G] in
theorem peak_local (s : G → ℝ) (β : ℝ) (z : S) {H : Ω → ℝ}
    (b d : ℕ) (hloc : ∀ U V : Ω, (∀ e, ballLinkPred M b z e → U e = V e) → H U = H V)
    {U V : Ω} (hag : ∀ e, ballLinkPred M (b + d+1) z e → U e = V e) :
    peak s β z H b d U = peak s β z H b d V := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    have hc := ballCondExpect_congr_collar G s β z hloc (W₁ := U) (W₂ := V)
      (fun e he ↦ hag e (ballLinkPred_mono (by omega : b + 2 ≤ b + (d + 1) + 1) z he))
    rw [peak, peak, hc, ih (b + 1)
      (fun X Y h ↦ hloc X Y (fun e he ↦ h e (ballLinkPred_mono (by omega) z he)))
      (fun e he ↦ hag e (ballLinkPred_mono (by omega) z he))]

/-- Integrate the running-square increments against an arbitrary
nonnegative weight exterior to every trial ball. -/
theorem peak_pairing (hs : Continuous s) (β : ℝ) (z : S) (hH : Continuous H)
    (hW : Continuous W) (h0 : ∀ U, 0 ≤ W U) (b d : ℕ)
    (hext : ∀ U V : Ω, (∀ e, ¬ ballLinkPred M (b + d) z e → U e = V e) → W U = W V) :
    ymExpect4D G s β (cube4 M) (fun U ↦ W U * peak s β z H b d U ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ W U * (2 * peak s β z H b d U) * H U) := by
  induction d generalizing b with
  | zero => simp [peak]
  | succ d ih =>
    let X := peak s β z H b (d + 1)
    let Y := peak s β z H (b + 1) d
    let q := ballCondExpect G s β M b z H
    let F := fun U ↦ W U * (2 * (X U - Y U))
    have hx : Continuous X := peak_cont hs β z hH _ _
    have hy : Continuous Y := peak_cont hs β z hH _ _
    have hq : Continuous q := (continuous_ballCondExpect G hs β M b z hH).2
    have hf : Continuous F := hW.mul (continuous_const.mul (hx.sub hy))
    have ef : ∀ U V : Ω, (∀ e, ¬ ballLinkPred M b z e → U e = V e) → F U = F V := by
      intro U V h
      have he : ∀ r, b ≤ r → ∀ e, ¬ ballLinkPred M r z e → U e = V e :=
        fun _ hr e he ↦ h e fun h' ↦ he (ballLinkPred_mono hr z h')
      unfold F X Y
      rw [hext U V (he _ (by omega)), peak_outside s β z H b _ h,
        peak_outside s β z H (b + 1) _ (he _ (by omega))]
    have hi := ih (b + 1) (by rw [show b + 1+d = b+(d + 1) by omega]; exact hext)
    let E := ymExpect4D G s β (cube4 M)
    have hstep : E (fun U ↦ W U * X U ^ 2) - E (fun U ↦ W U * Y U ^ 2) ≤
        E (fun U ↦ F U * q U) := by
      unfold E
      rw [← ymExpect4D_sub G hs β (cube4 M)
        (F := fun U ↦ W U * X U ^ 2) (F' := fun U ↦ W U * Y U ^ 2)
        (hW.mul (hx.pow 2)) (hW.mul (hy.pow 2))]
      refine ymExpect4D_mono G hs β (cube4 M)
        ((hW.mul (hx.pow 2)).sub (hW.mul (hy.pow 2))) (hf.mul hq) ?_
      intro U
      have hxy : X U = max (q U) (Y U) := rfl
      unfold F
      rw [hxy]
      rcases le_total (q U) (Y U) with h | h
      · rw [max_eq_right h]
        simp
      · rw [max_eq_left h]
        linarith only [mul_nonneg (h0 U) (sq_nonneg (q U - Y U))]
    have hdiff : E (fun U ↦ F U * q U) =
        E (fun U ↦ W U * (2 * X U) * H U) - E (fun U ↦ W U * (2 * Y U) * H U) := by
      unfold E q
      rw [← ymExpect4D_mul_ballCondExpect_eq G hs β z hf hH ef,
        ← ymExpect4D_sub G hs β (cube4 M)
          (F := fun U ↦ W U * (2 * X U) * H U) (F' := fun U ↦ W U * (2 * Y U) * H U)
          ((hW.mul (continuous_const.mul hx)).mul hH)
          ((hW.mul (continuous_const.mul hy)).mul hH)]
      congr 1
      funext U
      unfold F
      ring
    rw [hdiff] at hstep
    change E (fun U ↦ W U * Y U ^ 2) ≤ E (fun U ↦ W U * (2 * Y U) * H U) at hi
    change E (fun U ↦ W U * X U ^ 2) ≤ E (fun U ↦ W U * (2 * X U) * H U)
    linarith only [hstep, hi]

/-- Doob's square constant, retaining the exterior weight and Wilson law. -/
theorem peak_square (hs : Continuous s) (β : ℝ) (z : S) (hH : Continuous H)
    (hW : Continuous W) (h0 : ∀ U, 0 ≤ W U) (b d : ℕ)
    (hext : ∀ U V : Ω, (∀ e, ¬ ballLinkPred M (b + d) z e → U e = V e) → W U = W V) :
    ymExpect4D G s β (cube4 M) (fun U ↦ W U * peak s β z H b d U ^ 2) ≤
      4 * ymExpect4D G s β (cube4 M) (fun U ↦ W U * H U ^ 2) := by
  let X := peak s β z H b d
  have hx : Continuous X := peak_cont hs β z hH b d
  have h := peak_pairing hs β z hH hW h0 b d hext
  have h' : ymExpect4D G s β (cube4 M) (fun U ↦ W U * (2 * X U) * H U) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (1/2) * (W U * X U ^ 2) + 2 * (W U * H U ^ 2)) := by
    refine ymExpect4D_mono G hs β (cube4 M) ((hW.mul (continuous_const.mul hx)).mul hH)
      ((continuous_const.mul (hW.mul (hx.pow 2))).add
        (continuous_const.mul (hW.mul (hH.pow 2)))) ?_
    intro U
    linarith only [mul_nonneg (h0 U) (sq_nonneg (X U - 2 * H U))]
  rw [ymExpect4D_add G hs β (cube4 M)
    (F := fun U ↦ (1/2) * (W U * X U ^ 2)) (F' := fun U ↦ 2 * (W U * H U ^ 2))
    (continuous_const.mul (hW.mul (hx.pow 2)))
    (continuous_const.mul (hW.mul (hH.pow 2))), ymExpect4D_const_mul, ymExpect4D_const_mul] at h'
  unfold X at h'
  linarith only [h, h']

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
theorem separated {x y : S} {a b : ℕ} (h : a + b < torusInfDist M x y)
    {U V : Ω} (hU : ∀ e, ¬ ballLinkPred M a x e → U e = V e)
    (e : Link4D (cube4 M)) (he : ballLinkPred M b y e) : U e = V e := by
  apply hU
  intro hh
  have ht := torusInfDist_triangle x e.1 y
  rw [torusInfDist_symm M e.1 y] at ht
  exact (not_le.mpr h) (ht.trans (Nat.add_le_add hh he))

/-- Eliminate maxima one at a time. No independence assertion about
the boundary data is used. -/
theorem peak_product {J : Type} (hs : Continuous s) (β : ℝ)
    (z : J → S) (f : J → Ω → ℝ) (b d : ℕ)
    (hf : ∀ i, Continuous (f i))
    (hl : ∀ i (U V : Ω), (∀ e, ballLinkPred M b (z i) e → U e = V e) → f i U = f i V)
    (hsep : ∀ i j, i ≠ j → 2 * (b + d) + 1 < torusInfDist M (z i) (z j))
    (I : Finset J) (hW : Continuous W) (h0 : ∀ U, 0 ≤ W U)
    (he : ∀ i ∈ I, ∀ U V : Ω, (∀ e, ¬ ballLinkPred M (b + d) (z i) e → U e = V e) →
      W U = W V) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ W U * ∏ i ∈ I, peak s β (z i) (f i) b d U ^ 2) ≤
      4 ^ I.card * ymExpect4D G s β (cube4 M) (fun U ↦ W U * ∏ i ∈ I, f i U ^ 2) := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty => simp
  | @insert i I hi ih =>
    let P := fun U ↦ ∏ j ∈ I, peak s β (z j) (f j) b d U ^ 2
    let V := fun U ↦ W U * P U
    let T := fun U ↦ W U * f i U ^ 2
    have hc : Continuous V :=
      hW.mul (continuous_finsetProd _ fun j _ ↦ (peak_cont hs β (z j) (hf j) b d).pow 2)
    have hv : ∀ U, 0 ≤ V U := fun U ↦
      mul_nonneg (h0 U) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    have hx : ∀ U U' : Ω, (∀ e, ¬ ballLinkPred M (b + d) (z i) e → U e = U' e) →
        V U = V U' := by
      intro U U' hag
      unfold V P
      rw [he i (Finset.mem_insert_self i I) U U' hag]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hd := hsep i j (by rintro rfl; contradiction)
      rw [peak_local s β (z j) b d (hl j)
        (separated (by omega : b + d+(b + d+1) < torusInfDist M (z i) (z j)) hag)]
    have ht : ∀ j ∈ I, ∀ U U' : Ω, (∀ e, ¬ ballLinkPred M (b + d) (z j) e → U e = U' e) →
        T U = T U' := by
      intro j hj U U' hag
      have hd := hsep j i (by rintro rfl; contradiction)
      unfold T
      rw [he j (Finset.mem_insert_of_mem hj) U U' hag, hl i U U'
        (separated (by omega : b + d+b < torusInfDist M (z j) (z i)) hag)]
    have h1 := peak_square hs β (z i) (hf i) hc hv b d hx
    have h2 := ih (W := T) (hW.mul ((hf i).pow 2))
      (fun U ↦ mul_nonneg (h0 U) (sq_nonneg _)) ht
    have hEq (a : Ω → ℝ) : (fun U ↦ V U * a U) = fun U ↦ W U * (a U * P U) := by
      funext U
      unfold V
      ring
    rw [hEq (fun U ↦ peak s β (z i) (f i) b d U ^ 2),
      hEq (fun U ↦ f i U ^ 2)] at h1
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ' (4 : ℝ) I.card]
    refine h1.trans ?_
    rw [mul_assoc (4 : ℝ) (4 ^ I.card)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
    unfold T at h2
    simp only [mul_assoc] at h2
    exact h2

end Square

section Heads

open Aperanton.Klitys
open Aperanton.WilsonContactHead
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
  (charge charge_cont siteCost siteCost_pos joint_moment)
open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D (raw_reads)
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D (ymExpect4D_exp_ge_exp_ymExpect4D)
variable {M : ℕ} [NeZero M] {β : ℝ} {J : Type} [Fintype J]
local notation "Ω" => (Link4D (cube4 M) → SU2Group)
local notation "S" => Site4D (cube4 M)

/-- Half the exponent before the square estimate. -/
def headWeight (β : ℝ) (k l : Fin 4) (z : S) (U : Ω) : ℝ :=
  Real.exp (β / 768 * |raw k l z U - fieldMean chi β (cube4 M) (raw k l)|)

theorem head_cont (β : ℝ) (k l : Fin 4) (z : S) :
    Continuous (headWeight β k l z) :=
  (continuous_const.mul ((raw_cont k l z).sub continuous_const).abs).rexp

theorem head_local (β : ℝ) (k l : Fin 4) (z : S) (U V : Ω)
    (h : ∀ e, ballLinkPred M 2 z e → U e = V e) :
    headWeight β k l z U = headWeight β k l z V := by
  have he := raw_reads (M := M) (R := 0) (le_of_eq (torusInfDist_self M z)) k l h
  unfold headWeight
  rw [he]

/-- The six-face price includes centering at the actual torus mean. -/
theorem head_face_bound (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i) {k l : Fin 4}
    (hk : 0 < k) (hkl : k < l) (z : S) (U : Ω) :
    headWeight β k l z U ^ 2 ≤ Real.exp (siteCost / 6) ^ 3 *
      Real.exp (β / 48 * charge (headFaces hkl z) U) := by
  let a := β / 384
  let m := fieldMean chi β (cube4 M) (raw k l)
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hf := raw_cont k l (0 : S)
  have hmean : |m| ≤ ymExpect4D SU2Group chi β (cube4 M) (fun V ↦ |raw k l 0 V|) :=
    Aperanton.Peristrophe.abs_ymExpect4D_le hc β (raw k l 0) hf.abs (fun _ ↦ le_rfl)
  have h0 : Real.exp (a * |m|) ≤ Real.exp (siteCost / 6) ^ 3 := by
    have hj := ymExpect4D_exp_ge_exp_ymExpect4D SU2Group hc β (cube4 M)
      (F := fun V ↦ a * |raw k l 0 V|) (continuous_const.mul hf.abs)
    rw [ymExpect4D_const_mul SU2Group chi β (cube4 M) a (fun V ↦ |raw k l 0 V|)] at hj
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean ha)).trans
      (hj.trans (raw_mgf n hN n' hn' ht hside hk hkl 0))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le)
  change Real.exp (β / 768 * |raw k l z U - m|) ^ 2 ≤ _
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold a
  linarith only [mul_le_mul_of_nonneg_left (raw_charge hk hkl z U) ht,
    mul_le_mul_of_nonneg_left (abs_sub (raw k l z U) m) ht]

theorem face_near {k l : Fin 4} {hkl : k < l} {z : S} {p : Plaquette4D (cube4 M)}
    (hp : p ∈ headFaces hkl z) : torusInfDist M z p.1 ≤ 1 := by
  simp only [headFaces, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · change torusInfDist M z z ≤ 1
    simp [torusInfDist_self]
  · change torusInfDist M z z ≤ 1
    simp [torusInfDist_self]
  · exact torusInfDist_shiftSite4D_le_one z 0

theorem joint_head_square (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i) (z : J → S) (k l : J → Fin 4)
    (hk : ∀ i, 0 < k i) (hkl : ∀ i, k i < l i)
    (hsep : ∀ i j, i ≠ j → 2 < torusInfDist M (z i) (z j)) :
    ymExpect4D SU2Group chi β (cube4 M) (fun U ↦ ∏ i, headWeight β (k i) (l i) (z i) U ^ 2)
      ≤ (Real.exp (siteCost / 6) ^ 6) ^ Fintype.card J := by
  classical
  let B := Real.exp (siteCost / 6)
  have hb : 1 ≤ B := Real.one_le_exp_iff.mpr (div_nonneg siteCost_pos.le (by norm_num))
  let P := fun i ↦ headFaces (hkl i) (z i)
  let L := Finset.univ.biUnion P
  have hcard : L.card ≤ Fintype.card J * 3 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset J)) ↦
      headFaces_card (hkl i) (z i))
  have he (U : Ω) : charge L U = ∑ i, charge (P i) U := by
    unfold L charge
    apply Finset.sum_biUnion
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hi hj ↦ ?_
    have h := torusInfDist_triangle (z i) p.1 (z j)
    rw [torusInfDist_symm M p.1 (z j)] at h
    exact (not_le.mpr (hsep i j hij)) (h.trans (Nat.add_le_add (face_near hi) (face_near hj)))
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hm := joint_moment n hN n' hn' ht hside L
  have hmono : ∀ U : Ω, (∏ i, headWeight β (k i) (l i) (z i) U ^ 2) ≤
      (B ^ 3) ^ Fintype.card J * Real.exp (β / 48 * charge L U) := by
    intro U
    rw [he, Finset.mul_sum, Real.exp_sum, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
      (fun i _ ↦ head_face_bound n hN n' hn' ht hside (hk i) (hkl i) (z i) U)
  have hh := ymExpect4D_mono SU2Group hc β (cube4 M)
    (continuous_finsetProd _ fun i _ ↦ (head_cont β (k i) (l i) (z i)).pow 2)
    (continuous_const.mul (continuous_const.mul (charge_cont L)).rexp) hmono
  change ymExpect4D SU2Group chi β (cube4 M)
      (fun U ↦ ∏ i, headWeight β (k i) (l i) (z i) U ^ 2) ≤
    ymExpect4D SU2Group chi β (cube4 M)
      (fun U ↦ (B ^ 3) ^ Fintype.card J * Real.exp (β / 48 * charge L U)) at hh
  rw [ymExpect4D_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (hm.trans (pow_le_pow_right₀ hb hcard))
    (by unfold B; positivity)).trans_eq ?_)
  change (B ^ 3) ^ Fintype.card J * B ^ (Fintype.card J * 3) = (B ^ 6) ^ Fintype.card J
  rw [← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  omega

/-- A single continuous envelope for every choice of ball radius. -/
theorem head_peak (ht : 0 ≤ β) (z : S) (k l : Fin 4) (d : ℕ) {r : ℕ}
    (hr : 2 ≤ r) (hd : r < 2 + d) (U : Ω) :
    Real.exp (β / 384 * |ballCondExpect SU2Group chi β M r z (raw k l z) U -
        fieldMean chi β (cube4 M) (raw k l)|) ≤
      peak chi β z (headWeight β k l z) 2 d U ^ 2 := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  let c := fieldMean chi β (cube4 M) (raw k l)
  have h := ballCondExpect_exp_abs_le SU2Group hs β (r := r) z
    (show Continuous (fun V ↦ raw k l z V - c) from (raw_cont k l z).sub continuous_const)
    (by positivity : 0 ≤ β / 768) U
  rw [centered_projection hs β z (raw_cont k l z) c] at h
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le
    (h.trans (peak_upper chi β z (headWeight β k l z) hr hd U)) 2)
  rw [sq, ← Real.exp_add]
  unfold c
  congr 1
  ring

open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D (exp_abs_annulusCondCentred_le_sum)

theorem head_annulus_peak (ht : 0 ≤ β) (z : S) (k l : Fin 4) (d : ℕ) {r : ℕ}
    (hr : 2 ≤ r) (hd : 2 * r ≤ 2 + d) (U : Ω) :
    Real.exp (β / 384 * |annulusCondCentred SU2Group chi β M r (raw k l) z U|) ≤
      peak chi β z (headWeight β k l z) 2 d U ^ 2 := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (exp_abs_annulusCondCentred_le_sum SU2Group chi β (by omega : 1 ≤ r)
    (raw k l) z (by positivity : 0 ≤ β / 384) U).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (head_peak ht z k l d (r := r + j.val) (by omega) (by omega) U)
    (one_div_pos.mpr hp).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Joint exponential estimate under the uncut periodic Wilson measure,
with one continuous majorant before *all* choices of radii, including
choices made after observing all the fields. -/
theorem joint_adaptive (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i) (z : J → S) (k l : J → Fin 4)
    (hk : ∀ i, 0 < k i) (hkl : ∀ i, k i < l i) (d : ℕ)
    (hsep : ∀ i j, i ≠ j → 2 * (2 + d) + 1 < torusInfDist M (z i) (z j)) :
    ∃ B : Ω → ℝ, Continuous B ∧
      ymExpect4D SU2Group chi β (cube4 M) B ≤
        (4 * Real.exp (siteCost / 6) ^ 6) ^ Fintype.card J ∧
      (∀ (U : Ω) (r : J → ℕ), (∀ i, 2 ≤ r i ∧ r i < 2 + d) →
        Real.exp (β / 384 * ∑ i, |ballCondExpect SU2Group chi β M (r i) (z i)
          (raw (k i) (l i) (z i)) U - fieldMean chi β (cube4 M) (raw (k i) (l i))|) ≤ B U) ∧
      (∀ (U : Ω) (r : J → ℕ), (∀ i, 2 ≤ r i ∧ 2 * r i ≤ 2 + d) →
        Real.exp (β / 384 * ∑ i, |annulusCondCentred SU2Group chi β M (r i)
          (raw (k i) (l i)) (z i) U|) ≤ B U) := by
  let H := fun i ↦ headWeight β (k i) (l i) (z i)
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hH : ∀ i, Continuous (H i) := fun i ↦ head_cont β _ _ _
  refine ⟨fun U ↦ ∏ i, peak chi β (z i) (H i) 2 d U ^ 2,
    continuous_finsetProd _ fun i _ ↦ (peak_cont hc β (z i) (hH i) 2 d).pow 2, ?_, ?_, ?_⟩
  · have hm := peak_product hc β z H 2 d hH (fun i ↦ head_local β _ _ _) hsep
      Finset.univ (continuous_const (y := (1 : ℝ))) (fun _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ rfl)
    simp only [one_mul, Finset.card_univ] at hm
    rw [mul_pow (4 : ℝ)]
    exact hm.trans (mul_le_mul_of_nonneg_left (joint_head_square n hN n' hn' ht hside z k l
      hk hkl (fun i j hij ↦ lt_of_le_of_lt (by omega) (hsep i j hij))) (by positivity))
  · intro U r hr
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ head_peak ht (z i) (k i) (l i) d (hr i).1 (hr i).2 U)
  · intro U r hr
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ head_annulus_peak ht (z i) (k i) (l i) d (hr i).1 (hr i).2 U)

end Heads
end
end Aperanton.WilsonHeadMaxima
