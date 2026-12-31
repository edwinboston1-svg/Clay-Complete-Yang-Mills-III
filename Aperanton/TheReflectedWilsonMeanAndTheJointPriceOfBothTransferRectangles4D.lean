import Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
import Aperanton.PolynomialsOfTheBondsOfAFamilyOfSU2WithABondThroughTheGaugeMembersAtASite4D

/-!
# Reflection at a marked spatial plaquette in the polynomial Wilson integral

The two opposite boundaries of a side-four reflection form a perfect
matching of sites. Fix precisely those spatial links to the identity and
integrate two independent copies of the other half. The character on
a crossing face is a positive kernel. Its centered insertion has that
property at the isolated plaquette mean, with the index thirteen term
still present. All other spatial faces are kept at the original weight.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open MeasureTheory
open scoped ComplexConjugate
namespace Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.PositivityOfTheSpinCharactersOfBonds4D
open Aperanton.PolynomialsOfTheBondsOfAFamily4D (isGram_const isGram_add)
open Aperanton.RaisedWilsonPairs4D (faceTwelve taylorTotal)
open private single_character_sum level_zero_pos cInt sp_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "ℤ₄" => ZMod (2*2)

private def Pos (K : Ω → Ω → ℝ) := IsGram fun X Y ↦ (K X Y : ℂ)

private lemma Pos.const {a : ℝ} (ha : 0 ≤ a) : Pos fun _ _ ↦ a := isGram_const ha

private lemma Pos.add {K H : Ω → Ω → ℝ} (hk : Pos K) (hh : Pos H) :
    Pos fun X Y ↦ K X Y + H X Y := by
  unfold Pos at *
  simp only [Complex.ofReal_add]
  exact isGram_add hk hh

private lemma Pos.mul {K H : Ω → Ω → ℝ} (hk : Pos K) (hh : Pos H) :
    Pos fun X Y ↦ K X Y * H X Y := by
  unfold Pos at *
  simp only [Complex.ofReal_mul]
  exact IsGram.mul hk hh

private lemma Pos.sum {ι : Type} (s : Finset ι) (K : ι → Ω → Ω → ℝ)
    (h : ∀ i ∈ s, Pos (K i)) : Pos fun X Y ↦ ∑ i ∈ s, K i X Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Pos.const le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma Pos.prod {ι : Type} (s : Finset ι) (K : ι → Ω → Ω → ℝ)
    (h : ∀ i ∈ s, Pos (K i)) : Pos fun X Y ↦ ∏ i ∈ s, K i X Y := by
  unfold Pos at *
  simp only [Complex.ofReal_prod]
  exact IsGram.prod s _ h

private lemma Pos.self {f : Ω → ℝ} (hf : Continuous f) : Pos fun X Y ↦ f X * f Y := by
  refine ⟨Unit, inferInstance, fun _ X ↦ (f X : ℂ),
    fun _ ↦ Complex.continuous_ofReal.comp hf, fun X Y ↦ ?_⟩
  simp [mul_comm]

private lemma Pos.integral {K : Ω → Ω → ℝ} (hk : Pos K) :
    0 ≤ ∫ X, ∫ Y, K X Y ∂μ₃ ∂μ₃ := by
  obtain ⟨κ, _, U, hu, he⟩ := hk
  have hi (i) := (hu i).integrable_of_hasCompactSupport
    (μ := μ₃) (HasCompactSupport.of_compactSpace _)
  have h1 (X : Ω) : ((∫ Y, K X Y ∂μ₃ : ℝ) : ℂ) =
      ∑ j, (∫ Y, U j Y ∂μ₃) * conj (U j X) := by
    rw [← integral_complex_ofReal]
    simp only [he]
    rw [integral_finsetSum _ fun j _ ↦ (hi j).mul_const _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_mul_const _ _
  have hc (i) : Integrable (fun X ↦ conj (U i X)) μ₃ :=
    (Complex.continuous_conj.comp (hu i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : (∫ X, ∫ Y, K X Y ∂μ₃ ∂μ₃) = ∑ j, Complex.normSq (∫ Y, U j Y ∂μ₃) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [h1]
    rw [integral_finsetSum _ fun j _ ↦ (hc j).const_mul _]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_conj, Complex.mul_conj]
  rw [eq]
  exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma spin_pos (m : ℕ) (e : Link3D Λ) :
    Pos fun X Y ↦ spinChar m (Y e * (X e)⁻¹) := by
  refine ⟨Fin (m+1) × Fin (m+1), inferInstance,
    fun p Y ↦ (spinRep m).ρ (Y e) p.1 p.2,
    fun p ↦ ((spinRep m).ρ_cont p.1 p.2).comp (continuous_apply e), fun X Y ↦ ?_⟩
  dsimp only
  rw [← spinRep_char, char_mul_inv]

def coef (j : ℕ) : ℝ := (endpoint : ℝ)^j / (j.factorial : ℝ)

def marked (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range 13, coef j * (ballot (j+1) k : ℝ)) -
    2 * fundamental * tiltPoly 13 k endpoint

theorem marked_constant : marked 0 = 0 := by
  have h := eigen_one_poly
  change tiltPoly 13 1 endpoint / ((((1 : ℕ) : ℝ) + 1) * tiltPoly 13 0 endpoint) = _ at h
  have hp : 0 < tiltPoly 13 0 endpoint := level_zero_pos
  rw [div_eq_iff (by positivity)] at h
  unfold marked
  simp_rw [ballot_succ_zero]
  change tiltPoly 13 1 endpoint - _ = _
  rw [h]
  ring

def raisedCoeff (t k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 13, coef j * (ballot (j+t) k : ℝ)

private lemma coef_nn (j : ℕ) : 0 ≤ coef j :=
  div_nonneg (pow_nonneg (by norm_num [endpoint]) j) (by positivity)

private lemma coef_lower {b : ℝ} (h : b ≤ 1) (j : ℕ) : b * coef (j+1) ≤ coef j := by
  refine (mul_le_of_le_one_left (coef_nn _) h).trans ?_
  unfold coef
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  refine div_le_div₀ (pow_nonneg (by norm_num [endpoint]) _) (mul_le_of_le_one_right
    (pow_nonneg (by norm_num [endpoint]) _) (by norm_num [endpoint])) (by positivity) ?_
  exact le_mul_of_one_le_left (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])

private lemma consecutive {b : ℝ} {t k : ℕ} (h : b ≤ 1) (hz : ballot t k = 0) :
    b * raisedCoeff t k ≤ raisedCoeff (t+1) k := by
  unfold raisedCoeff
  conv_lhs => rw [Finset.sum_range_succ' _ 12, zero_add, hz]
  conv_rhs => rw [Finset.sum_range_succ _ 12]
  simp only [Nat.cast_zero, mul_zero, add_zero, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (le_add_of_nonneg_right
    (mul_nonneg (coef_nn _) (by positivity)))
  intro j _
  rw [← mul_assoc, Nat.add_right_comm j 1 t, Nat.add_assoc j t 1]
  exact mul_le_mul_of_nonneg_right (coef_lower h j) (by positivity)

set_option maxHeartbeats 1800000 in
-- Unfold both finite character sums for the raised coefficient.
theorem marked_nonneg (k : ℕ) : 0 ≤ marked k := by
  cases k with
  | zero => exact marked_constant.ge
  | succ k =>
    apply sub_nonneg.mpr
    exact consecutive (t := 0) (k := k+1) (show 2 * fundamental ≤ 1 by
      linarith only [fundamental_window.2]) (ballot_zero_succ k)

def face (a : ℝ) := faceTwelve ((endpoint : ℝ) * a)
def insertFace (a : ℝ) := (a - 2 * fundamental) * face a

set_option maxHeartbeats 1700000 in
-- Expand one power at a time before exchanging the two sums.
private lemma raised_sum (g : SU2Group) (t n : ℕ) (hn : 13 + t ≤ n) :
    χ g ^ t * face (χ g) = ∑ k ∈ Finset.range n, raisedCoeff t k * spinChar k g := by
  unfold face faceTwelve raisedCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have h0 : j+t < n := by omega
  calc
    _ = coef j * χ g ^ (j+t) := by rw [coef, pow_add, mul_pow]; ring
    _ = _ := by
      rw [charPlaq_pow_eq_sum_range h0, Finset.mul_sum]
      simp_rw [mul_assoc]

/-- There are fourteen harmonic slots, including the raised last slot. -/
theorem inserted_sum (g : SU2Group) :
    insertFace (χ g) = ∑ k ∈ Finset.range 14, marked k * spinChar k g := by
  have hx := raised_sum g 1 14 (by decide)
  have hy := raised_sum g 0 14 (by decide)
  simp only [pow_one] at hx
  simp only [pow_zero, one_mul] at hy
  rw [insertFace, sub_mul, hx, hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = (raisedCoeff 1 k - 2 * fundamental * raisedCoeff 0 k) * spinChar k g
  ring

private lemma face_pos (e : Link3D Λ) :
    Pos fun X Y ↦ face (χ (Y e * (X e)⁻¹)) := by
  simp_rw [face, single_character_sum]
  exact Pos.sum _ (fun k X Y ↦ tiltPoly 13 (k : Fin 13) endpoint * spinChar k (Y e * (X e)⁻¹))
    (fun _ _ ↦ (Pos.const (tiltPoly_nonneg _ _ (by norm_num [endpoint]))).mul (spin_pos _ _))

private lemma inserted_pos (e : Link3D Λ) :
    Pos fun X Y ↦ insertFace (χ (Y e * (X e)⁻¹)) := by
  simp_rw [inserted_sum]
  exact Pos.sum _ (fun k X Y ↦ marked k * spinChar k (Y e * (X e)⁻¹))
    (fun k _ ↦ (Pos.const (marked_nonneg k)).mul (spin_pos _ _))


/-! ### Fix the two disjoint sets of crossing links -/

private structure Cut where
  i : Fin 3
  c : ℤ₄

namespace Cut
variable (r : Cut)

private def time (x : Site3D Λ) : ℤ₄ := x r.i - r.c
private def mirror (x : Site3D Λ) : Site3D Λ :=
  Function.update x r.i (r.c + (1 - r.time x))
private def down (x : Site3D Λ) : Site3D Λ := Function.update x r.i (x r.i - 1)
private def back (x : Site3D Λ) := r.mirror (shiftSite3D x r.i)
private def rev (e : Link3D Λ) : Link3D Λ :=
  (if e.2 = r.i then r.back e.1 else r.mirror e.1, e.2)
private abbrev across (e : Link3D Λ) :=
  e.2 = r.i ∧ (r.time e.1 = 0 ∨ r.time e.1 = 2)

private lemma time_mirror (x : Site3D Λ) : r.time (r.mirror x) = 1 - r.time x := by
  unfold time mirror
  rw [Function.update_self]
  unfold time
  abel

private lemma time_step (x : Site3D Λ) : r.time (shiftSite3D x r.i) = r.time x + 1 := by
  simp only [time, shiftSite3D, Function.update_self]
  abel

private lemma time_other (x : Site3D Λ) {j : Fin 3} (hj : j ≠ r.i) :
    r.time (shiftSite3D x j) = r.time x := by
  simp [time, shiftSite3D, Function.update_of_ne (Ne.symm hj)]

private lemma down_step (x : Site3D Λ) : r.down (shiftSite3D x r.i) = x := by
  funext j
  by_cases h : j = r.i
  · subst j
    simp [down, shiftSite3D]
  · simp [down, shiftSite3D, Function.update_of_ne h]

private lemma mirror_mirror (x : Site3D Λ) : r.mirror (r.mirror x) = x := by
  funext j
  by_cases h : j = r.i
  · subst j
    rw [mirror, Function.update_self, time_mirror]
    unfold time
    abel
  · simp [mirror, Function.update_of_ne h]

private lemma mirror_other (x : Site3D Λ) {j : Fin 3} (hj : j ≠ r.i) :
    r.mirror (shiftSite3D x j) = shiftSite3D (r.mirror x) j := by
  funext k
  by_cases hk : k = r.i
  · subst k
    simp only [mirror, time, shiftSite3D, Function.update_of_ne (Ne.symm hj),
      Function.update_self]
  · by_cases hl : k = j
    · subst k
      simp [mirror, shiftSite3D, Function.update_of_ne hj]
    · simp [mirror, shiftSite3D, Function.update_of_ne hk, Function.update_of_ne hl]

private lemma step_back (x : Site3D Λ) :
    shiftSite3D (r.back x) r.i = r.mirror x := by
  funext k
  by_cases h : k = r.i
  · subst k
    unfold back
    rw [shiftSite3D, Function.update_self, mirror, mirror, Function.update_self,
      Function.update_self, time_step]
    abel
  · simp [back, shiftSite3D, mirror, Function.update_of_ne h]

private lemma back_back (x : Site3D Λ) : r.back (r.back x) = x := by
  rw [back, step_back, mirror_mirror]

private lemma back_other (x : Site3D Λ) {j : Fin 3} (hj : j ≠ r.i) :
    r.back (shiftSite3D x j) = shiftSite3D (r.back x) j := by
  change r.mirror (shiftSite3D (shiftSite3D x j) r.i) = shiftSite3D (r.mirror (shiftSite3D x r.i)) j
  rw [shiftSite3D_comm _ hj, mirror_other _ _ hj]

private lemma rev_rev (e : Link3D Λ) : r.rev (r.rev e) = e := by
  by_cases h : e.2 = r.i
  · suffices (e.1, r.i) = e by simpa [rev, h, back_back] using this
    exact Prod.ext rfl h.symm
  · simp [rev, h, mirror_mirror]

private abbrev westSide (e : Link3D Λ) :=
  r.time e.1 = 3 ∨ (e.2 ≠ r.i ∧ r.time e.1 = 0)

private def glue (X Y : Ω) : Ω := fun e ↦
  if r.across e then 1 else if r.westSide e then X e
  else if e.2 = r.i then (Y (r.rev e))⁻¹ else Y (r.rev e)

private lemma ct_glue : Continuous (fun p : Ω × Ω ↦ r.glue p.1 p.2) := by
  refine continuous_pi fun e ↦ ?_
  unfold glue
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_fst
  · exact ((continuous_apply _).comp continuous_snd).inv
  · exact (continuous_apply _).comp continuous_snd

private def pin (U : Ω) (x : Site3D Λ) : SU2Group :=
  if r.time x = 0 ∨ r.time x = 2 then 1 else U (r.down x,r.i)

private lemma fixed (U : Ω) (e : Link3D Λ) (h : r.across e) :
    r.pin U e.1 * U e * (r.pin U (shiftSite3D e.1 e.2))⁻¹ = 1 := by
  obtain ⟨x,j⟩ := e
  change j = r.i ∧ (r.time x = 0 ∨ r.time x = 2) at h
  obtain ⟨hj,hx⟩ := h
  subst j
  have ht : ¬ (r.time x + 1 = 0 ∨ r.time x + 1 = 2) :=
      (show ∀ z : ℤ₄, z = 0 ∨ z = 2 → ¬ (z + 1 = 0 ∨ z + 1 = 2) by decide) _ hx
  change r.pin U x * U (x,r.i) * (r.pin U (shiftSite3D x r.i))⁻¹ = 1
  simp only [pin, time_step, ite_eq_left hx, ite_eq_right ht, down_step, one_mul, mul_inv_cancel]

/-- The two seam wires over each transverse coordinate have disjoint
endpoints. Both become the identity in the same gauge rotation. -/
private lemma translations (U : Ω) :
    ∃ A B C D : Ω, ∀ X Y, r.glue (A * X * B) (C * Y * D) =
        gauge3D (r.pin U) (U * r.glue X Y) := by
  let A : Ω := fun e ↦ r.pin U e.1 * U e
  let B : Ω := fun e ↦ (r.pin U (shiftSite3D e.1 e.2))⁻¹
  let C : Ω := fun e ↦ if e.2 = r.i then (B (r.rev e))⁻¹ else A (r.rev e)
  let D : Ω := fun e ↦ if e.2 = r.i then (A (r.rev e))⁻¹ else B (r.rev e)
  refine ⟨A,B,C,D,fun X Y ↦ ?_⟩
  funext e
  have he : gauge3D (r.pin U) (U * r.glue X Y) e = A e * r.glue X Y e * B e := by
    simp only [A, B, gauge3D, Pi.mul_apply, mul_assoc]
  rw [he]
  by_cases h : r.across e
  · simp only [glue, ite_eq_left h, mul_one]
    exact (r.fixed U e h).symm
  by_cases hw : r.westSide e
  · simp only [glue, ite_eq_right h, ite_eq_left hw, Pi.mul_apply]
  have hr : (r.rev e).2 = e.2 := rfl
  by_cases ht : e.2 = r.i <;>
    simp [glue, h, hw, ht, Pi.mul_apply, C, D, hr, rev_rev, mul_assoc]

set_option maxHeartbeats 1900000 in
-- Use product Haar on both complete fields. Unused coordinates integrate to one.
private theorem glued_integral {F : Ω → ℝ} (hF : Continuous F)
    (hinv : ∀ g X, F (gauge3D g X) = F X) :
    (∫ V, F V ∂μ₃) = ∫ X, ∫ Y, F (r.glue X Y) ∂μ₃ ∂μ₃ := by
  let _ : Measure.IsMulRightInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  let ν := (μ₃).prod μ₃
  let G := fun p : Ω × Ω ↦ F (r.glue p.1 p.2)
  have hg : Continuous G := hF.comp r.ct_glue
  have shift (U : Ω) : (∫ p : Ω × Ω, F (U * r.glue p.1 p.2) ∂ν) = ∫ p, G p ∂ν := by
    obtain ⟨A,B,C,D,he⟩ := r.translations U
    have e (p : Ω × Ω) : F (U * r.glue p.1 p.2) = G ((A,C) * p * (B,D)) := by
      change _ = F (r.glue (A * p.1 * B) (C * p.2 * D))
      rw [he,hinv]
    have hc : Continuous (fun p : Ω × Ω ↦ F (U * r.glue p.1 p.2)) :=
      hF.comp (continuous_const.mul r.ct_glue)
    rw [integral_prod _ (cInt ν hc), integral_prod G (cInt ν hg)]
    have translate (g : Ω → ℝ) (a b : Ω) :
        (∫ x, g (a * x * b) ∂μ₃) = ∫ x, g x ∂μ₃ :=
      (integral_mul_left_eq_self (μ := μ₃) (fun x ↦ g (x * b)) a).trans
        (integral_mul_right_eq_self (μ := μ₃) g b)
    refine Eq.trans ?_ (translate (fun X ↦ ∫ Y, G (X,Y) ∂μ₃) A B)
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    refine Eq.trans ?_ (translate (fun Y ↦ G (A*X*B,Y)) C D)
    exact integral_congr_ae (Filter.Eventually.of_forall fun Y ↦ e (X,Y))
  have hc : Continuous (fun p : (Ω × Ω) × Ω ↦ F (p.2 * r.glue p.1.1 p.1.2)) :=
    hF.comp (continuous_snd.mul (r.ct_glue.comp continuous_fst))
  have hs : (∫ p : Ω × Ω, ∫ U, F (U * r.glue p.1 p.2) ∂μ₃ ∂ν) =
      ∫ U, ∫ p : Ω × Ω, F (U * r.glue p.1 p.2) ∂ν ∂μ₃ :=
    integral_integral_swap (cInt (ν.prod μ₃) hc)
  simp only [integral_mul_right_eq_self F, shift, integral_const, probReal_univ, one_smul] at hs
  exact hs.trans (integral_prod G (cInt ν hg))

private def tr4 (X : Ω) (x : Site3D Λ) (i j : Fin 3) : ℝ :=
  χ (X (x,i) * X (shiftSite3D x i,j) * (X (shiftSite3D x j,i))⁻¹ * (X (x,j))⁻¹)

private lemma tr4_rev (X : Ω) (x : Site3D Λ) (i j : Fin 3) :
    tr4 X x i j = tr4 X x j i := by
  unfold tr4
  rw [← charPlaq_inv SU2Group su2FundRep (_ * (X (x,j))⁻¹)]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

private lemma tr_reverse (a b c d : SU2Group) :
    χ (a⁻¹ * b * c * d⁻¹) = χ (a * d * c⁻¹ * b⁻¹) := by
  rw [← charPlaq_conj SU2Group su2FundRep a (a⁻¹ * b * c * d⁻¹),
    ← charPlaq_inv SU2Group su2FundRep (a * d * c⁻¹ * b⁻¹)]
  congr 1
  group

private lemma tangent_zero (X Y : Ω) (x : Site3D Λ) {j : Fin 3}
    (hj : j ≠ r.i) (ht : r.time x = 0 ∨ r.time x = 3) :
    r.glue X Y (x,j) = X (x,j) := by
  rcases ht with ht | ht <;> simp [glue, across, westSide, ht, hj]

private lemma tangent_one (X Y : Ω) (x : Site3D Λ) {j : Fin 3}
    (hj : j ≠ r.i) (ht : r.time x = 1 ∨ r.time x = 2) :
    r.glue X Y (x,j) = Y (r.mirror x,j) := by
  have h : r.time x ≠ 3 ∧ r.time x ≠ 0 :=
    (show ∀ t : ℤ₄, t = 1 ∨ t = 2 → t ≠ 3 ∧ t ≠ 0 by decide) _ ht
  simp [glue, across, westSide, rev, h.1, h.2, hj]

private lemma tangent_trace (X Y : Ω) (x : Site3D Λ) {a b : Fin 3}
    (ha : a ≠ r.i) (hb : b ≠ r.i) :
    tr4 (r.glue X Y) x a b =
      if r.time x = 3 ∨ r.time x = 0 then tr4 X x a b else tr4 Y (r.mirror x) a b := by
  unfold tr4
  split
  next h =>
    have ht := Or.symm h
    rw [r.tangent_zero X Y x ha ht,
      r.tangent_zero X Y (shiftSite3D x a) hb (by rw [time_other r x ha]; exact ht),
      r.tangent_zero X Y (shiftSite3D x b) ha (by rw [time_other r x hb]; exact ht),
      r.tangent_zero X Y x hb ht]
  next h =>
    have ht := (show ∀ t : ℤ₄, ¬ (t = 3 ∨ t = 0) → t = 1 ∨ t = 2 by decide) _ h
    rw [r.tangent_one X Y x ha ht,
      r.tangent_one X Y (shiftSite3D x a) hb (by rw [time_other r x ha]; exact ht),
      r.tangent_one X Y (shiftSite3D x b) ha (by rw [time_other r x hb]; exact ht),
      r.tangent_one X Y x hb ht,
      mirror_other _ _ ha, mirror_other _ _ hb]

private lemma wire_trace (X Y : Ω) (x : Site3D Λ) {j : Fin 3} (hj : j ≠ r.i)
    (ht : r.time x = 0 ∨ r.time x = 2) :
    tr4 (r.glue X Y) x r.i j = χ (Y (r.mirror (if r.time x = 0 then shiftSite3D x r.i else x),j) *
      (X (if r.time x = 0 then x else shiftSite3D x r.i,j))⁻¹) := by
  have h (z : Site3D Λ) (hz : r.time z = 0 ∨ r.time z = 2) :
      r.glue X Y (z,r.i) = 1 := by
    rw [glue, ite_eq_left (show r.across (z,r.i) from ⟨rfl,hz⟩)]
  unfold tr4
  rw [h x ht, h (shiftSite3D x j) (by rw [time_other r x hj]; exact ht), one_mul, inv_one, mul_one]
  rcases ht with ht | ht
  · have hs : r.time (shiftSite3D x r.i) = 1 := by rw [time_step, ht, zero_add]
    rw [r.tangent_zero X Y x hj (Or.inl ht), r.tangent_one X Y (shiftSite3D x r.i) hj (Or.inl hs),
      ite_eq_left ht, ite_eq_left ht]
  · have hs : r.time (shiftSite3D x r.i) = 3 := by rw [time_step, ht]; decide
    have hn : r.time x ≠ 0 := by rw [ht]; decide
    rw [r.tangent_one X Y x hj (Or.inr ht), r.tangent_zero X Y (shiftSite3D x r.i) hj (Or.inr hs),
      ite_eq_right hn, ite_eq_right hn, ← charPlaq_inv SU2Group su2FundRep (X _ * _),
      mul_inv_rev, inv_inv]

private lemma wire_coord (x : Site3D Λ) (ht : r.time x = 0 ∨ r.time x = 2) :
    r.mirror (if r.time x = 0 then shiftSite3D x r.i else x) =
      if r.time x = 0 then x else shiftSite3D x r.i := by
  rcases ht with ht | ht
  · rw [ite_eq_left ht, ite_eq_left ht]
    funext k
    by_cases hk : k = r.i
    · subst k
      rw [mirror, Function.update_self, time_step]
      exact (show ∀ a b : ℤ₄, a - b = 0 → b + (1 - (a-b+1)) = a by decide) _ _ ht
    · simp [mirror, shiftSite3D, Function.update_of_ne hk]
  · have hn : r.time x ≠ 0 := by rw [ht]; decide
    rw [ite_eq_right hn, ite_eq_right hn]
    funext k
    by_cases hk : k = r.i
    · subst k
      rw [mirror, Function.update_self, shiftSite3D, Function.update_self]
      exact (show ∀ a b : ℤ₄, a - b = 2 → b + (1 - (a-b)) = a+1 by decide) _ _ ht
    · simp [mirror, shiftSite3D, Function.update_of_ne hk]

private lemma inside_trace (X Y : Ω) (x : Site3D Λ) {j : Fin 3} (hj : j ≠ r.i)
    (ht : ¬ (r.time x = 0 ∨ r.time x = 2)) :
    tr4 (r.glue X Y) x r.i j =
      if r.time x = 3 then tr4 X x r.i j else tr4 Y (r.back x) r.i j := by
  have hs : r.time x = 3 ∨ r.time x = 1 :=
    (show ∀ t : ℤ₄, ¬ (t = 0 ∨ t = 2) → t = 3 ∨ t = 1 by decide) _ ht
  rcases hs with h | h
  · have hw (z : Site3D Λ) (hz : r.time z = 3) :
        r.glue X Y (z,r.i) = X (z,r.i) := by
      have ha : r.time z ≠ 0 ∧ r.time z ≠ 2 := by rw [hz]; decide
      rw [glue, ite_eq_right (show ¬ r.across (z,r.i) from fun a ↦ a.2.elim ha.1 ha.2),
        ite_eq_left (show r.westSide (z,r.i) from Or.inl hz)]
    have hs' : r.time (shiftSite3D x r.i) = 0 := by rw [time_step, h]; decide
    rw [ite_eq_left h]
    unfold tr4
    rw [hw x h, r.tangent_zero X Y (shiftSite3D x r.i) hj (Or.inl hs'),
      hw (shiftSite3D x j) (by rw [time_other r x hj]; exact h),
      r.tangent_zero X Y x hj (Or.inr h)]
  · have hw (z : Site3D Λ) (hz : r.time z = 1) :
        r.glue X Y (z,r.i) = (Y (r.back z,r.i))⁻¹ := by
      have ha : r.time z ≠ 0 ∧ r.time z ≠ 2 ∧ r.time z ≠ 3 := by rw [hz]; decide
      simp [glue, across, westSide, rev, ha.1, ha.2.1, ha.2.2]
    have hs' : r.time (shiftSite3D x r.i) = 2 := by rw [time_step, h]; decide
    rw [ite_eq_right (show r.time x ≠ 3 by rw [h]; decide)]
    unfold tr4
    rw [hw x h, r.tangent_one X Y (shiftSite3D x r.i) hj (Or.inr hs'),
      hw (shiftSite3D x j) (by rw [time_other r x hj]; exact h),
      r.tangent_one X Y x hj (Or.inl h), inv_inv, back_other r _ hj, step_back]
    exact tr_reverse _ _ _ _

private abbrev axial (p : Plaquette3D Λ) := p.2.1.1 = r.i ∨ p.2.1.2 = r.i
private abbrev bridge (p : Plaquette3D Λ) := r.axial p ∧ (r.time p.1 = 0 ∨ r.time p.1 = 2)
private abbrev onWest (p : Plaquette3D Λ) :=
  r.time p.1 = 3 ∨ (¬ r.axial p ∧ r.time p.1 = 0)

private def turn (p : Plaquette3D Λ) : Plaquette3D Λ :=
  (if r.axial p then r.back p.1 else r.mirror p.1,p.2)

private lemma turn_twice : Function.Involutive r.turn := by
  intro p
  have ht : r.axial (r.turn p) ↔ r.axial p := Iff.rfl
  change ((if r.axial (r.turn p) then r.back (r.turn p).1 else r.mirror (r.turn p).1),p.2) = p
  by_cases h : r.axial p
  · rw [ite_eq_left (ht.mpr h)]
    simp [turn, h, back_back]
  · rw [ite_eq_right (mt ht.mp h)]
    simp [turn, h, mirror_mirror]

private lemma time_back (x : Site3D Λ) : r.time (r.back x) = -r.time x := by
  rw [back, time_mirror, time_step]
  abel

private lemma turned_west (p : Plaquette3D Λ) :
    r.onWest (r.turn p) ↔ ¬ r.onWest p ∧ ¬ r.bridge p := by
  have ht : r.axial (r.turn p) ↔ r.axial p := Iff.rfl
  unfold onWest bridge
  rw [ht]
  by_cases h : r.axial p
  · have he : (r.turn p).1 = r.back p.1 := ite_eq_left h
    rw [he, time_back]
    simp only [h, not_true_eq_false, false_and, or_false, true_and]
    exact (show ∀ t : ℤ₄, -t = 3 ↔ t ≠ 3 ∧ ¬ (t = 0 ∨ t = 2) by decide) _
  · have he : (r.turn p).1 = r.mirror p.1 := ite_eq_right h
    rw [he, time_mirror]
    simp only [h, not_false_eq_true, true_and, false_and, and_true]
    exact (show ∀ t : ℤ₄, 1-t = 3 ∨ 1-t = 0 ↔ ¬(t = 3 ∨ t = 0) by decide) _

private def otherAxis (p : Plaquette3D Λ) :=
  if p.2.1.1 = r.i then p.2.1.2 else p.2.1.1

private lemma other_ne (p : Plaquette3D Λ) : r.otherAxis p ≠ r.i := by
  unfold otherAxis
  split
  next h => exact fun hh ↦ (ne_of_lt p.2.2) (h.trans hh.symm)
  next h => exact h

private def crossingEdge (p : Plaquette3D Λ) : Link3D Λ :=
  (if r.time p.1 = 0 then p.1 else shiftSite3D p.1 r.i, r.otherAxis p)

private lemma axial_trace (p : Plaquette3D Λ) (h : r.axial p) (X : Ω) :
    sqChar p X = tr4 X p.1 r.i (r.otherAxis p) := by
  change tr4 X p.1 p.2.1.1 p.2.1.2 = _
  unfold otherAxis
  by_cases ha : p.2.1.1 = r.i
  · rw [ite_eq_left ha,ha]
  · rw [ite_eq_right ha,h.resolve_left ha,tr4_rev]

private lemma crossing_formula (p : Plaquette3D Λ) (hp : r.bridge p) (X Y : Ω) :
    sqChar p (r.glue X Y) = χ (Y (r.crossingEdge p) * (X (r.crossingEdge p))⁻¹) := by
  rw [r.axial_trace _ hp.1, r.wire_trace X Y p.1 (r.other_ne p) hp.2, r.wire_coord _ hp.2]
  rfl

private lemma inside_formula (p : Plaquette3D Λ) (hp : ¬ r.bridge p) (X Y : Ω) :
    sqChar p (r.glue X Y) = if r.onWest p then sqChar p X else sqChar (r.turn p) Y := by
  by_cases ha : r.axial p
  · have ht : r.axial (r.turn p) := ha
    have hn : ¬ (r.time p.1 = 0 ∨ r.time p.1 = 2) := fun h ↦ hp ⟨ha,h⟩
    have he : (r.turn p).1 = r.back p.1 := ite_eq_left ha
    rw [r.axial_trace _ ha, inside_trace r X Y _ (r.other_ne p) hn,
      r.axial_trace p ha, r.axial_trace _ ht, he]
    simp only [onWest, ha, not_true_eq_false, false_and, or_false]
    rfl
  · have he : (r.turn p).1 = r.mirror p.1 := ite_eq_right ha
    have hab := not_or.mp ha
    change tr4 (r.glue X Y) p.1 p.2.1.1 p.2.1.2 =
      if r.onWest p then tr4 X p.1 p.2.1.1 p.2.1.2
      else tr4 Y (r.turn p).1 p.2.1.1 p.2.1.2
    rw [r.tangent_trace X Y p.1 hab.1 hab.2, he]
    simp only [onWest, ha, not_false_eq_true, true_and]

private def piece (p : Plaquette3D Λ) (X : Ω) :=
  if r.onWest p then face (sqChar p X) else 1

private def bridgeWeight (J : Plaquette3D Λ → ℝ → ℝ) (p : Plaquette3D Λ) (X Y : Ω) : ℝ :=
  let a := χ (Y (r.crossingEdge p) * (X (r.crossingEdge p))⁻¹)
  if r.bridge p then J p a * face a else 1

private lemma all_factors (J : Plaquette3D Λ → ℝ → ℝ)
    (hoff : ∀ p, ¬ r.bridge p → ∀ a, J p a = 1) (p : Plaquette3D Λ) (X Y : Ω) :
    J p (sqChar p (r.glue X Y)) * face (sqChar p (r.glue X Y)) =
      r.piece p X * r.piece (r.turn p) Y * r.bridgeWeight J p X Y := by
  by_cases hp : r.bridge p
  · have hn : ¬ r.onWest p := by
      have ht : r.time p.1 ≠ 3 :=
        (show ∀ t : ℤ₄, t = 0 ∨ t = 2 → t ≠ 3 by decide) _ hp.2
      exact fun a ↦ a.elim ht (fun h' ↦ h'.1 hp.1)
    have hm : ¬ r.onWest (r.turn p) := fun hw ↦ ((r.turned_west p).mp hw).2 hp
    simp only [r.crossing_formula p hp, piece, ite_eq_right hn, ite_eq_right hm, one_mul,
      bridgeWeight, ite_eq_left hp]
  · have hh : r.onWest (r.turn p) ↔ ¬ r.onWest p :=
      (r.turned_west p).trans ⟨And.left,fun h ↦ ⟨h,hp⟩⟩
    simp only [hoff p hp, one_mul, r.inside_formula p hp, piece, hh,
      bridgeWeight, ite_eq_right hp, mul_one]
    by_cases h : r.onWest p <;> simp [h]

private lemma piece_ct (p : Plaquette3D Λ) : Continuous (r.piece p) := by
  change Continuous (fun X ↦ r.piece p X)
  by_cases h : r.onWest p
  · simp only [piece, ite_eq_left h, face, faceTwelve]
    exact continuous_finsetSum _ fun _ _ ↦
      ((continuous_const.mul (continuous_sqChar p)).pow _).div_const _
  · simp only [piece, ite_eq_right h]
    exact continuous_const

private lemma products_pos (J : Plaquette3D Λ → ℝ → ℝ)
    (hoff : ∀ p, ¬ r.bridge p → ∀ a, J p a = 1)
    (hon : ∀ p, r.bridge p → ∀ e : Link3D Λ,
      Pos fun X Y ↦ J p (χ (Y e * (X e)⁻¹)) * face (χ (Y e * (X e)⁻¹))) :
    Pos (fun X Y ↦ (∏ p, J p (sqChar p (r.glue X Y))) * spatial (r.glue X Y)) := by
  let f := fun X ↦ ∏ p, r.piece p X
  have hf : Continuous f := continuous_finsetProd _ (fun p _ ↦ r.piece_ct p)
  have he : (fun X Y ↦ (∏ p, J p (sqChar p (r.glue X Y))) * spatial (r.glue X Y)) =
      fun X Y ↦ f X * f Y * ∏ p, r.bridgeWeight J p X Y := by
    funext X Y
    change _ * (∏ p, face (sqChar p (r.glue X Y))) = _
    rw [← Finset.prod_mul_distrib]
    simp_rw [r.all_factors J hoff _ X Y, Finset.prod_mul_distrib]
    let e : Plaquette3D Λ ≃ Plaquette3D Λ := ⟨r.turn,r.turn,r.turn_twice,r.turn_twice⟩
    have he' : (∏ p, r.piece (r.turn p) Y) = f Y :=
      Equiv.prod_comp e (fun p ↦ r.piece p Y)
    rw [he']
  rw [he]
  refine (Pos.self hf).mul (Pos.prod _ (r.bridgeWeight J) fun p _ ↦ ?_)
  change Pos (fun X Y ↦ r.bridgeWeight J p X Y)
  by_cases h : r.bridge p
  · simpa only [bridgeWeight, ite_eq_left h] using hon p h (r.crossingEdge p)
  · simpa only [bridgeWeight, ite_eq_right h] using (Pos.const (show (0 : ℝ) ≤ 1 by norm_num))

private def markAt (p₀ p : Plaquette3D Λ) (a : ℝ) : ℝ :=
  if p = p₀ then a - 2 * fundamental else 1

private lemma mark_prod (p₀ : Plaquette3D Λ) (Z : Ω) :
    (∏ p, markAt p₀ p (sqChar p Z)) = sqChar p₀ Z - 2 * fundamental := by
  simp [markAt]

private lemma fold_pos (p₀ : Plaquette3D Λ) (hp₀ : r.bridge p₀) :
    Pos (fun X Y ↦ (sqChar p₀ (r.glue X Y) - 2 * fundamental) * spatial (r.glue X Y)) := by
  have h : ∀ p, ¬ r.bridge p → ∀ a, markAt p₀ p a = 1 := by
    intro p hp a
    exact ite_eq_right (show p ≠ p₀ from fun hh ↦ hp (hh.symm ▸ hp₀))
  have h' := r.products_pos (markAt p₀) h
  simp only [mark_prod] at h'
  apply h'
  intro p _ e
  by_cases hh : p = p₀
  · simpa only [markAt, ite_eq_left hh, insertFace] using inserted_pos e
  · simpa only [markAt, ite_eq_right hh, one_mul] using face_pos e

end Cut

open private spatial_gauge full_pos full_sq from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

/-- Faces allowed on the two parallel cuts. The same face may occur
several times among the extra trace insertions. -/
def crossing (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) : Prop :=
  (p.2.1.1 = i ∨ p.2.1.2 = i) ∧ (p.1 i - c = 0 ∨ p.1 i - c = 2)

def traceWord (L : List (Plaquette3D Λ)) (X : Ω) : ℝ :=
  (L.map (fun p ↦ sqChar p X)).prod

private lemma trace_cons (p : Plaquette3D Λ) (L : List (Plaquette3D Λ)) (X : Ω) :
    traceWord (p :: L) X = sqChar p X * traceWord L X := by simp [traceWord]

private lemma traces_ct (L : List (Plaquette3D Λ)) : Continuous (traceWord L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L h =>
    change Continuous (fun X ↦ traceWord (p :: L) X)
    simp_rw [trace_cons]
    exact (continuous_sqChar p).mul h

private lemma traces_gauge (L : List (Plaquette3D Λ)) (g : Site3D Λ → SU2Group) (X : Ω) :
    traceWord L (gauge3D g X) = traceWord L X := by
  induction L with
  | nil => rfl
  | cons p L h =>
    rw [trace_cons, trace_cons, h]
    unfold sqChar
    rw [plaquetteHolonomy3D_gauge3D, charPlaq_conj SU2Group su2FundRep]

private lemma traces_pos (r : Cut) (L : List (Plaquette3D Λ))
    (h : ∀ p ∈ L, r.bridge p) : Pos fun X Y ↦ traceWord L (r.glue X Y) := by
  induction L with
  | nil => simpa only [traceWord, List.map_nil, List.prod_nil] using
      (Pos.const (show (0 : ℝ) ≤ 1 by norm_num))
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    have ha := ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
    simp_rw [trace_cons, r.crossing_formula p hp]
    have hb := spin_pos 1 (r.crossingEdge p)
    simp only [spinChar_one] at hb
    exact hb.mul ha

set_option maxHeartbeats 1800000 in
-- Apply the reflection to the full product of insertions prior to integration.
/-- Keep arbitrary other traces on the same two cuts. Every repeated
occurrence uses the same gauge and the same spatial field. -/
theorem crossing_insert (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) (L : List (Plaquette3D Λ))
    (hp : crossing i c p) (hL : ∀ q ∈ L, crossing i c q) :
    2 * fundamental * (∫ X, spatial X * traceWord L X ∂μ₃) ≤
      ∫ X, spatial X * traceWord (p :: L) X ∂μ₃ := by
  let r : Cut := ⟨i,c⟩
  let F := fun V ↦ (sqChar p V - 2 * fundamental) * spatial V * traceWord L V
  have hF : Continuous F :=
    (((continuous_sqChar p).sub continuous_const).mul sp_ct.1).mul (traces_ct L)
  have hI (g : Site3D Λ → SU2Group) (X : Ω) : F (gauge3D g X) = F X := by
    unfold F
    rw [traces_gauge, spatial_gauge]
    unfold sqChar
    rw [plaquetteHolonomy3D_gauge3D, charPlaq_conj SU2Group su2FundRep]
  have h : 0 ≤ ∫ V, F V ∂μ₃ := by
    rw [r.glued_integral hF hI]
    exact ((r.fold_pos p hp).mul (traces_pos r L hL)).integral
  have he (X : Ω) : F X =
      spatial X * traceWord (p :: L) X - 2 * fundamental * (spatial X * traceWord L X) := by
    rw [trace_cons]
    unfold F
    ring
  simp_rw [he] at h
  have hi (A : List (Plaquette3D Λ)) :
      Integrable (fun V ↦ spatial V * traceWord A V) μ₃ :=
    cInt μ₃ (sp_ct.1.mul (traces_ct A))
  rw [integral_sub (hi (p :: L)) ((hi L).const_mul _), integral_const_mul] at h
  exact sub_nonneg.mp h

/-- A joint moment bound on the two cuts of this interacting polynomial slice. -/
theorem crossing_moment (i : Fin 3) (c : ℤ₄) (L : List (Plaquette3D Λ))
    (hL : ∀ p ∈ L, crossing i c p) :
    (2 * fundamental) ^ L.length * sliceTotal ≤ ∫ X, spatial X * traceWord L X ∂μ₃ := by
  induction L with
  | nil => simp [traceWord, sliceTotal]
  | cons p L ih =>
    have h : ∀ q ∈ L, crossing i c q := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    rw [List.length_cons, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih h) (by linarith only [fundamental_window.1])).trans
      (crossing_insert i c p L (hL p List.mem_cons_self) h)

/-- The interacting mean dominates the isolated polynomial mean. -/
theorem square_lower (p : Plaquette3D Λ) :
    2 * fundamental * sliceTotal ≤ ∫ X, spatial X * sqChar p X ∂μ₃ := by
  have hp : crossing p.2.1.1 (p.1 p.2.1.1) p := ⟨Or.inl rfl, Or.inl (sub_self _)⟩
  simpa only [traceWord, List.length_singleton, pow_one, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] using
    crossing_moment p.2.1.1 (p.1 p.2.1.1) [p] (by simpa using hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
-- Evaluate all thirteen Taylor contributions to each of the two moments.
theorem isolated_floor : 0.47053 ≤ 2 * fundamental := by
  have h₀ := face_moment endpoint 0
  have h₁ := face_moment endpoint 1
  simp only [spinChar_zero, mul_one] at h₀
  simp only [spinChar_one] at h₁
  rw [fundamental, h₀, h₁]
  norm_num [endpoint, tiltPoly, Finset.sum_range_succ,
    Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, Nat.factorial]


theorem first_lower :
    vacuum * (1.13021 * sliceTotal ^ 2) ≤ firstForm :=
  firstForm_of_squares 0.47053 _ (by norm_num) (by norm_num) fun p ↦
    (mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans (square_lower p)

theorem denominator :
    (vacuum * sliceTotal) ^ 2 * 1.13021 ^ 2 ≤ fullRoot :=
  full_of_first _ (by norm_num) first_lower

end
end Aperanton.WilsonHaarContraction4D.JointTransfer
