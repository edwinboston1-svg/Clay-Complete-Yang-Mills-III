import Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
import Aperanton.PolynomialsOfTheBondsOfAFamilyOfSU2WithABondThroughTheGaugeMembersAtASite4D

/-!
# Reflection at a marked spatial plaquette in the polynomial Wilson integral

The two opposite boundaries of a side-four reflection form a perfect
matching of sites. Fix precisely those time links to the identity and
integrate two independent copies of the other half. The character on
a crossing face is a positive kernel. Its centered insertion has that
property at the isolated plaquette mean, with the index thirteen term
still present. All other spatial faces are kept at the original weight.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open MeasureTheory
open scoped ComplexConjugate
namespace Aperanton.WilsonHaarContraction4D.MarkedSquare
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
    rw [← integral_ofReal]
    simp only [he]
    rw [integral_finsetSum _ fun j _ ↦ (hi j).mul_const _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_mul_const _ _
  have hc (i) : Integrable (fun X ↦ conj (U i X)) μ₃ :=
    (Complex.continuous_conj.comp (hu i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : (∫ X, ∫ Y, K X Y ∂μ₃ ∂μ₃) = ∑ j, Complex.normSq (∫ Y, U j Y ∂μ₃) := by
    apply Complex.ofReal_injective
    rw [← integral_ofReal]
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

def doubleMark (b : ℝ) (k : ℕ) : ℝ :=
  raisedCoeff 2 k - 2 * b * raisedCoeff 1 k + b ^ 2 * raisedCoeff 0 k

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

theorem marked_nonneg (k : ℕ) : 0 ≤ marked k := by
  cases k with
  | zero => exact marked_constant.ge
  | succ k =>
    exact sub_nonneg.mpr (consecutive (show 2 * fundamental ≤ 1 by
      linarith only [fundamental_window.2]) (ballot_zero_succ k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
-- Both signs use the exact same fifteen-term character expansion.
/-- A change of center can destroy the coefficient test already at spin one. -/
theorem sign_at_one :
    0.01820 < doubleMark (2 * fundamental) 1 ∧ doubleMark 0.48 1 < -0.00072 := by
  have hz : ballot 14 1 = 0 := by decide +kernel
  have h₀ := face_moment endpoint 0
  have h₁ := face_moment endpoint 1
  simp only [spinChar_zero, mul_one] at h₀
  simp only [spinChar_one] at h₁
  rw [fundamental, h₀, h₁]
  norm_num [doubleMark, raisedCoeff, coef, endpoint, tiltPoly, Finset.sum_range_succ,
    Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, hz, Nat.factorial]

theorem double_nonneg (k : ℕ) : 0 ≤ doubleMark (2 * fundamental) k := by
  by_cases h : k = 1
  · subst k
    exact le_trans (by norm_num : (0 : ℝ) ≤ 0.01820) sign_at_one.1.le
  have hz : ballot 1 k = 0 := by
    cases k with
    | zero => exact (ballot_succ_zero 0).trans (ballot_zero_succ 0)
    | succ k =>
      apply ballot_eq_zero
      omega
  exact add_nonneg (sub_nonneg.mpr (consecutive
    (show 2 * (2 * fundamental) ≤ 1 by linarith only [fundamental_window.2]) hz))
    (mul_nonneg (sq_nonneg _) (tiltPoly_nonneg 13 k (κ := (endpoint : ℝ)) (by norm_num [endpoint])))

def face (a : ℝ) := faceTwelve ((endpoint : ℝ) * a)
def insertFace (a : ℝ) := (a - 2 * fundamental) * face a

set_option maxHeartbeats 1700000 in
-- Expand one power at a time before exchanging the two sums.
private lemma raised_sum (g : SU2Group) (t n : ℕ) (hn : 13+t ≤ n) :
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

/-- Two reads raise the last Taylor order to fourteen. -/
theorem doubled_sum (b : ℝ) (g : SU2Group) :
    (χ g - b) ^ 2 * face (χ g) =
      ∑ k ∈ Finset.range 15, doubleMark b k * spinChar k g := by
  have hx := raised_sum g 1 15 (by decide)
  have hy := raised_sum g 0 15 (by decide)
  simp only [pow_one] at hx
  simp only [pow_zero, one_mul] at hy
  calc
    _ = χ g ^ 2 * face (χ g) - 2 * b * (χ g * face (χ g)) + b ^ 2 * face (χ g) := by ring
    _ = _ := by
      rw [raised_sum g 2 15 (by decide), hx, hy, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [doubleMark]; ring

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

private lemma twice_pos (e : Link3D Λ) :
    Pos fun X Y ↦ (χ (Y e * (X e)⁻¹) - 2 * fundamental) ^ 2 * face (χ (Y e * (X e)⁻¹)) := by
  simp_rw [doubled_sum]
  exact Pos.sum _ (fun k X Y ↦ doubleMark (2 * fundamental) k * spinChar k (Y e * (X e)⁻¹))
    (fun k _ ↦ (Pos.const (double_nonneg k)).mul (spin_pos _ _))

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
    simp only [mirror, time_other r x hj, shiftSite3D, Function.update_of_ne (Ne.symm hj),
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
  · simp [rev, h, back_back]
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
    simp_rw [e]
    exact (integral_mul_left_eq_self (μ := ν) (fun p ↦ G (p * (B,D))) (A,C)).trans
      (integral_mul_right_eq_self (μ := ν) G (B,D))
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
  · simp only [hoff p hp, one_mul, r.inside_formula p hp, piece, turned_west,
      bridgeWeight, ite_eq_right hp, and_true, not_false_eq_true, mul_one]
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

private lemma pair_pos (p₀ p₁ : Plaquette3D Λ) (hp₀ : r.bridge p₀) (hp₁ : r.bridge p₁) :
    Pos (fun X Y ↦ (sqChar p₀ (r.glue X Y) - 2 * fundamental) *
      (sqChar p₁ (r.glue X Y) - 2 * fundamental) * spatial (r.glue X Y)) := by
  let J := fun p a ↦ markAt p₀ p a * markAt p₁ p a
  have h : ∀ p, ¬ r.bridge p → ∀ a, J p a = 1 := by
    intro p hp a
    have hx : p ≠ p₀ := fun hh ↦ hp (hh.symm ▸ hp₀)
    have hy : p ≠ p₁ := fun hh ↦ hp (hh.symm ▸ hp₁)
    simp [J, markAt, hx, hy]
  have h' := r.products_pos J h
  simp only [J, Finset.prod_mul_distrib, mark_prod] at h'
  apply h'
  intro p _ e
  by_cases hx : p = p₀
  · by_cases hy : p = p₁
    · simpa only [markAt, ite_eq_left hx, ite_eq_left hy, sq] using twice_pos e
    · simpa only [markAt, ite_eq_left hx, ite_eq_right hy, mul_one, insertFace] using inserted_pos e
  · by_cases hy : p = p₁
    · simpa only [markAt, ite_eq_right hx, ite_eq_left hy, one_mul, insertFace] using inserted_pos e
    · simpa only [markAt, ite_eq_right hx, ite_eq_right hy, one_mul] using face_pos e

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
  rw [integral_sub (cInt μ₃ (sp_ct.1.mul (traces_ct _)))
    ((cInt μ₃ (sp_ct.1.mul (traces_ct _))).const_mul _), integral_const_mul] at h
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

open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_integral_square_sub_le_second)
open private expSpatial compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

def sameCut (p q : Plaquette3D Λ) : Prop :=
  ∃ i c, crossing i c p ∧ crossing i c q

private lemma cross_of_incident {p : Plaquette3D Λ} {e : Link3D Λ} (he : e ∈ sqLinks p) :
    crossing e.2 (e.1 e.2) p := by
  have h := ne_of_lt p.2.2
  rcases mem_sqLinks.mp he with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, Or.inl (sub_self _)⟩
  · exact ⟨Or.inr rfl, Or.inl (by simp [shiftSite3D, Function.update_of_ne h.symm])⟩
  · exact ⟨Or.inl rfl, Or.inl (by simp [shiftSite3D, Function.update_of_ne h])⟩
  · exact ⟨Or.inr rfl, Or.inl (sub_self _)⟩

theorem disjoint_if_no_cut {p q : Plaquette3D Λ} (h : ¬ sameCut p q) :
    Disjoint (sqLinks p) (sqLinks q) :=
  Finset.disjoint_left.mpr fun e hp hq ↦ h
    ⟨e.2, e.1 e.2, cross_of_incident hp, cross_of_incident hq⟩

/-- The xy face through the origin and the yz face one step above it
do not lie on a common bond reflection. -/
theorem no_cut_example :
    ¬ sameCut (0, ⟨(0,1), by decide⟩) (shiftSite3D (M := Λ) 0 1, ⟨(1,2), by decide⟩) := by
  rintro ⟨i,c,hp,hq⟩
  have hi : i = 1 := by
    rcases hp.1 with h | h
    · have ha : (1 : Fin 3) = i ∨ (2 : Fin 3) = i := hq.1
      change (0 : Fin 3) = i at h
      subst i
      exact False.elim ((by decide : ¬ ((1 : Fin 3) = 0 ∨ (2 : Fin 3) = 0)) ha)
    · exact h.symm
  subst i
  have h0 : (0 : ℤ₄) - c = 0 ∨ (0 : ℤ₄) - c = 2 := hp.2
  have h1 : (1 : ℤ₄) - c = 0 ∨ (1 : ℤ₄) - c = 2 := by
    simpa [shiftSite3D] using hq.2
  exact (show ∀ z : ℤ₄, 0-z = 0 ∨ 0-z = 2 → ¬ (1-z = 0 ∨ 1-z = 2) by decide) c h0 h1

def meanTrace (p : Plaquette3D Λ) : ℝ := ∫ X, density X * sqChar p X ∂μ₃

private lemma mean_formula (p : Plaquette3D Λ) :
    meanTrace p = (∫ X, spatial X * sqChar p X ∂μ₃) / sliceTotal := by
  simp only [meanTrace, density, div_mul_eq_mul_div, integral_div, sliceTotal]

set_option maxHeartbeats 1800000 in
-- Transfer the upper sign only after adding two to the tested trace.
theorem mean_window (p : Plaquette3D Λ) :
    2 * fundamental ≤ meanTrace p ∧ meanTrace p ≤ 0.635302 := by
  rw [mean_formula]
  unfold sliceTotal
  refine ⟨(le_div_iff₀ common_probability.1).mpr (square_lower p),
    (div_le_iff₀ common_probability.1).mpr ?_⟩
  have he := su2_integral_square_sub_le_second (M := Λ)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (β := (endpoint : ℝ)) (by norm_num [endpoint]) (by norm_num [endpoint])
    p (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one, abs_one, one_mul] at he
  change |∫ V, (sqChar p V - 45345 / 100000) * expSpatial V ∂μ₃| ≤
    18185 / 100000 * ∫ V, expSpatial V ∂μ₃ at he
  have hi := cInt μ₃ ((continuous_sqChar p).mul sp_ct.2)
  simp_rw [sub_mul] at he
  rw [integral_sub hi ((cInt μ₃ sp_ct.2).const_mul _), integral_const_mul] at he
  have hq : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      (fun V ↦ (compare_sp V).2.2)
  have hcmp : (∫ V, spatial V * sqChar p V + 2 * spatial V ∂μ₃) ≤
      1.0000002 * (∫ V, sqChar p V * expSpatial V + 2 * expSpatial V ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono ((cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))).add
      ((cInt μ₃ sp_ct.1).const_mul _)) ((hi.add ((cInt μ₃ sp_ct.2).const_mul _)).const_mul _)
      fun V ↦ ?_
    have ha : |sqChar p V| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D V p)
    have hn : 0 ≤ sqChar p V + 2 := by linarith only [(abs_le.mp ha).1]
    linarith only [mul_le_mul_of_nonneg_left (compare_sp V).2.1 hn]
  rw [integral_add (cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))) ((cInt μ₃ sp_ct.1).const_mul _),
    integral_add hi ((cInt μ₃ sp_ct.2).const_mul _), integral_const_mul, integral_const_mul] at hcmp
  linarith only [hq, (abs_le.mp he).2, hcmp, common_probability.1]

set_option maxHeartbeats 1500000 in
-- Both insertions and all subsequent traces see a single integrated gauge.
theorem pair_with_traces (i : Fin 3) (c : ℤ₄) (p q : Plaquette3D Λ) (L : List (Plaquette3D Λ))
    (hp : crossing i c p) (hq : crossing i c q) (hL : ∀ u ∈ L, crossing i c u) :
    0 ≤ ∫ X, (sqChar p X - 2 * fundamental) * (sqChar q X - 2 * fundamental) *
      spatial X * traceWord L X ∂μ₃ := by
  let r : Cut := ⟨i,c⟩
  let F := fun V ↦ (sqChar p V - 2 * fundamental) * (sqChar q V - 2 * fundamental) *
    spatial V * traceWord L V
  have hF : Continuous F := ((((continuous_sqChar p).sub continuous_const).mul
    ((continuous_sqChar q).sub continuous_const)).mul sp_ct.1).mul (traces_ct L)
  have hI (g : Site3D Λ → SU2Group) (X : Ω) : F (gauge3D g X) = F X := by
    unfold F
    rw [traces_gauge, spatial_gauge]
    simp only [sqChar, plaquetteHolonomy3D_gauge3D, charPlaq_conj SU2Group su2FundRep]
  change 0 ≤ ∫ X, F X ∂μ₃
  rw [r.glued_integral hF hI]
  exact ((r.pair_pos p q hp hq).mul (traces_pos r L hL)).integral

set_option maxHeartbeats 2400000 in
-- The signed difference retains both integrated means under the same density.
theorem covariance_floor (p q : Plaquette3D Λ) (h : sameCut p q) :
    -((meanTrace p - 2 * fundamental) * (meanTrace q - 2 * fundamental)) ≤
      ∫ X, source (sqChar p) X * sqChar q X ∂μ₃ := by
  obtain ⟨i,c,hp,hq⟩ := h
  have ha := pair_with_traces i c p q [] hp hq (by simp)
  have he (X : Ω) : (sqChar p X - 2 * fundamental) * (sqChar q X - 2 * fundamental) *
      spatial X * traceWord [] X =
      sqChar p X * sqChar q X * spatial X - 2 * fundamental * (sqChar p X * spatial X) -
      2 * fundamental * (sqChar q X * spatial X) + (2 * fundamental)^2 * spatial X := by
    simp only [traceWord, List.map_nil, List.prod_nil, mul_one]
    ring
  simp_rw [he] at ha
  have h1 := cInt μ₃ (((continuous_sqChar p).mul (continuous_sqChar q)).mul sp_ct.1)
  have h2 := (cInt μ₃ ((continuous_sqChar p).mul sp_ct.1)).const_mul (2 * fundamental)
  have h3 := (cInt μ₃ ((continuous_sqChar q).mul sp_ct.1)).const_mul (2 * fundamental)
  have h4 := (cInt μ₃ sp_ct.1).const_mul ((2 * fundamental)^2)
  rw [integral_add ((h1.sub h2).sub h3) h4, integral_sub (h1.sub h2) h3,
    integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at ha
  rw [spatial_center _ _ (continuous_sqChar p) (continuous_sqChar q),
    mean_formula, mean_formula]
  simp_rw [mul_comm (spatial _) (sqChar _ _)]
  unfold covariance sliceTotal
  have h0 := common_probability.1
  field_simp
  linarith only [mul_nonneg h0.le ha, ha]

theorem negative_price (p q : Plaquette3D Λ) (h : sameCut p q) :
    -(0.164772 ^ 2) ≤ ∫ X, source (sqChar p) X * sqChar q X ∂μ₃ := by
  refine le_trans (neg_le_neg ?_) (covariance_floor p q h)
  rw [sq]
  exact mul_le_mul (by linarith only [(mean_window p).2, isolated_floor])
    (by linarith only [(mean_window q).2, isolated_floor])
    (sub_nonneg.mpr (mean_window q).1) (by norm_num)

theorem negative_cell (p q : Plaquette3D Λ) (h : sameCut p q)
    (hn : (∫ X, source (sqChar p) X * sqChar q X ∂μ₃) ≤ 0) :
    actualCell (walkPattern (.inl p)) (walkPattern (.inl q)) ≤
      fundamental ^ 8 * 0.164772 ^ 4 := by
  rw [actualCell_walk]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (∫ X, source (sqChar p) X * sqChar q X ∂μ₃)^2 ≤ _
  rw [← neg_sq (∫ X, source (sqChar p) X * sqChar q X ∂μ₃),
    show (0.164772 : ℝ)^4 = (0.164772^2)^2 by ring]
  exact pow_le_pow_left₀ (neg_nonneg.mpr hn) (by linarith only [negative_price p q h]) _

open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.VarianceOfASquareAtTheSecondWindow4D (su2_abs_cov_squares_no_common_link_second)
open private two_copies pair diff from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

private lemma pair_compare (x : Ω × Ω) :
    |pair spatial x - pair expSpatial x| ≤ 0.00000041 * pair spatial x := by
  have hp (V : Ω) := (compare_sp V).1.le
  have he (V : Ω) : 0 ≤ expSpatial V :=
    nonneg_of_mul_nonneg_right ((hp V).trans (compare_sp V).2.1) (by norm_num)
  have h₁ := mul_le_mul (compare_sp x.1).2.1 (compare_sp x.2).2.1
    (hp x.2) ((hp x.1).trans (compare_sp x.1).2.1)
  have h₂ := mul_le_mul (compare_sp x.1).2.2 (compare_sp x.2).2.2
    (he x.2) ((he x.1).trans (compare_sp x.1).2.2)
  have h₃ := mul_nonneg (hp x.1) (hp x.2)
  unfold pair
  exact abs_le.mpr ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₃]⟩

set_option maxHeartbeats 2200000 in
-- Take the absolute value after subtracting the two unnormalized integrals.
private lemma comparison (p q : Plaquette3D Λ) :
    |2 * covariance μ₃ spatial (sqChar p) (sqChar q) -
      2 * covariance μ₃ expSpatial (sqChar p) (sqChar q)| ≤
        (0.00000041 * (4 * 4)) * sliceTotal ^ 2 := by
  let ν := (μ₃).prod μ₃
  have C (f : Ω → ℝ) (hf : Continuous f) : Continuous (pair f) :=
    (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have D (p : Plaquette3D Λ) : Continuous (diff (sqChar p)) :=
    ((continuous_sqChar p).comp continuous_fst).sub ((continuous_sqChar p).comp continuous_snd)
  have h (p : Plaquette3D Λ) (x : Ω × Ω) : |diff (sqChar p) x| ≤ 4 := by
    have hb (X : Ω) : |sqChar p X| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D X p)
    exact (abs_sub _ _).trans (by linarith only [hb x.1, hb x.2])
  let f := fun x ↦ diff (sqChar p) x * diff (sqChar q) x
  have hf : Continuous f := (D p).mul (D q)
  have e : sliceTotal ^ 2 = ∫ x, pair spatial x ∂ν := by
    rw [sliceTotal, sq, ← integral_prod_mul spatial spatial]
    rfl
  rw [← two_copies μ₃ sp_ct.1 (continuous_sqChar p) (continuous_sqChar q),
    ← two_copies μ₃ sp_ct.2 (continuous_sqChar p) (continuous_sqChar q),
    ← integral_sub (cInt ν ((C _ sp_ct.1).mul hf)) (cInt ν ((C _ sp_ct.2).mul hf)), e,
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (cInt ν (((C _ sp_ct.1).mul hf).sub ((C _ sp_ct.2).mul hf)).abs)
    (cInt ν (continuous_const.mul (C _ sp_ct.1))) ?_)
  intro x
  dsimp only
  rw [← sub_mul, abs_mul, abs_mul]
  have ht := (abs_nonneg _).trans (pair_compare x)
  exact (mul_le_mul (pair_compare x)
    (mul_le_mul (h p x) (h q x) (abs_nonneg _) (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ht).trans (by linarith)

private lemma link_mem (p : Plaquette3D Λ) (i : Fin 4) : plaqLinks3D p i ∈ sqLinks p := by
  fin_cases i <;> simp [plaqLinks3D, sqLinks]

set_option maxHeartbeats 1700000 in
-- The disjoint-edge comparison keeps both normalizers and both signs.
/-- The absolute cost for every pair lacking a common cut. This does
not require two-site reflection or a factorization of their joint mean. -/
theorem no_cut_price (p q : Plaquette3D Λ) (h : ¬ sameCut p q) :
    |∫ X, source (sqChar p) X * sqChar q X ∂μ₃| ≤ 0.177326 := by
  have ht (i k : Fin 4) : plaqLinks3D q k ≠ plaqLinks3D p i := by
    intro he
    exact Finset.disjoint_left.mp (disjoint_if_no_cut h) (link_mem p i) (he ▸ link_mem q k)
  have he : |covariance μ₃ expSpatial (sqChar p) (sqChar q)| ≤
      18185 / 100000 * (9751 / 10000) * (∫ V, expSpatial V ∂μ₃) ^ 2 :=
    su2_abs_cov_squares_no_common_link_second (M := Λ)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (β := (endpoint : ℝ)) (by norm_num [endpoint]) (by norm_num [endpoint]) p q ht
  have hq : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * sliceTotal := by
    unfold sliceTotal
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      (fun V ↦ (compare_sp V).2.2)
  have hq0 : 0 ≤ ∫ V, expSpatial V ∂μ₃ :=
    integral_nonneg fun V ↦ nonneg_of_mul_nonneg_right
      ((compare_sp V).1.le.trans (compare_sp V).2.1) (by norm_num)
  have hp := pow_le_pow_left₀ hq0 hq 2
  rw [spatial_center _ _ (continuous_sqChar p) (continuous_sqChar q), abs_div,
    abs_of_nonneg (sq_nonneg _), div_le_iff₀ (pow_pos common_probability.1 2)]
  change |covariance μ₃ spatial (sqChar p) (sqChar q)| ≤ 0.177326 * sliceTotal^2
  obtain ⟨hl,hu⟩ := abs_le.mp (comparison p q)
  exact abs_le.mpr ⟨by linarith only [hl,(abs_le.mp he).1,hp,sq_nonneg sliceTotal],
    by linarith only [hu,(abs_le.mp he).2,hp,sq_nonneg sliceTotal]⟩

theorem no_cut_cell (p q : Plaquette3D Λ) (h : ¬ sameCut p q) :
    actualCell (walkPattern (.inl p)) (walkPattern (.inl q)) ≤
      fundamental ^ 8 * 0.177326 ^ 2 := by
  rw [actualCell_walk]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (no_cut_price p q h) 2

section Savings

open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaquetteHolonomy3D_eq_plaqLinks3D)
open Aperanton.CovarianceOfTwoFarSquares4D (wint_sub_mul_sub abs_wint_le)
open Aperanton.SharpCovarianceOfTwoSquares4D
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.ClassesOfPairsOfSquares4D (farFromSome_of_farSomeC)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam)
open private at_prices price_from_charge from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

local notation "Zₑ" => (∫ V, expSpatial V ∂μ₃)
local notation "Wₑ" => (wilsonP χ (endpoint : ℝ))
local notation "Lnk" => (fun (p : Plaquette3D Λ) I ↦
  condList SU2Group Wₑ (someLinks p I) (sqChar p))

private lemma posE (V : Ω) : 0 ≤ expSpatial V :=
  nonneg_of_mul_nonneg_right ((compare_sp V).1.le.trans (compare_sp V).2.1) (by norm_num)

set_option maxHeartbeats 1600000 in
-- Transfer the mean floor with the positive trace shifted by two.
/-- The two positive partition functions are compared as well as the numerators. -/
theorem exponential_mean_floor (p : Plaquette3D Λ) :
    0.470528 * Zₑ ≤ ∫ V, sqChar p V * expSpatial V ∂μ₃ := by
  have hi := cInt μ₃ ((continuous_sqChar p).mul sp_ct.2)
  have hq : Zₑ ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      fun V ↦ (compare_sp V).2.2
  have hcmp : (∫ V, spatial V * sqChar p V + 2 * spatial V ∂μ₃) ≤
      1.0000002 * (∫ V, sqChar p V * expSpatial V + 2 * expSpatial V ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono ((cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))).add
      ((cInt μ₃ sp_ct.1).const_mul _)) ((hi.add ((cInt μ₃ sp_ct.2).const_mul _)).const_mul _)
      fun V ↦ ?_
    have ha : |sqChar p V| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D V p)
    have hn : 0 ≤ sqChar p V + 2 := by linarith only [(abs_le.mp ha).1]
    linarith only [mul_le_mul_of_nonneg_left (compare_sp V).2.1 hn]
  rw [integral_add (cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))) ((cInt μ₃ sp_ct.1).const_mul _),
    integral_add hi ((cInt μ₃ sp_ct.2).const_mul _), integral_const_mul, integral_const_mul] at hcmp
  have hlo := (mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans
    (square_lower p)
  unfold sliceTotal at hlo
  linarith only [hq, hcmp, hlo, common_probability.1]

set_option maxHeartbeats 1300000 in
-- Deal with both signs separately. r is the half range and d the minimum displacement.
private lemma upper_lower {x y z c r d Q : ℝ} (hQ : 0 ≤ Q) (hd : 0 ≤ d) (hr : d ≤ r)
    (hx : (c+d)*Q ≤ x) (hy : (c+d)*Q ≤ y) (hx' : x ≤ (c+r)*Q) (hy' : y ≤ (c+r)*Q)
    (hplus : z - c*x - c*y + c*c*Q ≤ r^2*Q)
    (hminus : 0 ≤ z - (c+r)*x - (c+r)*y + (c+r)*(c+r)*Q) :
    |Q*z-x*y| ≤ (r^2-d^2)*Q^2 := by
  have hdQ := mul_nonneg hd hQ
  have ht : (c+r)*Q - x ≤ (r-d)*Q := by linarith only [hx]
  have hu : (c+r)*Q - y ≤ (r-d)*Q := by linarith only [hy]
  have hb := mul_le_mul ht hu (sub_nonneg.mpr hy') (mul_nonneg (sub_nonneg.mpr hr) hQ)
  have hm := mul_le_mul (show d*Q ≤ x-c*Q by linarith only [hx])
    (show d*Q ≤ y-c*Q by linarith only [hy]) hdQ
    (show 0 ≤ x-c*Q by linarith only [hx,hdQ])
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hb, mul_nonneg hQ hminus,
      mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hr)) (sq_nonneg Q)]
  · linarith only [hm, mul_le_mul_of_nonneg_left hplus hQ]

set_option maxHeartbeats 2000000 in
-- Center shifts apply after the two conditional expectations.
private lemma exterior_cov {a b : Ω → ℝ} (ha : Continuous a) (hb : Continuous b)
    {c r : ℝ} (hcr : c ≤ 0.470528) (hr : 0.470528 - c ≤ r)
    (ha₀ : ∀ V, |a V - c| ≤ r) (hb₀ : ∀ V, |b V - c| ≤ r)
    (hA : 0.470528 * Zₑ ≤ ∫ V, a V * expSpatial V ∂μ₃)
    (hB : 0.470528 * Zₑ ≤ ∫ V, b V * expSpatial V ∂μ₃) :
    |covariance μ₃ expSpatial a b| ≤ (r^2 - (0.470528-c)^2) * Zₑ ^ 2 := by
  have hQ : 0 ≤ Zₑ := integral_nonneg posE
  have hu {f : Ω → ℝ} (hf : Continuous f) (h : ∀ V, |f V - c| ≤ r) :
      (∫ V, f V * expSpatial V ∂μ₃) ≤ (c+r)*Zₑ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ (hf.mul sp_ct.2)) (cInt μ₃ (continuous_const.mul sp_ct.2))
      fun V ↦ mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (h V)).2]) (posE V)
  unfold covariance
  refine upper_lower hQ (sub_nonneg.mpr hcr) hr (by linarith only [hA]) (by linarith only [hB])
    (hu ha ha₀) (hu hb hb₀) ?_ ?_
  · rw [← wint_sub_mul_sub sp_ct.2 ha hb c c]
    refine (le_abs_self _).trans (abs_wint_le sp_ct.2 posE
      ((ha.sub continuous_const).mul (hb.sub continuous_const)) ?_)
    intro V
    dsimp only
    rw [abs_mul, sq]
    exact mul_le_mul (ha₀ V) (hb₀ V) (abs_nonneg _) ((abs_nonneg _).trans (ha₀ V))
  · rw [← wint_sub_mul_sub sp_ct.2 ha hb (c+r) (c+r)]
    apply integral_nonneg
    intro V
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (by linarith only [(abs_le.mp (ha₀ V)).2])
      (by linarith only [(abs_le.mp (hb₀ V)).2])) (posE V)

set_option maxHeartbeats 2100000 in
-- All replacements range over the original four positions, even on inverted links.
private lemma sharp_range (p q : Plaquette3D Λ) (I J : List (Fin 4))
    (h1 : ∀ i ∈ I, ∀ k, plaqLinks3D q k ≠ plaqLinks3D p i)
    (h2 : ∀ j ∈ J, FarFromSome p I (plaqLinks3D q j))
    {c r : ℝ} (hcr : c ≤ 0.470528) (hr : 0.470528 - c ≤ r)
    (hp : ∀ V, |Lnk p I V - c| ≤ r) (hq : ∀ V, |Lnk q J V - c| ≤ r) :
    |covariance μ₃ expSpatial (sqChar p) (sqChar q)| ≤ (r^2 - (0.470528-c)^2) * Zₑ ^ 2 := by
  let L := someLinks p I
  let R := someLinks q J
  let a := Lnk p I
  let b := Lnk q J
  have hw : ∀ g, Continuous (Wₑ g) := continuous_wilsonP (endpoint : ℝ)
  have hpos : ∀ l V, Wₑ l V > 0 := fun _ _ ↦ Real.exp_pos _
  have ha : Continuous a := continuous_condList SU2Group hw hpos L (continuous_sqChar p)
  have hb : Continuous b := continuous_condList SU2Group hw hpos R (continuous_sqChar q)
  have hL : ∀ e ∈ L, ∀ (V : Ω) (x : SU2Group),
      sqChar q (Function.update V e x) = sqChar q V := by
    intro e hmem V x
    obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp hmem
    unfold sqChar
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (h1 k hk 0), Function.update_of_ne (h1 k hk 1),
      Function.update_of_ne (h1 k hk 2), Function.update_of_ne (h1 k hk 3)]
  have hR : ∀ e ∈ R, ∀ (V : Ω) (x : SU2Group), a (Function.update V e x) = a V := by
    intro e hmem V x
    obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp hmem
    exact condList_some_update_of_far (M := Λ) (fun _ ↦ by norm_num) hpos p I χ (h2 k hk) V x
  have tx := integral_condList SU2Group hw hpos L (continuous_sqChar p)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have ty := integral_condList SU2Group hw hpos R (continuous_sqChar q)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at tx ty
  change (∫ V, sqChar p V * expSpatial V ∂μ₃) = ∫ V, a V * expSpatial V ∂μ₃ at tx
  change (∫ V, sqChar q V * expSpatial V ∂μ₃) = ∫ V, b V * expSpatial V ∂μ₃ at ty
  have hprod : (∫ V, sqChar p V * sqChar q V * expSpatial V ∂μ₃) =
      ∫ V, a V * b V * expSpatial V ∂μ₃ := by
    calc
      _ = ∫ V, a V * sqChar q V * expSpatial V ∂μ₃ :=
        integral_condList SU2Group hw hpos L (continuous_sqChar p) (continuous_sqChar q) hL
      _ = ∫ V, sqChar q V * a V * expSpatial V ∂μ₃ := by simp_rw [mul_comm (a _) (sqChar q _)]
      _ = ∫ V, b V * a V * expSpatial V ∂μ₃ :=
        integral_condList SU2Group hw hpos R (continuous_sqChar q) ha hR
      _ = _ := by simp_rw [mul_comm (b _) (a _)]
  rw [covariance, hprod, tx, ty]
  exact exterior_cov ha hb hcr hr hp hq ((exponential_mean_floor p).trans_eq tx)
    ((exponential_mean_floor q).trans_eq ty)

/-- The same 22 entries and the 131 far entries have sharper prices once
the reflection estimate is available. Both are substitutions in the row. -/
theorem prices_with_means :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.00528788 * (∫ V, spatial V ∂μ₃) ^ 4 := by
  have he : ∀ i, 2 ∣ Λ i := fun _ ↦ by norm_num
  have hM : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hl : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  refine at_prices (t := 0.11321505) (u := 0.03277777) ?_ ?_ (by norm_num)
  · intro p q h
    obtain ⟨hd,_,i,j,hk⟩ := h
    have hs := sharp_range p q (othersOf i) (othersOf j) (fun k _ l ↦ hd k l)
      (fun k h ↦ farFromSome_of_farSomeC (hk k ((mem_othersOf k j).mp h)))
      (c := 41245 / 100000) (r := 34145 / 100000) (by norm_num) (by norm_num)
      (su2_three_links_range_second he hM hl hu p i)
      (su2_three_links_range_second he hM hl hu q j)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · intro p q h
    have hs := sharp_range p q [0,1,2,3] [0,1,2,3] (fun i _ k ↦ ((h k).ne_link i).symm)
      (fun k _ ↦ farFromSome_of_farLink (h k) _)
      (c := 45345 / 100000) (r := 18185 / 100000) (by norm_num) (by norm_num)
      (su2_four_links_range_second he hM hl hu p)
      (su2_four_links_range_second he hM hl hu q)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Savings

theorem firstForm_reflected :
    vacuum * (1.13021 * sliceTotal ^ 2) ≤ firstForm :=
  firstForm_of_squares 0.47053 _ (by norm_num) (by norm_num) fun p ↦
    (mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans (square_lower p)

theorem full_reflected :
    (vacuum * sliceTotal) ^ 2 * 1.13021 ^ 2 ≤ fullRoot :=
  full_of_first _ (by norm_num) firstForm_reflected

theorem walkBlock_reflected : walkBlock ≤ 0.00413965 * fullRoot :=
  price_from_charge prices_with_means 1.13021 _ (by norm_num) (by norm_num) full_reflected

/-- Masking any subset of the four-walk square leaves the exact
complement. The uniform price already includes both sums. -/
theorem paid_split (s : Finset (Pattern × Pattern)) :
    vacuum ^ 2 * sliceTotal ^ 4 *
      ((∑ p ∈ fourSquare ∩ s, actualCell p.1 p.2) +
       (∑ p ∈ fourSquare \ s, actualCell p.1 p.2)) =
      walkBlock * sliceTotal ^ 2 := by
  rw [Finset.sum_inter_add_sum_sdiff, fourSquare_price]

theorem half_with_reflection :
    (taylorTotal endpoint (boxHalf4D 2) - 1.00413965 * fullRoot) * sliceTotal ^ 2 ≤ unpaid := by
  unfold unpaid
  linarith only [signed_full_credit,
    mul_le_mul_of_nonneg_right walkBlock_reflected (sq_nonneg sliceTotal)]

/-- The new sufficient allowance uses exactly the complement of fourSquare. -/
theorem credit_of_reflected_unpaid
    (h : unpaid ≤ 0.003987326129 * fullRoot * sliceTotal ^ 2) : 0 ≤ credit := by
  have hu := half_with_reflection.trans h
  have ht := le_of_mul_le_mul_right hu (pow_pos (show 0 < sliceTotal from common_probability.1) 2)
  have ha : taylorTotal endpoint (boxHalf4D 2) ≤ 1.008126976129 * fullRoot := by
    linarith only [ht]
  have hh := (Aperanton.RaisedWilsonPairs4D.taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  apply endpoint_sign.mp
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow, full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

set_option maxHeartbeats 1400000 in
-- The denominator enters through half_with_reflection for the original two periods.
/-- The complete upper bound in the half-period units. The middle
sum is exact. The last term has its negative sign and appears once. -/
theorem half_forty_reflected :
    (taylorTotal endpoint (boxHalf4D 2) - 1.00413965 * fullRoot) * sliceTotal ^ 2 ≤
      vacuum ^ 2 * sliceTotal ^ 4 *
        (middleCharge 40 + 0.000000000000000001903 * fortyNorm) -
        (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  refine half_with_reflection.trans ?_
  rw [unpaid_split 40 (by norm_num)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl upperCharge_forty_numeric) (by positivity)) le_rfl

/-! ### Local sign probes for the mismatch in the original four-period credit -/

section Odd
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.BondMoveDecimation4D (spatW)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (linkColour linkColour_injective_on_plaquette
  MutuallyFree mutuallyFree_colour_class plaquetteHolonomy3D_eq_plaqLinks3D)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ_val_of_mem)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam card_plaquettes_side_four)
open private integral_mul_sq_le integral_sub_mul_sq from
  Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open private root_ct root_sq image_ct weighted_form spin_sign oneSpin
  assignmentWeight_nn vacuum_pos first_pos trialGain_le block_symm from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

local notation "E" => Link3D Λ
local notation "P₃" => Plaquette3D Λ
local notation "k₀" => (ZMod 2 × ZMod 2)

private def flip (e : E) : Ω := fun d ↦ if d = e then su2NegOne else 1
private def oddPart (e : E) (X : Ω) : ℝ := (spatial X - spatial (flip e * X)) / 2
private def probe (e : E) (X : Ω) : ℝ := oddPart e X / trialRoot X
private def odds (T : Finset E) (X : Ω) : ℝ := ∑ e ∈ T, oddPart e X
private def probeSum (T : Finset E) (X : Ω) : ℝ := ∑ e ∈ T, probe e X

private lemma root_ne (X : Ω) : trialRoot X ≠ 0 :=
  (Real.sqrt_pos.2 (compare_sp X).1).ne'

private lemma ct_odd (e : E) : Continuous (oddPart e) :=
  (sp_ct.1.sub (sp_ct.1.comp (continuous_const.mul continuous_id))).div_const _

private lemma ct_probe (e : E) : Continuous (probe e) :=
  (ct_odd e).div root_ct root_ne

private lemma flip_eq (e : E) (X : Ω) (d : E) (h : d ≠ e) :
    (flip e * X) d = X d := by simp [flip,h]

private lemma off (p : P₃) (e : E) (h : p ∉ starSet e) (X : Ω) :
    sqChar p (flip e * X) = sqChar p X := by
  have hn (i) : plaqLinks3D p i ≠ e := fun hi ↦ h (mem_starSet.mpr ⟨i,hi⟩)
  unfold sqChar
  rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
    flip_eq e X _ (hn 0), flip_eq e X _ (hn 1), flip_eq e X _ (hn 2), flip_eq e X _ (hn 3)]

private lemma flip_price (e : E) (X : Ω) : spatial (flip e * X) ≤ 3001 * spatial X := by
  let f (V : Ω) (p : P₃) := (endpoint : ℝ) * sqChar p V
  have h (V : Ω) (p : P₃) : |f V p| ≤ 1 := by
    have ht : |sqChar p V| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D V p)
    unfold f
    rw [abs_mul]
    exact (mul_le_mul (by norm_num [endpoint] : |(endpoint : ℝ)| ≤ 1/2) ht
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd : (∑ p, f (flip e * X) p) - ∑ p, f X p ≤ 8 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p : P₃, if p ∈ starSet e then (2:ℝ) else 0 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split
        · linarith only [(abs_le.mp (h X p)).1,(abs_le.mp (h (flip e * X) p)).2]
        next hn => simp [f,off p e hn X]
      _ ≤ _ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        have hh : ((starSet e).card : ℝ) ≤ 4 := by exact_mod_cast card_starSet_le e
        linarith only [hh]
  have hE : Real.exp 8 ≤ 3000 := by
    have hx : Real.exp 8 = Real.exp 1 ^ 8 := by
      simpa using Real.exp_nat_mul 1 8
    rw [hx]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8).trans (by norm_num)
  have hm : expSpatial (flip e * X) ≤ 3000 * expSpatial X := by
    change (∏ p, Real.exp (f (flip e * X) p)) ≤ 3000 * ∏ p, Real.exp (f X p)
    rw [← Real.exp_sum, ← Real.exp_sum]
    have hh := (Real.exp_le_exp.mpr hd).trans hE
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hh
    exact hh
  linarith only [hm, (compare_sp (flip e * X)).2.1, (compare_sp X).2.2, (compare_sp X).1]

private lemma flip_commute (e f : E) (h : e ≠ f) (X : Ω) :
    flip e * (flip f * X) = flip f * (flip e * X) := by
  funext d
  by_cases hd : d = e
  · subst d
    simp [flip,h]
  · simp [flip,hd]

/-- The two ratios use the same outer density. Each plaquette cancels
on at least one side of the cross multiplication. -/
private lemma probe_free {T : Finset E} (ht : MutuallyFree T)
    {e f : E} (he : e ∈ T) (hf : f ∈ T) (hn : e ≠ f) (X : Ω) :
    oddPart f (flip e * X) / spatial (flip e * X) = oddPart f X / spatial X := by
  have hm : spatial (flip f * (flip e * X)) * spatial X =
      spatial (flip f * X) * spatial (flip e * X) := by
    unfold spatial
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ starSet e
    · have hq : p ∉ starSet f := by
        intro h
        obtain ⟨i,hi⟩ := mem_starSet.mp hp
        obtain ⟨j,hj⟩ := mem_starSet.mp h
        have hij := ht p i j (hi.symm ▸ he) (hj.symm ▸ hf)
        exact hn (hi.symm.trans ((congrArg (plaqLinks3D p) hij).trans hj))
      rw [off p f hq, off p f hq X, mul_comm]
    · rw [flip_commute f e hn.symm, off p e hp, off p e hp X]
  rw [div_eq_div_iff (compare_sp _).1.ne' (compare_sp _).1.ne']
  unfold oddPart
  linarith only [hm]

private lemma odd_zero (e : E) {g : Ω → ℝ} (h : ∀ X, g (flip e * X) = g X)
    (hc : Continuous g) : (∫ X, oddPart e X * g X ∂μ₃) = 0 := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have hi : (∫ X, spatial (flip e * X) * g X ∂μ₃) = ∫ X, spatial X * g X ∂μ₃ := by
    simpa only [h] using integral_mul_left_eq_self (μ := μ₃) (fun X ↦ spatial X * g X) (flip e)
  simp_rw [oddPart,div_mul_eq_mul_div,sub_mul]
  rw [integral_div,integral_sub (cInt μ₃ (sp_ct.1.mul hc))
    (cInt μ₃ ((sp_ct.1.comp (continuous_const.mul continuous_id)).mul hc)),hi,sub_self,zero_div]

private lemma ortho {T : Finset E} (ht : MutuallyFree T)
    {e f : E} (he : e ∈ T) (hf : f ∈ T) (hn : e ≠ f) :
    (∫ X, probe e X * probe f X ∂μ₃) = 0 := by
  have h (X : Ω) : probe e X * probe f X = oddPart e X * (oddPart f X / spatial X) := by
    rw [probe, probe, div_mul_div_comm, root_sq, mul_div_assoc]
  simp_rw [h]
  exact odd_zero e (probe_free ht he hf hn) ((ct_odd f).div sp_ct.1 fun X ↦ (compare_sp X).1.ne')

private lemma probe_price (e : E) :
    (∫ X, probe e X * probe e X ∂μ₃) ≤ 750 * sliceTotal := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have hi := integral_mul_left_eq_self (μ := μ₃) spatial (flip e)
  have hp : (∫ X, probe e X * probe e X ∂μ₃) ≤
      ∫ X, (spatial X + 2999 * spatial (flip e * X)) / 4 ∂μ₃ := by
    have hf : Continuous (fun X ↦ spatial (flip e * X)) :=
      sp_ct.1.comp (continuous_const.mul continuous_id)
    refine integral_mono (cInt μ₃ ((ct_probe e).mul (ct_probe e)))
      (cInt μ₃ ((sp_ct.1.add (continuous_const.mul hf)).div_const _)) fun X ↦ ?_
    change probe e X * probe e X ≤ _
    rw [probe,div_mul_div_comm,root_sq,div_le_iff₀ (compare_sp X).1]
    unfold oddPart
    linarith only [mul_le_mul_of_nonneg_left (flip_price e X) (compare_sp (flip e * X)).1.le]
  have hf : Continuous (fun X ↦ spatial (flip e * X)) :=
    sp_ct.1.comp (continuous_const.mul continuous_id)
  rw [integral_div,integral_add (cInt μ₃ sp_ct.1) ((cInt μ₃ hf).const_mul _),
    integral_const_mul,hi] at hp
  unfold sliceTotal
  linarith only [hp]

private lemma odds_root (T : Finset E) (X : Ω) :
    trialRoot X * probeSum T X = odds T X := by
  simp only [probeSum, odds, Finset.mul_sum, probe, mul_div_cancel₀ _ (root_ne X)]

private lemma ct_sum (T : Finset E) : Continuous (probeSum T) :=
  continuous_finsetSum _ fun e _ ↦ ct_probe e

private lemma zero_sum (T : Finset E) :
    (∫ X, probeSum T X * trialRoot X ∂μ₃) = 0 := by
  simp_rw [mul_comm (probeSum T _) (trialRoot _), odds_root, odds]
  rw [integral_finsetSum _ fun e _ ↦ cInt μ₃ (ct_odd e)]
  exact Finset.sum_eq_zero fun e _ ↦ by
    simpa only [mul_one] using odd_zero e (g := fun _ ↦ 1) (fun _ ↦ rfl) continuous_const

private lemma norm_sum {T : Finset E} (ht : MutuallyFree T) (hn : T.card ≤ 48) :
    (∫ X, probeSum T X * probeSum T X ∂μ₃) ≤ 36000 * sliceTotal := by
  have he (X) : probeSum T X * probeSum T X = ∑ e ∈ T, probe e X * probeSum T X :=
    (Finset.sum_mul ..).symm
  simp_rw [he]
  rw [integral_finsetSum _ fun e _ ↦ cInt μ₃ ((ct_probe e).mul (ct_sum T))]
  calc
    _ ≤ ∑ _e ∈ T, 750 * sliceTotal := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      simp_rw [probeSum, Finset.mul_sum]
      rw [integral_finsetSum _ fun f _ ↦ cInt μ₃ ((ct_probe e).mul (ct_probe f)),
        Finset.sum_eq_single_of_mem e he (fun f hf hn ↦ ortho ht he hf hn.symm)]
      exact probe_price e
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have h : (T.card : ℝ) ≤ 48 := by exact_mod_cast hn
      linarith only [mul_le_mul_of_nonneg_right h
        (show 0 ≤ sliceTotal from common_probability.1.le)]

private lemma colour_cover :
    ∃ T : Finset E, MutuallyFree T ∧ T.card ≤ 48 ∧
      ∀ p : P₃, ∃ i : Fin 4, plaqLinks3D p i ∈ T := by
  let h : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num
  let S : Finset E := Finset.univ
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.univ : Finset k₀)
    (fun k ↦ (S.filter (fun e ↦ linkColour h e = k)).card) Finset.univ_nonempty
  refine ⟨_, mutuallyFree_colour_class h S k, ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset k₀))
      (fun z hz ↦ hk z hz)
    have he : S.card = ∑ z : k₀, (S.filter (fun e ↦ linkColour h e = z)).card :=
      Finset.card_eq_sum_card_fiberwise fun e _ ↦ Finset.mem_univ (linkColour h e)
    have hs : S.card = 192 := by
      simp [S,Link3D,Site3D,Fintype.card_prod,Fintype.card_fun,ZMod.card]
    rw [← he, hs, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, smul_eq_mul] at hsum
    omega
  · intro p
    have hb := (Fintype.bijective_iff_injective_and_card
      (fun i ↦ linkColour h (plaqLinks3D p i))).mpr
      ⟨linkColour_injective_on_plaquette h p,by simp [Fintype.card_prod,ZMod.card]⟩
    obtain ⟨i,hi⟩ := hb.2 k
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

private lemma flip_block (e : E) (m : Pattern) (X Y : Ω) :
    blockKernel m X (flip e * Y) = (-1:ℝ)^(m e : ℕ) * blockKernel m X Y := by
  rw [block_symm, block_symm m X Y]
  have he : (-1:ℝ)^(m e : ℕ) = ∏ d : E, if d = e then (-1:ℝ)^(m e : ℕ) else 1 := by simp
  rw [he,blockKernel,blockKernel,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  by_cases h : d = e
  · subst d
    simp only [oneSpin, Pi.mul_apply,flip,↓reduceIte,mul_assoc su2NegOne,spin_sign]
    ring
  · simp [h,flip_eq e Y d h]

open private block_slice_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

private lemma odd_read (e : E) (m : Pattern) (Z : Ω) :
    readBlock (oddPart e) m Z =
      ((1 - (-1:ℝ)^(m e : ℕ))/2) * readBlock spatial m Z := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have hc : Continuous (fun X ↦ blockKernel m Z X) :=
    block_slice_ct m Z
  have hf : Continuous (fun X ↦ spatial (flip e * X)) :=
    sp_ct.1.comp (continuous_const.mul continuous_id)
  have hj (Y : Ω) : flip e * (flip e * Y) = Y := by
    funext d
    by_cases hd : d = e
    · simp [flip,hd,← mul_assoc,Aperanton.CentreFluxSU2Sectors4D.su2NegOne_mul_self]
    · simp [flip,hd]
  have hm := integral_mul_left_eq_self (μ := μ₃)
    (fun Y ↦ blockKernel m Z Y * spatial (flip e * Y)) (flip e)
  simp_rw [hj,flip_block, mul_assoc, integral_const_mul] at hm
  simp_rw [readBlock,oddPart, ← mul_div_assoc, mul_sub]
  rw [integral_div,integral_sub (cInt μ₃ (hc.mul sp_ct.1)) (cInt μ₃ (hc.mul hf)),← hm]
  ring

private def hit (T : Finset E) (m : Pattern) : ℝ :=
  ∑ e ∈ T, (1 - (-1:ℝ)^(m e : ℕ))/2

private lemma hit_nn (e : E) (m : Pattern) : 0 ≤ (1 - (-1:ℝ)^(m e : ℕ))/2 := by
  rcases Nat.even_or_odd (m e : ℕ) with h|h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]; norm_num

private lemma odds_read (T : Finset E) (m : Pattern) (Z : Ω) :
    readBlock (odds T) m Z = hit T m * readBlock spatial m Z := by
  change (∫ V, blockKernel m Z V * (∑ e ∈ T, oddPart e V) ∂μ₃) = _
  have hc : Continuous (fun X ↦ blockKernel m Z X) :=
    block_slice_ct m Z
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun e _ ↦ cInt μ₃ (hc.mul (ct_odd e))]
  unfold hit
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ ↦ odd_read e m Z

set_option maxHeartbeats 1600000 in
-- The sign response is a nonnegative multiple of each squared Haar read.
private lemma signal_eq (T : Finset E) :
    (∫ X, probeSum T X * trialImage X ∂μ₃) = vacuum * ∑ m : Pattern,
      assignmentWeight m * (hit T m * ∫ U, readBlock spatial m U ^ 2 ∂μ₃) := by
  unfold trialImage
  rw [weighted_form]
  simp_rw [odds_root,root_sq]
  have hc : Continuous (odds T) := continuous_finsetSum _ fun e _ ↦ ct_odd e
  rw [tested_layer_sum hc sp_ct.1 spatial_gauge]
  simp_rw [odds_read, mul_assoc,integral_const_mul,sq]

private lemma signal_lower {T : Finset E}
    (hT : ∀ p : P₃, ∃ i : Fin 4, plaqLinks3D p i ∈ T) :
    vacuum * (0.13021 * sliceTotal ^ 2) ≤ ∫ X, probeSum T X * trialImage X ∂μ₃ := by
  rw [signal_eq]
  refine mul_le_mul_of_nonneg_left ?_ vacuum_pos.le
  let f := fun m ↦ assignmentWeight m * (hit T m * ∫ U, readBlock spatial m U ^ 2 ∂μ₃)
  have hs : ∑ m ∈ squareTrials, f m ≤ ∑ m, f m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦
      mul_nonneg (assignmentWeight_nn m) (mul_nonneg (Finset.sum_nonneg fun e _ ↦ hit_nn e m)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  refine le_trans ?_ hs
  rw [squareTrials, Finset.sum_map]
  let j := fun p : P₃ ↦ walkPattern (.inl p)
  have hl : (∑ _p : P₃, (0.23526 : ℝ)^4 * (0.47053 * sliceTotal)^2) ≤
      ∑ p : P₃, f (j p) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    obtain ⟨i,hi⟩ := hT p
    have h1 : (j p (plaqLinks3D p i) : ℕ) = 1 :=
      walkJ_val_of_mem (N := 11) (w := Sum.inl p) (link_mem p i)
    have h2 : 1 ≤ hit T (j p) := by
      have h := Finset.single_le_sum (f := fun e ↦ (1 - (-1:ℝ)^(j p e : ℕ))/2)
        (fun e _ ↦ hit_nn e (j p)) hi
      rw [h1] at h
      norm_num at h
      exact h
    have h3 := trialGain_le (j p) (g := spatial) sp_ct.1
    unfold j at h3
    rw [trialGain_walk] at h3
    have h4 := (mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans
      (square_lower p)
    have h5 : 0 ≤ 0.47053 * sliceTotal := mul_nonneg (by norm_num) common_probability.1.le
    unfold f j
    rw [assignmentWeight_walk]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 4)
      ((pow_le_pow_left₀ h5 h4 2).trans (h3.trans
        (le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) h2)))
      (sq_nonneg _) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, card_plaquettes_side_four,nsmul_eq_mul] at hl
  push_cast at hl
  linarith only [hl,sq_nonneg sliceTotal]

set_option maxHeartbeats 2200000 in
-- The test function in L²(Haar) is trialRoot times the centered probe in L²(π).
/-- The original trial is quantitatively different from an eigenfunction.
The signal comes from the 192 spatial plaquettes. Color orthogonality
bounds the total cost of the probes by 36000 times the spatial mass. -/
theorem mismatch_lower :
    0.00000047 * (vacuum * sliceTotal ^ 2)^2 ≤
      sliceTotal * secondForm - firstForm ^ 2 := by
  obtain ⟨T,ht,hn,hp⟩ := colour_cover
  let t := firstForm / sliceTotal
  let g := fun X ↦ trialImage X - t * trialRoot X
  have hg : Continuous g := image_ct.sub (continuous_const.mul root_ct)
  have hz : (∫ X, probeSum T X * g X ∂μ₃) = ∫ X, probeSum T X * trialImage X ∂μ₃ := by
    unfold g
    simp_rw [mul_sub, mul_left_comm (probeSum T _) t]
    rw [integral_sub (cInt μ₃ ((ct_sum T).mul image_ct))
      ((cInt μ₃ ((ct_sum T).mul root_ct)).const_mul _), integral_const_mul,zero_sum,
      mul_zero,sub_zero]
  have hr : (∫ X, trialImage X * trialRoot X ∂μ₃) = firstForm := by
    simp_rw [mul_comm (trialImage _) (trialRoot _)]
    rfl
  have hd : sliceTotal * (∫ X, g X * g X ∂μ₃) = sliceTotal * secondForm - firstForm ^ 2 := by
    unfold g
    rw [integral_sub_mul_sq μ₃ image_ct root_ct, hr]
    simp_rw [root_sq]
    change sliceTotal * (secondForm - 2 * t * firstForm + t * t * sliceTotal) = _
    have hq : 0 < sliceTotal := common_probability.1
    unfold t
    field_simp
    <;> ring
  have hs := integral_mul_sq_le μ₃ (ct_sum T) hg
  rw [hz] at hs
  have hm := (pow_le_pow_left₀ (mul_nonneg vacuum_pos.le
      (mul_nonneg (by norm_num) (sq_nonneg sliceTotal))) (signal_lower hp) 2).trans
    (hs.trans (mul_le_mul_of_nonneg_right (norm_sum ht hn)
      (integral_nonneg fun _ ↦ mul_self_nonneg _)))
  rw [mul_assoc (36000 : ℝ),hd] at hm
  linarith only [hm, sq_nonneg (vacuum * sliceTotal^2)]

/-- Retain the square once with its original positive divisor. -/
theorem mismatch_square :
    (0.00000047 * (vacuum * sliceTotal ^ 2)^2 / firstForm)^2 ≤
      (secondForm * sliceTotal / firstForm - firstForm)^2 := by
  have he : secondForm * sliceTotal / firstForm - firstForm =
      (sliceTotal * secondForm - firstForm ^ 2) / firstForm := by
    have hf := first_pos
    field_simp
    <;> ring
  rw [he]
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) first_pos.le)
    (div_le_div_of_nonneg_right mismatch_lower first_pos.le) 2

theorem credit_of_upper_cells
    (h : vacuum ^ 2 * sliceTotal ^ 4 * (∑ p ∈ unpaidPairs, actualCell p.1 p.2) ≤
      0.003987326129 * fullRoot * sliceTotal ^ 2 +
        (0.00000047 * (vacuum * sliceTotal ^ 2)^2 / firstForm)^2) : 0 ≤ credit := by
  apply credit_of_reflected_unpaid
  rw [unpaid_exact]
  linarith only [h, mismatch_square]

/-! #### Average over the full sign stabilizer of the opposite column -/

open private physical_col physical_ct projected_source_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

section Orbit

private def orbitTurn (b : Bits) : Ω := fun e ↦ if b e then su2NegOne else 1

private def addBit (b c : Bits) : Bits := fun e ↦ xor (b e) (c e)

/-- The exponent counts every occurrence of the positive physical link. -/
def patternSign (m : Pattern) (b : Bits) : ℝ :=
  ∏ e, if b e then (-1:ℝ)^(m e : ℕ) else 1

private lemma turn_add (b c : Bits) : orbitTurn (addBit b c) = orbitTurn b * orbitTurn c := by
  funext e
  simp only [Pi.mul_apply, orbitTurn, addBit]
  cases b e <;> cases c e <;>
    simp [Aperanton.CentreFluxSU2Sectors4D.su2NegOne_mul_self]

private lemma sign_add (m : Pattern) (b c : Bits) :
    patternSign m (addBit b c) = patternSign m b * patternSign m c := by
  unfold patternSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [addBit]
  cases b e <;> cases c e <;> simp [← mul_pow]

private lemma addBit_twice (b c : Bits) : addBit (addBit b c) c = b := by
  funext e
  simp only [addBit]
  cases b e <;> cases c e <;> rfl

private lemma turn_block (m : Pattern) (b : Bits) (Z X : Ω) :
    blockKernel m Z (orbitTurn b * X) = patternSign m b * blockKernel m Z X := by
  rw [block_symm,block_symm m Z X,blockKernel,blockKernel,patternSign,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  unfold oneSpin
  simp only [orbitTurn,Pi.mul_apply]
  cases b e <;> simp [mul_assoc su2NegOne,spin_sign] <;> ring

private lemma turn_physical (m : Pattern) (b : Bits) (Z X : Ω) :
    physicalBlock m Z (orbitTurn b * X) = patternSign m b * physicalBlock m Z X := by
  simp only [physicalBlock,turn_block,integral_const_mul]

/-- Includes all simultaneous flips of an even number of odd labels in n. -/
def fixesColumn (n : Pattern) : Finset Bits :=
  Finset.univ.filter fun b ↦ patternSign n b = 1

private lemma fixes_nonempty (n : Pattern) : (fixesColumn n).Nonempty :=
  ⟨fun _ ↦ false, by simp [fixesColumn,patternSign]⟩

private lemma fixes_sign {n : Pattern} {b : Bits} (hb : b ∈ fixesColumn n) :
    patternSign n b = 1 := (Finset.mem_filter.mp hb).2

private lemma orbit_sum {n : Pattern} {c : Bits} (hc : c ∈ fixesColumn n) (a : Bits → ℝ) :
    (∑ b ∈ fixesColumn n, a (addBit b c)) = ∑ b ∈ fixesColumn n, a b := by
  have hr (b) (hb : b ∈ fixesColumn n) : addBit b c ∈ fixesColumn n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [sign_add, fixes_sign hb, fixes_sign hc, one_mul]⟩
  exact Finset.sum_bij' (fun b _ ↦ addBit b c) (fun b _ ↦ addBit b c) hr hr
    (fun b _ ↦ addBit_twice b c) (fun b _ ↦ addBit_twice b c) (fun _ _ ↦ rfl)

private def orbitMass (n : Pattern) (X : Ω) : ℝ := ∑ b ∈ fixesColumn n, density (orbitTurn b * X)

private lemma mass_pos (n : Pattern) (X : Ω) : 0 < orbitMass n X :=
  Finset.sum_pos (fun _ _ ↦ div_pos (compare_sp _).1 common_probability.1) (fixes_nonempty n)

/-- Signed response under the normalized conditional law of the orbit.
The full product of plaquettes is evaluated at each simultaneous flip. -/
def orbitTilt (m n : Pattern) (X : Ω) : ℝ :=
  (∑ b ∈ fixesColumn n, density (orbitTurn b * X) * patternSign m b) / orbitMass n X

private lemma turn_ct (b : Bits) : Continuous (fun X ↦ density (orbitTurn b * X)) :=
  (show Continuous density from sp_ct.1.div_const _).comp (continuous_const.mul continuous_id)

private lemma tilt_ct (m n : Pattern) : Continuous (orbitTilt m n) :=
  (continuous_finsetSum _ fun b _ ↦ (turn_ct b).mul continuous_const).div
    (continuous_finsetSum _ fun b _ ↦ turn_ct b) fun X ↦ (mass_pos n X).ne'

private lemma orbit_read (m n : Pattern) (Z X : Ω) :
    (∑ b ∈ fixesColumn n, density (orbitTurn b * X) * physicalBlock m Z (orbitTurn b * X)) =
      orbitMass n X * (orbitTilt m n X * physicalBlock m Z X) := by
  simp_rw [turn_physical, ← mul_assoc (density _) (patternSign _ _) _]
  rw [← Finset.sum_mul, orbitTilt, mul_div_cancel₀ _ (mass_pos n X).ne']

private lemma orbit_fixed {n : Pattern} {c : Bits} (hc : c ∈ fixesColumn n)
    (m : Pattern) (Z X : Ω) :
    orbitTilt m n (orbitTurn c * X) * physicalBlock m Z (orbitTurn c * X) =
      orbitTilt m n X * physicalBlock m Z X := by
  have he (g : Ω → ℝ) : (∑ b ∈ fixesColumn n, g (orbitTurn b * (orbitTurn c * X))) =
      ∑ b ∈ fixesColumn n, g (orbitTurn b * X) := by
    simpa only [turn_add, mul_assoc] using orbit_sum hc (fun b ↦ g (orbitTurn b * X))
  have hm : orbitMass n (orbitTurn c * X) = orbitMass n X := he density
  apply mul_left_cancel₀ (mass_pos n X).ne'
  rw [← orbit_read m n Z X, ← hm, ← orbit_read]
  exact he (fun Y ↦ density Y * physicalBlock m Z Y)

private lemma orbit_integrate (n : Pattern) (g : Ω → ℝ) (hg : Continuous g) :
    (∫ X, ∑ b ∈ fixesColumn n, density (orbitTurn b * X) * g (orbitTurn b * X) ∂μ₃) =
      ((fixesColumn n).card : ℝ) * ∫ X, density X * g X ∂μ₃ := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have h (b : Bits) : (∫ X, density (orbitTurn b * X) * g (orbitTurn b * X) ∂μ₃) =
      ∫ X, density X * g X ∂μ₃ := integral_mul_left_eq_self (μ := μ₃) (fun X ↦ density X * g X) _
  rw [integral_finsetSum _ fun b _ ↦ cInt μ₃
    ((turn_ct b).mul (hg.comp (continuous_const.mul continuous_id)))]
  simp only [h,Finset.sum_const,nsmul_eq_mul]

set_option maxHeartbeats 2000000 in
-- Exchange the finite group average with the spatial integral and the projected column.
private lemma orbit_moment (m n : Pattern) (Z : Ω) (g : Ω → ℝ) (hg : Continuous g)
    (hi : ∀ b ∈ fixesColumn n, ∀ X, g (orbitTurn b * X) = g X) :
    (∫ X, density X * (physicalBlock m Z X * g X) ∂μ₃) =
      ∫ X, density X * (orbitTilt m n X * physicalBlock m Z X * g X) ∂μ₃ := by
  have hn : 0 < ((fixesColumn n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (fixes_nonempty n)
  apply mul_left_cancel₀ hn.ne'
  rw [← orbit_integrate n _ ((physical_col m Z).mul hg),
      ← orbit_integrate n _ (((tilt_ct m n).mul (physical_col m Z)).mul hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  calc
    _ = (∑ b ∈ fixesColumn n, density (orbitTurn b * X) *
          physicalBlock m Z (orbitTurn b * X)) * g X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hi b hb, mul_assoc]
    _ = _ := by
      rw [orbit_read,orbitMass,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hi b hb, orbit_fixed hb, mul_assoc]

private lemma cov_mul {x y : Ω → ℝ} (hx : Continuous x) (hy : Continuous y) :
    (∫ X, source x X * y X ∂μ₃) = (∫ X, density X * (x X * y X) ∂μ₃) -
      (∫ X, density X * x X ∂μ₃) * (∫ X, density X * y X ∂μ₃) := by
  have hd : Continuous density := sp_ct.1.div_const _
  let a := ∫ X, density X * x X ∂μ₃
  have h (X) : source x X * y X = density X * (x X * y X) - a * (density X * y X) := by
    unfold source a
    ring
  simp_rw [h]
  rw [integral_sub (cInt μ₃ (hd.mul (hx.mul hy))) ((cInt μ₃ (hd.mul hy)).const_mul a),
    integral_const_mul]

/-- Conditioning the first column on the stabilizer of the second.
No independence of the overlapping stars is needed. -/
theorem covariance_orbit (m n : Pattern) (Z T : Ω) :
    (∫ X, source (physicalBlock m Z) X * physicalBlock n T X ∂μ₃) =
      ∫ X, source (fun Y ↦ orbitTilt m n Y * physicalBlock m Z Y) X *
        physicalBlock n T X ∂μ₃ := by
  have h := orbit_moment m n Z (fun _ ↦ 1) continuous_const (fun _ _ _ ↦ rfl)
  simp only [mul_one] at h
  rw [cov_mul (physical_col m Z) (physical_col n T),
    cov_mul ((tilt_ct m n).mul (physical_col m Z)) (physical_col n T), h,
    orbit_moment m n Z (physicalBlock n T) (physical_col n T)
      (fun b hb X ↦ by rw [turn_physical,fixes_sign hb,one_mul])]

private lemma var_ct (m : Pattern) (u : Ω → ℝ) (hu : Continuous u) :
    Continuous fun Z ↦ sliceVariance (fun X ↦ u X * physicalBlock m Z X) := by
  have hd : Continuous density := sp_ct.1.div_const _
  have hc := (hu.comp (continuous_snd (X := Ω))).mul (physical_ct m)
  exact (continuous_integral_compact μ₃ (fun Z X ↦ density X * (u X * physicalBlock m Z X)^2)
    ((hd.comp continuous_snd).mul (hc.pow 2))).sub
    ((continuous_integral_compact μ₃ (fun Z X ↦ density X * (u X * physicalBlock m Z X))
      ((hd.comp continuous_snd).mul hc)).pow 2)

/-- The subtraction is on the original normalized Wilson law.
The argument u enters only in the first integral. -/
def orbitTrace (m : Pattern) (u : Ω → ℝ) : ℝ :=
  (∫ X, density X * u X ^ 2 * physicalBlock m X X ∂μ₃) -
    ∫ Z, (∫ X, density X * physicalBlock m Z X ∂μ₃)^2 ∂μ₃

set_option maxHeartbeats 2000000 in
-- Three Haar integrations collapse to the diagonal of one projected block.
private lemma diagonal_trace (m : Pattern) (u : Ω → ℝ) (hu : Continuous u)
    (he : ∀ Z, (∫ X, density X * (u X * physicalBlock m Z X) ∂μ₃) =
      ∫ X, density X * physicalBlock m Z X ∂μ₃) :
    (∫ Z, sliceVariance (fun X ↦ u X * physicalBlock m Z X) ∂μ₃) = orbitTrace m u := by
  have hd : Continuous density := sp_ct.1.div_const _
  have hc : Continuous (fun p : Ω × Ω ↦ density p.2 * (u p.2 * physicalBlock m p.1 p.2)^2) :=
    (hd.comp continuous_snd).mul (((hu.comp continuous_snd).mul (physical_ct m)).pow 2)
  have hm := continuous_integral_compact μ₃ (fun Z X ↦ density X * physicalBlock m Z X)
    ((hd.comp continuous_snd).mul (physical_ct m))
  simp only [sliceVariance,he,orbitTrace]
  rw [integral_sub (cInt μ₃ (continuous_integral_compact μ₃ (fun Z X ↦ density X *
    (u X * physicalBlock m Z X)^2) hc)) (cInt μ₃ (hm.pow 2)),
    integral_integral_swap (cInt (μ₃.prod μ₃) hc)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  simp only [mul_pow, ← mul_assoc, integral_const_mul]
  rw [show (∫ Z, physicalBlock m Z X ^ 2 ∂μ₃) = physicalBlock m X X from
    by simpa only [sq] using physical_reproduces m X X]

open private read_inner on_invariant_source from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

/-- The trace of a centered sector uses two independent spatial fields
for the square of its mean. Both are integrated against the normalized
polynomial density. -/
theorem actualTrace_replicas (m : Pattern) :
    actualTrace m = assignmentWeight m *
      ((∫ X, density X * physicalBlock m X X ∂μ₃) -
        ∫ X, density X * (∫ Y, density Y * physicalBlock m X Y ∂μ₃) ∂μ₃) := by
  have hd : Continuous density := sp_ct.1.div_const _
  have hr (X : Ω) : (∫ Y, density Y * physicalBlock m X Y ∂μ₃) =
      readBlock density m X := by
    apply on_invariant_source m X hd
    intro τ V
    unfold density
    rw [spatial_gauge]
  have he : (∫ X, readBlock density m X ^ 2 ∂μ₃) =
      ∫ X, density X * readBlock density m X ∂μ₃ := by
    simpa only [sq,ite_true] using read_inner hd m m
  have ht := diagonal_trace m (fun _ ↦ 1) continuous_const (fun Z ↦ by simp)
  simp only [one_mul,orbitTrace,one_pow,mul_one] at ht
  unfold actualTrace
  rw [ht]
  simp_rw [hr,he]

theorem pair_trace (S T : Finset Pattern) :
    pairAmount S T ≤ (∑ m ∈ S, actualTrace m) * (∑ n ∈ T, actualTrace n) := by
  rw [pairAmount,Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ ↦ actualCell_bound m n

/-- Exact trace price for one ordered entry. Its transpose can use a different
stabilizer. The two powers of the normalizer inside each covariance have
already been included through density. -/
def orbitBill (m n : Pattern) : ℝ :=
  assignmentWeight m * assignmentWeight n * (orbitTrace m (orbitTilt m n) *
    orbitTrace n (fun _ ↦ 1))

set_option maxHeartbeats 3000000 in
-- Apply weighted Cauchy before integrating the two independent feature arguments.
theorem actualCell_orbit (m n : Pattern) : actualCell m n ≤ orbitBill m n := by
  have hm (Z) := (tilt_ct m n).mul (physical_col m Z)
  have hn : Continuous (fun T ↦ sliceVariance (physicalBlock n T)) := by
    simpa only [one_mul] using var_ct n (fun _ ↦ 1) continuous_const
  have he (Z) := orbit_moment m n Z (fun _ ↦ 1) continuous_const (fun _ _ _ ↦ rfl)
  simp only [mul_one] at he
  have ha := diagonal_trace m _ (tilt_ct m n) (fun Z ↦ (he Z).symm)
  have hb := diagonal_trace n (fun _ ↦ 1) continuous_const (fun Z ↦ by simp)
  simp only [one_mul] at hb
  unfold actualCell orbitBill
  rw [← ha,← hb, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (assignmentWeight_nn m) (assignmentWeight_nn n))
  have hc : Continuous fun p : Ω × Ω ↦ ∫ X, source (physicalBlock m p.1) X *
      physicalBlock n p.2 X ∂μ₃ := by
    apply continuous_integral_compact μ₃ (fun p : Ω × Ω ↦ fun X ↦ source (physicalBlock m p.1) X *
      physicalBlock n p.2 X)
    exact ((projected_source_ct m).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      ((physical_ct n).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  refine integral_mono (cInt μ₃ (continuous_integral_compact μ₃ (fun Z T ↦
    (∫ X, source (physicalBlock m Z) X * physicalBlock n T X ∂μ₃)^2) (hc.pow 2)))
    ((cInt μ₃ (var_ct m _ (tilt_ct m n))).mul_const _) fun Z ↦ ?_
  have hi : Continuous fun T ↦ ∫ X, source (physicalBlock m Z) X *
      physicalBlock n T X ∂μ₃ := hc.comp (continuous_const.prodMk continuous_id)
  rw [← integral_const_mul]
  refine integral_mono (cInt μ₃ (hi.pow 2)) ((cInt μ₃ hn).const_mul _) fun T ↦ ?_
  rw [covariance_orbit]
  exact signed_spatial_cauchy (hm Z) (physical_col n T)

theorem orbit_price_on (S : Finset (Pattern × Pattern)) :
    ∑ p ∈ S, actualCell p.1 p.2 ≤
      ∑ p ∈ S, min (orbitBill p.1 p.2) (orbitBill p.2 p.1) := by
  refine Finset.sum_le_sum fun p _ ↦ le_min (actualCell_orbit _ _) ?_
  rw [actualCell_comm]
  exact actualCell_orbit _ _

end Orbit

section Sector

open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_sum_left cenForm_const_mul_left cenForm_comm
    cenForm_add_const_mul_self cenForm_self_nonneg cenForm_self_le dblInt
    wint rowMean wint_sq_le continuous_rowMean)
open private sq_le_mul_of_forall_nonneg from
  Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open private cell_price from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

/-- The weights are in the kernels, before forming the inner product. -/
def kernelPart (S : Finset Pattern) (X Y : Ω) : ℝ :=
  ∑ m ∈ S, assignmentWeight m * physicalBlock m X Y

private lemma part_ct (S : Finset Pattern) :
    Continuous (fun p : Ω × Ω ↦ kernelPart S p.1 p.2) :=
  continuous_finsetSum _ fun m _ ↦ continuous_const.mul (physical_ct m)

private lemma part_symm (S : Finset Pattern) (X Y : Ω) :
    kernelPart S X Y = kernelPart S Y X :=
  Finset.sum_congr rfl fun m _ ↦ congrArg (fun y ↦ assignmentWeight m * y)
    (physical_symmetric m X Y)

set_option maxHeartbeats 1800000 in
-- Distribute both finite kernel sums through the four-field centered form.
theorem pair_kernel (S T : Finset Pattern) :
    cenForm μ₃ spatial (kernelPart S) (kernelPart T) =
      sliceTotal ^ 4 * pairAmount S T := by
  let k (m : Pattern) (X Y : Ω) := assignmentWeight m * physicalBlock m X Y
  have hk (m) : Continuous fun p : Ω × Ω ↦ k m p.1 p.2 :=
    continuous_const.mul (physical_ct m)
  rw [show kernelPart S = fun X Y ↦ ∑ m ∈ S, k m X Y from rfl,
    cenForm_sum_left μ₃ sp_ct.1 S k hk _ (part_ct T),pairAmount,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cenForm_comm, show kernelPart T = fun X Y ↦ ∑ n ∈ T, k n X Y from rfl,
    cenForm_sum_left μ₃ sp_ct.1 T k hk _ (hk m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold k
  rw [cenForm_const_mul_left,cenForm_comm,cenForm_const_mul_left,← cell_price]
  ring

/-- Principal price without projecting out the mean. This upper bound is
used only on a square, never as a comparison between individual entries. -/
theorem pair_square_raw (S : Finset Pattern) :
    sliceTotal ^ 2 * pairAmount S S ≤
      dblInt μ₃ spatial (fun X Y ↦ kernelPart S X Y * kernelPart S X Y) := by
  have h := cenForm_self_le μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le) _ (part_ct S)
  rw [pair_kernel] at h
  refine le_of_mul_le_mul_left ?_ (pow_pos (show 0 < sliceTotal from common_probability.1) 2)
  rw [← mul_assoc,← pow_add]
  exact h

/-- Same bound for arbitrary sets of physical assignments, including
repeated labels, neutral parity and any common external sign sector. -/
theorem pair_mixed_sq (S T : Finset Pattern) :
    pairAmount S T ^ 2 ≤ pairAmount S S * pairAmount T T := by
  apply sq_le_mul_of_forall_nonneg
  intro a
  have h := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
    (fun X Y ↦ kernelPart S X Y + a * kernelPart T X Y)
    ((part_ct S).add (continuous_const.mul (part_ct T)))
    (fun X Y ↦ by rw [part_symm S X Y,part_symm T X Y])
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (part_ct S) (part_ct T),
    pair_kernel,pair_kernel,pair_kernel] at h
  apply nonneg_of_mul_nonneg_right _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  linarith only [h]

/-- Exactly three rectangles. Their selected corner is absent. -/
def unpaidCorner (S T : Finset Pattern) : Finset (Pattern × Pattern) :=
  ((S ×ˢ T) ∪ (T ×ˢ S)) ∪ (T ×ˢ T)

private lemma corner_sum (S T : Finset Pattern) (hd : Disjoint S T) :
    ∑ p ∈ unpaidCorner S T, actualCell p.1 p.2 =
      2 * pairAmount S T + pairAmount T T := by
  have h₁ : Disjoint (S ×ˢ T) (T ×ˢ S) := by
    refine Finset.disjoint_left.mpr fun p hs ht ↦ ?_
    exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hs).1 (Finset.mem_product.mp ht).1
  have h₂ : Disjoint ((S ×ˢ T) ∪ (T ×ˢ S)) (T ×ˢ T) := by
    refine Finset.disjoint_left.mpr fun p hs ht ↦ ?_
    rcases Finset.mem_union.mp hs with ha|ha
    · exact Finset.disjoint_left.mp hd (Finset.mem_product.mp ha).1 (Finset.mem_product.mp ht).1
    · exact Finset.disjoint_left.mp hd (Finset.mem_product.mp ha).2 (Finset.mem_product.mp ht).2
  rw [unpaidCorner,Finset.sum_union h₂,Finset.sum_union h₁,Finset.sum_product,
    Finset.sum_product,Finset.sum_product]
  change pairAmount S T + pairAmount T S + pairAmount T T = _
  rw [pair_swap T S,two_mul]

theorem corner_price (S T : Finset Pattern) (hd : Disjoint S T) :
    ∑ p ∈ unpaidCorner S T, actualCell p.1 p.2 ≤
      2 * Real.sqrt (pairAmount S S * pairAmount T T) + pairAmount T T := by
  rw [corner_sum S T hd]
  have h := (le_abs_self _).trans
    ((Real.sqrt_sq_eq_abs (pairAmount S T)).symm.le.trans (Real.sqrt_le_sqrt (pair_mixed_sq S T)))
  linarith only [h]

/-- Substitute the grouped price only after removing those entries from
the residual in both orders. In particular T can include every pattern
outside fourList with one specified parity character. -/
theorem unpaid_off_corner (S T : Finset Pattern) (hs : S ⊆ fourList)
    (ht : Disjoint fourList T) :
    ∑ p ∈ unpaidPairs, actualCell p.1 p.2 =
      2 * pairAmount S T + pairAmount T T +
      ∑ p ∈ unpaidPairs \ unpaidCorner S T, actualCell p.1 p.2 := by
  have h : unpaidCorner S T ⊆ unpaidPairs := by
    rintro ⟨m,n⟩ hp
    rw [mem_unpaidPairs]
    simp only [unpaidCorner,Finset.mem_union,Finset.mem_product] at hp
    rcases hp with (h|h)|h
    · exact Or.inr fun hn ↦ Finset.disjoint_left.mp ht hn h.2
    · exact Or.inl fun hm ↦ Finset.disjoint_left.mp ht hm h.1
    · exact Or.inl fun hm ↦ Finset.disjoint_left.mp ht hm h.1
  rw [← corner_sum S T (Disjoint.mono_left hs ht),add_comm,Finset.sum_sdiff h]

/-- No denominator floor is used as an upper price. This estimate
comes from the actual upper bound on the squared covariances. -/
theorem selected_upper {S : Finset Pattern} (hs : S ⊆ fourList) :
    pairAmount S S ≤ 0.00528788 := by
  have hp : S ×ˢ S ⊆ fourSquare := by
    intro p h
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
    exact Finset.mem_product.mpr ⟨hs h1,hs h2⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : Pattern × Pattern ↦ actualCell p.1 p.2) hp
    (fun p _ _ ↦ actualCell_nonneg _ _)
  rw [Finset.sum_product] at h
  refine h.trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos vacuum_pos 2)
    (pow_pos (show 0 < sliceTotal from common_probability.1) 4))
  rw [fourSquare_price,walkBlock,div_mul_cancel₀ _ (pow_ne_zero 2 common_probability.1.ne')]
  refine (mul_le_mul_of_nonneg_left prices_with_means (sq_nonneg vacuum)).trans ?_
  unfold sliceTotal
  exact le_of_eq (by ring)

/-- The largest choice of the two sets removes the entire complement.
There is no omitted off-sector rectangle. -/
theorem outside_all :
    unpaidCorner fourList fourListᶜ = unpaidPairs := by
  ext ⟨m,n⟩
  rw [mem_unpaidPairs]
  simp only [unpaidCorner,Finset.mem_union,Finset.mem_product,Finset.mem_compl]
  tauto

/-- One sufficient numerical test in the original units. It needs
an upper price for the complete square outside the selected list. -/
theorem credit_of_outside_square (ht : pairAmount fourListᶜ fourListᶜ ≤ 0.000850907) :
    0 ≤ credit := by
  have hs := selected_upper (S := fourList) (fun _ h ↦ h)
  have hnt : 0 ≤ pairAmount fourListᶜ fourListᶜ :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ actualCell_nonneg m n
  have hu : Real.sqrt (pairAmount fourList fourList * pairAmount fourListᶜ fourListᶜ)
      ≤ 0.00212120111 :=
    (Real.sqrt_le_sqrt (mul_le_mul hs ht hnt (by norm_num))).trans
      ((Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩))
  have hp : (∑ p ∈ unpaidPairs, actualCell p.1 p.2) ≤ 0.003987326129 * 1.13021^2 := by
    rw [← outside_all]
    refine (corner_price _ _ disjoint_compl_right).trans ?_
    linarith only [ht,hu]
  apply credit_of_reflected_unpaid
  rw [unpaid_exact]
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg vacuum)
    (show 0 ≤ sliceTotal ^ 4 by positivity))
  refine (sub_le_self _ (sq_nonneg _)).trans (h.trans ?_)
  calc
    _ = 0.003987326129 * ((vacuum * sliceTotal) ^ 2 * 1.13021 ^ 2) * sliceTotal ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left full_reflected (by norm_num)) (sq_nonneg _)

/-- Two incident replicas meet at X. Both share the very same value of
the first kernel argument. The two remaining variables are integrated
independently with their own spatial weights. -/
def threeFields (S T : Finset Pattern) : ℝ :=
  ∫ X, spatial X * (∫ Y, spatial Y * (∫ Z,
    spatial Z * (kernelPart S X Y * kernelPart T X Z) ∂μ₃) ∂μ₃) ∂μ₃

theorem threeFields_column (S T : Finset Pattern) :
    threeFields S T = ∫ X, spatial X * (∫ Y, spatial Y * (∫ Z,
      spatial Z * (kernelPart S Y X * kernelPart T Z X) ∂μ₃) ∂μ₃) ∂μ₃ := by
  unfold threeFields
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  simp_rw [part_symm S X,part_symm T X]

private lemma threeFields_eq (S T : Finset Pattern) :
    threeFields S T = wint μ₃ spatial
      (fun X ↦ rowMean μ₃ spatial (kernelPart S) X * rowMean μ₃ spatial (kernelPart T) X) := by
  have he (X Y Z : Ω) : spatial Z * (kernelPart S X Y * kernelPart T X Z) =
      kernelPart S X Y * (kernelPart T X Z * spatial Z) := by ring
  have hf (X Y : Ω) : spatial Y * (kernelPart S X Y * rowMean μ₃ spatial (kernelPart T) X) =
      kernelPart S X Y * spatial Y * rowMean μ₃ spatial (kernelPart T) X := by ring
  unfold threeFields
  have hk (X Y : Ω) :
      (∫ Z, spatial Z * (kernelPart S X Y * kernelPart T X Z) ∂μ₃) =
        kernelPart S X Y * rowMean μ₃ spatial (kernelPart T) X := by
    simp_rw [he,integral_const_mul]
    rfl
  simp_rw [hk,hf,integral_mul_const]
  rfl

/-- Exact replica formula also for two different lists. No variance
of a single row is substituted for the two-field expression. -/
theorem pair_replicas (S T : Finset Pattern) :
    let A := fun U ↦ dblInt μ₃ spatial (kernelPart U)
    let B := dblInt μ₃ spatial (fun X Y ↦ kernelPart S X Y * kernelPart T X Y)
    sliceTotal ^ 4 * pairAmount S T =
      sliceTotal ^ 2 * B - 2 * sliceTotal * threeFields S T + A S * A T := by
  have ha (U : Finset Pattern) : wint μ₃ spatial (rowMean μ₃ spatial (kernelPart U)) =
      dblInt μ₃ spatial (kernelPart U) := by
    unfold wint rowMean dblInt
    simp_rw [mul_comm (kernelPart U _ _) (spatial _)]
  dsimp only
  rw [← pair_kernel,cenForm,threeFields_eq,ha,ha]

/-- The variance of the two-field variable includes two copies of
the variance of the one-field row mean. The two Haar integrations
here use exactly the same spatial weight. -/
theorem pair_square_variance (S : Finset Pattern) :
    let K := kernelPart S
    let a := rowMean μ₃ spatial K
    let A := wint μ₃ spatial a
    let B := dblInt μ₃ spatial (fun X Y ↦ K X Y * K X Y)
    let R := wint μ₃ spatial (fun X ↦ a X * a X)
    sliceTotal ^ 4 * pairAmount S S + 2 * (sliceTotal * R - A ^ 2) =
        sliceTotal ^ 2 * B - A ^ 2 ∧ 0 ≤ sliceTotal * R - A ^ 2 := by
  dsimp only
  constructor
  · rw [← pair_kernel,cenForm]
    unfold sliceTotal
    ring
  · exact sub_nonneg.mpr (wint_sq_le μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
      (continuous_rowMean μ₃ sp_ct.1 _ (part_ct S)))

theorem outside_variance_test
    (h : sliceTotal ^ 2 * dblInt μ₃ spatial
          (fun X Y ↦ kernelPart fourListᶜ X Y * kernelPart fourListᶜ X Y) -
        wint μ₃ spatial (rowMean μ₃ spatial (kernelPart fourListᶜ)) ^ 2 ≤
        sliceTotal ^ 4 * 0.000850907) : 0 ≤ credit := by
  apply credit_of_outside_square
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  have hp := pair_square_variance fourListᶜ
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.2)).trans
    (hp.1.le.trans h)

open private read_physical from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (cenForm_add_left)

/-- The three cut signs use the full label, before its reduction modulo two. -/
def winding (m : Pattern) (i : Fin 3) : Fin 2 := ⟨cutCount i m % 2, Nat.mod_lt _ (by decide)⟩

theorem zero_of_winding {m n : Pattern} (hd : winding m ≠ winding n) :
    actualCell m n = 0 := by
  have he : ∃ i, Odd (cutCount i m + cutCount i n) := by
    by_contra hh
    apply hd
    funext i
    apply Fin.ext
    change cutCount i m % 2 = cutCount i n % 2
    have h := Nat.not_odd_iff_even.mp (fun ho ↦ hh ⟨i,ho⟩ :
      ¬ Odd (cutCount i m + cutCount i n))
    obtain ⟨k,hk⟩ := h
    omega
  obtain ⟨i,ho⟩ := he
  have hz (Z T : Ω) : (∫ X, source (physicalBlock m Z) X * physicalBlock n T X ∂μ₃) = 0 := by
    simpa only [read_physical] using
      unequal_cut_centered i m n (physicalBlock m Z) (physicalBlock n T) ho
  unfold actualCell
  simp_rw [hz]
  simp

/-- Exact decomposition before pricing. The all-even sector is included. -/
theorem pair_by_winding (S T : Finset Pattern) :
    pairAmount S T = ∑ w : Fin 3 → Fin 2,
      pairAmount (S.filter fun m ↦ winding m = w) (T.filter fun n ↦ winding n = w) := by
  unfold pairAmount
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
    (g := winding) (fun _ _ ↦ Finset.mem_univ _) (fun m ↦ ∑ n ∈ T, actualCell m n)]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hh ↦ zero_of_winding ?_
  exact fun he ↦ hh (Finset.mem_filter.mpr ⟨hn, he.symm.trans (Finset.mem_filter.mp hm).2⟩)

set_option maxHeartbeats 2400000 in
-- The shifted Cauchy estimate expands four rectangles and their common normalization.
/-- Compare the eight kernel to a linear combination of six and four.
The estimate applies also to the three sublists within a fixed winding. -/
theorem shifted_mixed (F G X : Finset Pattern) (l z : ℝ) (hl : 0 < l) :
    2 * pairAmount G X ≤ l * pairAmount G G + l * z^2 * pairAmount F F -
      2*l*z * pairAmount F G + 2*z * pairAmount F X + pairAmount X X / l := by
  let k := fun U V ↦ kernelPart G U V + (-z) * kernelPart F U V
  have hk : Continuous (fun p : Ω × Ω ↦ k p.1 p.2) :=
    (part_ct G).add (continuous_const.mul (part_ct F))
  have hs (U V) : k U V = k V U := by
    unfold k
    rw [part_symm G U V,part_symm F U V]
  have hu := cenForm_self_nonneg μ₃ sp_ct.1 (fun Y ↦ (compare_sp Y).1.le)
    (fun A B ↦ k A B + (-1/l) * kernelPart X A B)
    (hk.add (continuous_const.mul (part_ct X))) (fun A B ↦ by rw [hs A B,part_symm X A B])
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 k _ hk (part_ct X)] at hu
  unfold k at hu
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (part_ct G) (part_ct F),
    cenForm_add_left μ₃ sp_ct.1 _ _ _ (part_ct G) (continuous_const.mul (part_ct F)) (part_ct X),
    cenForm_const_mul_left] at hu
  simp only [pair_kernel] at hu
  rw [pair_swap G F] at hu
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  rw [← sub_nonneg]
  have h := mul_nonneg hl.le hu
  convert h using 1
  <;> field_simp
  <;> ring

end Sector

end Odd

/-! ### Aggregate reflection on the two halves -/

def west (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) : Prop :=
  (Cut.mk i c).onWest p

def oppositeFace (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) :=
  (Cut.mk i c).turn p

theorem opposite_twice (i : Fin 3) (c : ℤ₄) : Function.Involutive (oppositeFace i c) :=
  (Cut.mk i c).turn_twice

private def layerTest {I : Type} [Fintype I] (p : I → Plaquette3D Λ) (b : ℝ) (X : Ω) :=
  ∑ a, (sqChar (p a) X - b)

private lemma layer_ct {I : Type} [Fintype I] (p : I → Plaquette3D Λ) (b : ℝ) :
    Continuous (layerTest p b) :=
  continuous_finsetSum _ fun _ _ ↦ (continuous_sqChar _).sub continuous_const

private lemma layer_gauge {I : Type} [Fintype I] (p : I → Plaquette3D Λ) (b : ℝ)
    (g : Site3D Λ → SU2Group) (X : Ω) :
    layerTest p b (gauge3D g X) = layerTest p b X := by
  simp only [layerTest,sqChar,plaquetteHolonomy3D_gauge3D,charPlaq_conj SU2Group su2FundRep]

set_option maxHeartbeats 1700000 in
-- Apply the reflection change of variables to a signed sum with arbitrary finite index.
/-- A signed aggregate, with matching labels reflected across both seams.
Individual off-diagonal entries can have either sign. -/
theorem slab_test {I : Type} [Fintype I] (i : Fin 3) (c : ℤ₄) (p : I → Plaquette3D Λ)
    (hp : ∀ a, west i c (p a)) (b : ℝ) :
    0 ≤ ∫ X, spatial X * ((∑ a, (sqChar (p a) X - b)) *
      ∑ a, (sqChar (oppositeFace i c (p a)) X - b)) ∂μ₃ := by
  let r : Cut := ⟨i,c⟩
  let q := fun a ↦ r.turn (p a)
  let F := fun X ↦ spatial X * (layerTest p b X * layerTest q b X)
  have hc : Continuous F := sp_ct.1.mul ((layer_ct p b).mul (layer_ct q b))
  have hg (g : Site3D Λ → SU2Group) (X : Ω) : F (gauge3D g X) = F X := by
    simp only [F,layer_gauge,spatial_gauge]
  have hi (a : I) : r.onWest (p a) ∧ ¬ r.bridge (p a) ∧
      ¬ r.onWest (q a) ∧ ¬ r.bridge (q a) := by
    have h₁ : r.onWest (p a) := hp a
    have h₂ : r.onWest (r.turn (q a)) :=
      by rw [show r.turn (q a) = p a from r.turn_twice _]; exact h₁
    have h₃ := (r.turned_west _).mp h₂
    refine ⟨h₁,?_,h₃⟩
    rcases h₁ with h | h
    · intro hb
      have ht := hb.2
      rw [h] at ht
      exact (by decide : ¬ ((3:ℤ₄) = 0 ∨ (3:ℤ₄) = 2)) ht
    · exact fun hb ↦ h.1 hb.1
  have hl (X Y : Ω) : layerTest p b (r.glue X Y) = layerTest p b X := by
    unfold layerTest
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [r.inside_formula _ (hi a).2.1,ite_eq_left (hi a).1]
  have hr (X Y : Ω) : layerTest q b (r.glue X Y) = layerTest p b Y := by
    unfold layerTest
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [r.inside_formula _ (hi a).2.2.2,ite_eq_right (hi a).2.2.1,
      show r.turn (q a) = p a from r.turn_twice _]
  have hS : Pos fun X Y ↦ spatial (r.glue X Y) := by
    have h := r.products_pos (fun _ _ ↦ 1) (by intros; rfl)
      (fun _ _ e ↦ by simpa only [one_mul] using face_pos e)
    simpa only [Finset.prod_const_one,one_mul] using h
  change 0 ≤ ∫ X, F X ∂μ₃
  rw [r.glued_integral hc hg]
  simp only [F,hl,hr]
  exact (hS.mul (Pos.self (layer_ct p b))).integral

def slabMean (p q : Plaquette3D Λ) : ℝ :=
  ∫ X, spatial X * (sqChar p X * sqChar q X) ∂μ₃

private lemma slab_entry (p q : Plaquette3D Λ) :
    0.47053 ^ 2 * sliceTotal + (∫ X, spatial X *
      ((sqChar p X - 0.47053) * (sqChar q X - 0.47053)) ∂μ₃) ≤ slabMean p q := by
  have h (u : Plaquette3D Λ) := (mul_le_mul_of_nonneg_right
    isolated_floor common_probability.1.le).trans (square_lower u)
  have he (X : Ω) : spatial X * ((sqChar p X - 0.47053) * (sqChar q X - 0.47053)) =
      spatial X * (sqChar p X * sqChar q X) - 0.47053 * (spatial X * sqChar p X) -
      0.47053 * (spatial X * sqChar q X) + 0.47053 ^ 2 * spatial X := by ring
  have ha := cInt μ₃ (sp_ct.1.mul ((continuous_sqChar p).mul (continuous_sqChar q)))
  have hb (u : Plaquette3D Λ) := (cInt μ₃ (sp_ct.1.mul
    (continuous_sqChar u))).const_mul (0.47053:ℝ)
  simp_rw [he]
  rw [integral_add ((ha.sub (hb p)).sub (hb q)) ((cInt μ₃ sp_ct.1).const_mul _),
    integral_sub (ha.sub (hb p)) (hb q), integral_sub ha (hb p)]
  simp only [integral_const_mul,slabMean]
  change _ + (_ - _ - _ + 0.47053 ^ 2 * sliceTotal) ≤ _
  linarith only [h p, h q]

set_option maxHeartbeats 1400000 in
-- Collect the two ordered half sums after subtracting their common expectation.
theorem slab_sum {I : Type} [Fintype I] (i : Fin 3) (c : ℤ₄) (p : I → Plaquette3D Λ)
    (hp : ∀ a, west i c (p a)) :
    (∑ _a : I, ∑ _b : I, (0.47053:ℝ) ^ 2 * sliceTotal) ≤
      ∑ a, ∑ b, slabMean (p a) (oppositeFace i c (p b)) := by
  let q := fun a ↦ oppositeFace i c (p a)
  let G := fun a b X ↦ spatial X * ((sqChar (p a) X - 0.47053) * (sqChar (q b) X - 0.47053))
  have hG (a b) : Continuous (G a b) := sp_ct.1.mul
    (((continuous_sqChar _).sub continuous_const).mul ((continuous_sqChar _).sub continuous_const))
  have h : 0 ≤ ∑ a, ∑ b, ∫ X, G a b X ∂μ₃ := by
    simp_rw [← integral_finsetSum _ (fun b _ ↦ cInt μ₃ (hG _ b))]
    rw [← integral_finsetSum _ (fun a _ ↦ cInt μ₃ (continuous_finsetSum _ fun b _ ↦ hG a b))]
    simpa only [G,q,Finset.sum_mul,Finset.mul_sum] using slab_test i c p hp 0.47053
  refine (le_add_of_nonneg_right h).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ ↦ slab_entry (p a) (q b)

/-- At the first split the half-site sets are {3,0} and {1,2}.
This describes interior faces, so both endpoints of every link
lie in the indicated half. -/
theorem zero_west (p : Plaquette3D Λ) :
    west 0 0 p ↔ p.1 0 = 3 ∨ (p.2.1.1 ≠ 0 ∧ p.2.1.2 ≠ 0) ∧ p.1 0 = 0 := by
  simp [west,Cut.onWest,Cut.axial,Cut.time,not_or]

theorem zero_east (p : Plaquette3D Λ) (hp : west 0 0 p) :
    let q := oppositeFace 0 0 p
    q.1 0 = 1 ∨ (q.2.1.1 ≠ 0 ∧ q.2.1.2 ≠ 0) ∧ q.1 0 = 2 := by
  let r : Cut := ⟨0,0⟩
  let q := r.turn p
  have hh : r.onWest (r.turn q) := by rw [show r.turn q = p from r.turn_twice _]; exact hp
  have hx := (r.turned_west q).mp hh
  have he : ∀ t : ℤ₄, t ≠ 3 → ¬ (t = 0 ∨ t = 2) → t = 1 := by decide
  have hf : ∀ t : ℤ₄, t ≠ 3 → t ≠ 0 → t = 1 ∨ t = 2 := by decide
  have hq : r.time q.1 = q.1 0 := by simp [r,Cut.time]
  have h₃ : r.time q.1 ≠ 3 := fun h ↦ hx.1 (Or.inl h)
  by_cases ha : r.axial q
  · exact Or.inl (hq.symm.trans (he _ h₃ (fun h ↦ hx.2 ⟨ha,h⟩)))
  · rcases hf _ h₃ (fun h ↦ hx.1 (Or.inr ⟨ha,h⟩)) with h | h
    · exact Or.inl (hq.symm.trans h)
    · exact Or.inr ⟨not_or.mp ha,hq.symm.trans h⟩

theorem west_iff (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) :
    west i c p ↔ (p.1 i - c = 3 ∨
      (p.2.1.1 ≠ i ∧ p.2.1.2 ≠ i) ∧ p.1 i - c = 0) := by
  simp only [west,Cut.onWest,Cut.axial,Cut.time,not_or]

theorem opposite_west (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) (hp : west i c p) :
    west i (c+2) (oppositeFace i c p) := by
  let r : Cut := ⟨i,c⟩
  let q := r.turn p
  have hh : r.onWest (r.turn q) := by rw [show r.turn q = p from r.turn_twice _]; exact hp
  have hx := (r.turned_west q).mp hh
  have ht : ∀ t : ℤ₄, t ≠ 3 → ¬ (t = 0 ∨ t = 2) → t-2 = 3 := by decide
  have hf : ∀ t : ℤ₄, t ≠ 3 → t ≠ 0 → t-2 = 3 ∨ t-2 = 0 := by decide
  have h₃ : r.time q.1 ≠ 3 := fun h ↦ hx.1 (Or.inl h)
  change west i (c+2) q
  rw [west_iff,← sub_sub]
  by_cases ha : r.axial q
  · exact Or.inl (ht _ h₃ (fun h ↦ hx.2 ⟨ha,h⟩))
  · rcases hf _ h₃ (fun h ↦ hx.1 (Or.inr ⟨ha,h⟩)) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨not_or.mp ha,h⟩

end
end Aperanton.WilsonHaarContraction4D.MarkedSquare
