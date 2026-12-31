import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D
import Aperanton.ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D
import Aperanton.HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Rational Haar contractions on the two periodic Wilson lattices

A directed positive link has a single group element. A reverse traversal
uses its inverse. All incident factors are multiplied before contracting
the four exponents of that element. The endpoint uses the unshifted
fundamental trace and degree twelve on each face separately.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open MeasureTheory
open scoped Finset
namespace Aperanton.WilsonHaarContraction4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D
open Aperanton.RaisedWilsonPairs4D (faceTwelve taylorTotal taylorTotal_error)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- Coordinates scaled by two. These take values in [-2,2]. -/
def column (τ : SU2Group) (i : Fin 4) : ℝ := χ (τ * qUnit i)

private lemma orth (i j : Fin 4) :
    χ ((qUnit i)⁻¹ * qUnit j) / 2 = if i = j then 1 else 0 := by
  rw [← gr_col]
  fin_cases i <;> fin_cases j <;>
    norm_num [col_qUnit_zero, col_qUnit_one, col_qUnit_two, col_qUnit_three, gr,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- Each equal-coordinate pair gives four for the scaled coordinates. -/
def links : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n+2 => 4 * (n+1 : ℚ) * links n

/-- The radial factors in dimension four. The odd case has zero numerator. -/
def radial : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n+2 => (n+4 : ℚ) * radial n

/-- Integral of the monomial of four scaled coordinates at one link. -/
def row (d : Fin 4 → ℕ) : ℚ := (∏ i, links (d i)) / radial (∑ i, d i)

private lemma pair_rows {ι : Type*} (s : Finset ι) (f : ι → Fin 4) :
    (∫ τ, ∏ i ∈ s, column τ (f i) ∂μH) =
      ((∏ j, links #{i ∈ s | f i = j}) / radial s.card : ℚ) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · simp [links, radial]
    let t := s.erase a
    have hat : a ∉ t := Finset.notMem_erase _ _
    have hs : s = insert a t := (Finset.insert_erase ha).symm
    have ht : t ⊂ s := Finset.erase_ssubset ha
    let u := t.filter (fun i ↦ f i = f a)
    have step : (∫ τ, ∏ i ∈ s, column τ (f i) ∂μH) =
        4 / ((t.card : ℝ) + 3) *
          ∑ b ∈ u, ∫ τ, ∏ i ∈ t.erase b, column τ (f i) ∂μH := by
      rw [hs]
      simp_rw [Finset.prod_insert hat]
      unfold column
      rw [integral_chi_first_all (qUnit (f a)) t (fun i ↦ qUnit (f i))]
      simp only [orth, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, u]
    rw [step]
    have hcount : #{i ∈ s | f i = f a} = u.card + 1 := by
      rw [hs, Finset.filter_insert]
      simp [u, hat]
    by_cases hu : u.card = 0
    · have hh : ∏ j, links #{i ∈ s | f i = j} = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (f a))
        rw [hcount, hu]
        rfl
      rw [hh, Finset.card_eq_zero.mp hu]
      simp
    let y := ∏ j ∈ Finset.univ.erase (f a), links #{i ∈ s | f i = j}
    have hprod : (∏ j, links #{i ∈ s | f i = j}) = links (u.card + 1) * y := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (f a)), hcount]
    have hval (b : ι) (hb : b ∈ u) :
        (∫ τ, ∏ i ∈ t.erase b, column τ (f i) ∂μH) =
          ((links (u.card - 1) * y / radial (t.card - 1) : ℚ) : ℝ) := by
      obtain ⟨hb', eb⟩ := Finset.mem_filter.mp hb
      rw [ih _ ((Finset.erase_ssubset hb').trans ht), Finset.card_erase_of_mem hb',
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (f a))]
      have h₁ : #{i ∈ t.erase b | f i = f a} = u.card - 1 := by
        rw [Finset.filter_erase, Finset.card_erase_of_mem hb]
      have h₂ : (∏ j ∈ Finset.univ.erase (f a), links #{i ∈ t.erase b | f i = j}) = y := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : f a ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hbj : b ∉ t.filter (fun i ↦ f i = j) := by simp [eb, hne]
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem hbj, hs,
          Finset.filter_insert, ite_eq_right hne]
      rw [h₁, h₂]
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
    have htpos := Finset.card_pos.mpr (show t.Nonempty from ⟨b, (Finset.mem_filter.mp hb).1⟩)
    have hc : s.card = t.card - 1 + 2 := by
      rw [hs, Finset.card_insert_of_notMem hat]
      omega
    have hlu : links (u.card+1) = 4 * (u.card : ℚ) * links (u.card-1) := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hu
      rw [hk, links, Nat.succ_sub_one, Nat.cast_succ]
    have hr : radial s.card = ((t.card : ℚ) + 3) * radial (t.card-1) := by
      rw [hc, radial, Nat.cast_sub htpos, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hprod, hlu, hr]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem integral_row (d : Fin 4 → ℕ) :
    (∫ τ, ∏ i, column τ i ^ d i ∂μH) = (row d : ℝ) := by
  classical
  let s : Finset (Σ i, Fin (d i)) := Finset.univ
  have h (j : Fin 4) : #{i ∈ s | i.1 = j} = d j := by
    rw [show #{i ∈ s | i.1 = j} = ∑ i ∈ s, if i.1 = j then 1 else 0 by simp]
    dsimp [s]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hc : s.card = ∑ i, d i := by simp [s, Fintype.card_sigma]
  have he (τ : SU2Group) : ∏ i, column τ i ^ d i = ∏ i ∈ s, column τ i.1 := by
    rw [← Finset.prod_fiberwise' s Sigma.fst (column τ)]
    simp_rw [Finset.prod_const, h]
  simp_rw [he]
  rw [pair_rows s Sigma.fst, hc, row]
  simp_rw [h]

/-- The four coordinates in the convention of the first column in the library. -/
def vec (u : SU2Group) : Fin 4 → ℝ :=
  ![(col u).1.re, -(col u).1.im, -(col u).2.re, -(col u).2.im]

private lemma coord (u : SU2Group) (i : Fin 4) : column u i = 2 * vec u i := by
  rw [column, charPlaq_mul_eq_lin]
  fin_cases i <;>
    simp [col_qUnit_zero, col_qUnit_one, col_qUnit_two, col_qUnit_three, vec, lin,
      SU2HotWitness.su2_entry01, Complex.mul_re] <;>
    simp [col]

def hmul {R : Type*} [Ring R] (x y : Fin 4 → R) : Fin 4 → R :=
  ![x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3,
    x 0*y 1 + x 1*y 0 + x 2*y 3 - x 3*y 2,
    x 0*y 2 + x 2*y 0 + x 3*y 1 - x 1*y 3,
    x 0*y 3 + x 3*y 0 + x 1*y 2 - x 2*y 1]

def hinv {R : Type*} [Ring R] (x : Fin 4 → R) : Fin 4 → R :=
  ![x 0, -x 1, -x 2, -x 3]

private lemma hmul_vec (u v : SU2Group) : vec (u * v) = hmul (vec u) (vec v) := by
  obtain ⟨a,b,h,rfl⟩ : ∃ a b h, u = su2OfPair a b h := ⟨_,_,_,su2_eq_su2OfPair u⟩
  have hcol : col (su2OfPair a b h) = (a,b) := rfl
  unfold vec
  rw [col_su2OfPair_mul, hcol]
  funext i
  fin_cases i <;> simp [col, hmul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma hinv_vec (u : SU2Group) : vec u⁻¹ = hinv (vec u) := by
  obtain ⟨a,b,h,rfl⟩ : ∃ a b h, u = su2OfPair a b h := ⟨_,_,_,su2_eq_su2OfPair u⟩
  have hcol (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
      col (su2OfPair x y h) = (x,y) := rfl
  rw [su2OfPair_inv]
  unfold vec
  rw [hcol, hcol]
  funext i
  fin_cases i <;> simp [hinv]

private lemma hmul_map {R S : Type*} [Ring R] [Ring S] (h : R →+* S) (x y : Fin 4 → R) :
    h ∘ hmul x y = hmul (h ∘ x) (h ∘ y) := by
  funext i
  fin_cases i <;> simp [hmul]

private lemma hinv_map {R S : Type*} [Ring R] [Ring S] (h : R →+* S) (x : Fin 4 → R) :
    h ∘ hinv x = hinv (h ∘ x) := by
  funext i
  fin_cases i <;> simp [hinv]

section Contract

variable {E : Type} [Fintype E]

abbrev Tensor (E : Type) := MvPolynomial (E × Fin 4) ℚ

def readAt (U : E → SU2Group) : Tensor E →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) fun ei ↦ column (U ei.1) ei.2

/-- Four components per positive link. Separate occurrences index
the same indeterminates, including across a periodic seam. -/
def unitVar (e : E) (i : Fin 4) : Tensor E :=
  MvPolynomial.C (1/2 : ℚ) * MvPolynomial.X (e, i)

omit [Fintype E] in
private lemma read_unit (U : E → SU2Group) (e : E) : readAt U ∘ unitVar e = vec (U e) := by
  funext i
  simp only [Function.comp_apply, readAt, unitVar, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Rat.coe_castHom, coord]
  push_cast
  ring

/-- Exactly one row per link, after signed coefficient collection. -/
def contract (p : Tensor E) : ℚ :=
  ∑ d ∈ p.support, p.coeff d * ∏ e, row (fun i ↦ d (e,i))

variable (E) in
def haar : Measure (E → SU2Group) := Measure.pi (fun _ : E ↦ μH)

private lemma read_monomial (d : (E × Fin 4) →₀ ℕ) (c : ℚ) (U : E → SU2Group) :
    readAt U (MvPolynomial.monomial d c) =
      (c : ℝ) * ∏ e, ∏ i, column (U e) i ^ d (e,i) := by
  rw [readAt, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_prod_type]
  rfl

omit [Fintype E] in
private lemma continuous_monomial [Finite E] (d : (E × Fin 4) →₀ ℕ) (c : ℚ) :
    Continuous (fun U : E → SU2Group ↦ readAt U (MvPolynomial.monomial d c)) := by
  let _ := Fintype.ofFinite E
  simp_rw [read_monomial]
  exact continuous_const.mul (continuous_finsetProd _ fun e _ ↦
    continuous_finsetProd _ fun i _ ↦
      ((continuous_chi_mul (qUnit i)).comp (continuous_apply e)).pow _)

private lemma integrate_monomial (d : (E × Fin 4) →₀ ℕ) (c : ℚ) :
    (∫ U, readAt U (MvPolynomial.monomial d c) ∂haar E) =
      ((c * ∏ e, row (fun i ↦ d (e,i)) : ℚ) : ℝ) := by
  simp_rw [read_monomial]
  rw [integral_const_mul, haar, integral_fintype_pi_prod μH
    (fun e τ ↦ ∏ i, column τ i ^ d (e,i))
    (fun _ ↦ continuous_finsetProd _ fun i _ ↦ (continuous_chi_mul (qUnit i)).pow _)]
  simp_rw [integral_row]
  push_cast
  rfl

theorem integral_eq_contract (p : Tensor E) :
    (∫ U, readAt U p ∂haar E) = (contract p : ℝ) := by
  classical
  have he (U : E → SU2Group) : readAt U p =
      ∑ d ∈ p.support, readAt U (MvPolynomial.monomial d (p.coeff d)) := by
    rw [← map_sum, MvPolynomial.support_sum_monomial_coeff]
  let _ : IsProbabilityMeasure (haar E) := by unfold haar; infer_instance
  simp_rw [he]
  rw [integral_finsetSum _ (fun d _ ↦
    (continuous_monomial d (p.coeff d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), contract, Rat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ integrate_monomial _ _

end Contract

section Periodic

variable {B : Fin 4 → ℕ} [∀ i, NeZero (B i)]

/-- One face in place, with its last two bonds traversed backwards. -/
def face (p : Plaquette4D B) : Tensor (Link4D B) :=
  let x := p.1
  let a := p.2.1.1
  let b := p.2.1.2
  2 * hmul (hmul (hmul (unitVar (x,a)) (unitVar (shiftSite4D x a,b)))
    (hinv (unitVar (shiftSite4D x b,a)))) (hinv (unitVar (x,b))) 0

omit [∀ i, NeZero (B i)] in
private lemma read_face (p : Plaquette4D B) (U : Link4D B → SU2Group) :
    readAt U (face p) = χ (plaquetteHolonomy4D U p) := by
  unfold face
  dsimp only
  rw [map_mul, map_ofNat, SU2HotWitness.charPlaq_eq]
  congr 1
  rw [← Function.comp_apply (f := readAt U), hmul_map, hmul_map, hmul_map, hinv_map, hinv_map]
  simp only [read_unit, ← hmul_vec, ← hinv_vec]
  rfl

def polynomial (b : ℚ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] : Tensor (Link4D B) :=
  ∏ p : Plaquette4D B, ∑ j ∈ Finset.range 13,
    MvPolynomial.C (b ^ j / (j.factorial : ℚ)) * face p ^ j

lemma read_polynomial (b : ℚ) (U : Link4D B → SU2Group) :
    readAt U (polynomial b B) =
      ∏ p : Plaquette4D B, faceTwelve ((b : ℝ) * χ (plaquetteHolonomy4D U p)) := by
  rw [polynomial, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_sum, faceTwelve]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, read_face, show ∀ c : ℚ, readAt U (MvPolynomial.C c) = (c : ℝ) from
    fun c ↦ MvPolynomial.eval₂Hom_C _ _ c, mul_pow]
  push_cast
  ring

/-- Per-face Taylor total over positive links of a periodic box. -/
theorem taylorTotal_eq_contract (b : ℚ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] :
    taylorTotal b B = (contract (polynomial b B) : ℝ) := by
  rw [← integral_eq_contract, taylorTotal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (read_polynomial b U).symm)

def endpoint : ℚ := 12223 / 25000

/-- The orientation of the test is that this rational is nonnegative. -/
def credit : ℚ :=
  3176 * contract (polynomial endpoint (boxFull4D 2)) -
  3125 * contract (polynomial endpoint (boxHalf4D 2)) ^ 2

theorem endpoint_difference :
    (credit : ℝ) =
      3176 * taylorTotal (12223/25000) (boxFull4D 2) -
      3125 * taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 := by
  have he : (12223/25000 : ℝ) = (endpoint : ℝ) := by norm_num [endpoint]
  rw [he, taylorTotal_eq_contract, taylorTotal_eq_contract, credit]
  push_cast
  rfl

theorem endpoint_sign :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) ↔ 0 ≤ credit := by
  rw [← Rat.cast_nonneg (K := ℝ), endpoint_difference]
  constructor <;> intro h <;> linarith only [h]

end Periodic

section Harmonic

open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero spinChar_one)
open Aperanton.BallotMomentsOfSU2
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)

/-- The coefficient comes from the polynomial in the requested integrals. -/
theorem face_moment (b : ℝ) (m : ℕ) :
    (∫ g, faceTwelve (b * χ g) * spinChar m g ∂μH) = tiltPoly 13 m b := by
  have e (g : SU2Group) : faceTwelve (b * χ g) * spinChar m g =
      ∑ j ∈ Finset.range 13, b ^ j / (j.factorial : ℝ) * (χ g ^ j * spinChar m g) := by
    rw [faceTwelve, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_pow_mul_spinChar j m).const_mul _)]
  simp_rw [integral_const_mul, integral_charPlaq_pow_mul_spinChar]
  rfl

/-- The coefficient of the fundamental character divided by dimension
and by the constant coefficient. -/
def fundamental : ℝ :=
  (∫ g, faceTwelve (endpoint * χ g) * χ g ∂μH) /
  (2 * ∫ g, faceTwelve (endpoint * χ g) ∂μH)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
-- Expand the thirteen exact Taylor coefficients.
theorem fundamental_window :
    0.23526 ≤ fundamental ∧ fundamental ≤ 0.23527 := by
  have h₀ := face_moment endpoint 0
  have h₁ := face_moment endpoint 1
  simp only [spinChar_zero, mul_one] at h₀
  simp only [spinChar_one] at h₁
  rw [fundamental, h₀, h₁]
  norm_num [endpoint, tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

/-- Contributions in the neutral sector from the unit, cubes and
eight-face tori and two cubes joined along a face. The second term keeps
only pairs of equal single-plane winding sectors. -/
def floorAt (r : ℝ) : ℝ :=
  let u := 1 + 256 * r ^ 6 + 132 * r ^ 8 + 1536 * r ^ 10
  u ^ 8 + 64 * (4 * r ^ 4) ^ 2 * u ^ 6

def sliceFloor (r : ℝ) : ℝ := (1 + 64 * r ^ 6) ^ 4

/-- A negative control for the two proposed separate prices.
The quantities here are expressions in one exact Wilson harmonic.
No upper bound on the physical full-period integral is used. -/
theorem separate_prices :
    1.01632 * (sliceFloor fundamental * (1 + 768 * fundamental ^ 6)) ^ 4 <
        ((1 + 256 * fundamental ^ 6) ^ 8) ^ 2 ∧
    1.04606 * (sliceFloor fundamental * 1.1362) ^ 4 < floorAt fundamental ^ 2 ∧
    1.01632 * (sliceFloor fundamental * 1.14442) ^ 4 < floorAt fundamental ^ 2 := by
  obtain ⟨hl, hu⟩ := fundamental_window
  have hp : 0 ≤ fundamental := by linarith
  have hq : sliceFloor fundamental ≤ sliceFloor 0.23527 := by unfold sliceFloor; gcongr
  have hf : floorAt 0.23526 ≤ floorAt fundamental := by
    unfold floorAt
    dsimp only
    gcongr
  have hq0 : 0 ≤ sliceFloor fundamental := by unfold sliceFloor; positivity
  have hf0 : 0 ≤ floorAt 0.23526 := by unfold floorAt; dsimp only; positivity
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 1.01632 * (sliceFloor 0.23527 * (1 + 768 * (0.23527 : ℝ) ^ 6)) ^ 4 := by
        have : 0 ≤ sliceFloor 0.23527 := hq0.trans hq
        gcongr
      _ < ((1 + 256 * (0.23526 : ℝ) ^ 6) ^ 8) ^ 2 := by norm_num [sliceFloor]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1.04606 * (sliceFloor 0.23527 * 1.1362) ^ 4 := by gcongr
      _ < floorAt 0.23526 ^ 2 := by norm_num [sliceFloor, floorAt]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1.01632 * (sliceFloor 0.23527 * 1.14442) ^ 4 := by gcongr
      _ < floorAt 0.23526 ^ 2 := by norm_num [sliceFloor, floorAt]
      _ ≤ _ := by gcongr

end Harmonic

section FourCopies

open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
open Aperanton.SixtyOneSquaresNotFar4D (sum_covW_walkFam_le_of_rows)
open Aperanton.ClassesOfPairsOfSquares4D (sum_covW_square_row_le_classes)
open Aperanton.BondMoveDecimation4D (spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open private faceTwelve_bound from
  Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D

variable {X I : Type} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Fintype I]

def covariance (ρ f g : X → ℝ) : ℝ :=
  (∫ x, ρ x ∂μ) * (∫ x, f x * g x * ρ x ∂μ) -
  (∫ x, f x * ρ x ∂μ) * (∫ x, g x * ρ x ∂μ)

def charge (ρ : X → ℝ) (f : I → X → ℝ) : ℝ :=
  ∑ i, ∑ j, covariance μ ρ (f i) (f j) ^ 2

private def pair (ρ : X → ℝ) (x : X × X) : ℝ := ρ x.1 * ρ x.2

private def diff (f : X → ℝ) (x : X × X) : ℝ := f x.1 - f x.2

private def kernel (f : I → X → ℝ) (p : (X × X) × X × X) : ℝ :=
  ∑ i, diff (f i) p.1 * diff (f i) p.2

private lemma cInt {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma two_copies {ρ f g : X → ℝ} (hρ : Continuous ρ) (hf : Continuous f)
    (hg : Continuous g) :
    (∫ x, pair ρ x * (diff f x * diff g x) ∂μ.prod μ) = 2 * covariance μ ρ f g := by
  let h (x : X) := f x * g x * ρ x
  let u (x : X) := f x * ρ x
  let v (x : X) := g x * ρ x
  have hh : Continuous h := (hf.mul hg).mul hρ
  have hu : Continuous u := hf.mul hρ
  have hv : Continuous v := hg.mul hρ
  have e (x : X × X) : pair ρ x * (diff f x * diff g x) =
      (h x.1 * ρ x.2 + ρ x.1 * h x.2) - (u x.1 * v x.2 + v x.1 * u x.2) := by
    unfold pair diff h u v
    ring
  have h₁ := cInt (μ.prod μ) ((hh.comp continuous_fst).mul (hρ.comp continuous_snd))
  have h₂ := cInt (μ.prod μ) ((hρ.comp continuous_fst).mul (hh.comp continuous_snd))
  have h₃ := cInt (μ.prod μ) ((hu.comp continuous_fst).mul (hv.comp continuous_snd))
  have h₄ := cInt (μ.prod μ) ((hv.comp continuous_fst).mul (hu.comp continuous_snd))
  simp_rw [e]
  erw [integral_sub (h₁.add h₂) (h₃.add h₄), integral_add h₁ h₂, integral_add h₃ h₄,
    integral_prod_mul h ρ, integral_prod_mul ρ h, integral_prod_mul u v, integral_prod_mul v u]
  unfold covariance h u v
  ring

private lemma four_copies {ρ : X → ℝ} (hρ : Continuous ρ) {f : I → X → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    (∫ p, pair (pair ρ) p * kernel f p ^ 2 ∂(μ.prod μ).prod (μ.prod μ)) =
    4 * charge μ ρ f := by
  let ν := (μ.prod μ).prod (μ.prod μ)
  let a (i j : I) (x : X × X) := pair ρ x * (diff (f i) x * diff (f j) x)
  let b (i j : I) (p : (X × X) × X × X) := a i j p.1 * a i j p.2
  have ha (i j : I) : Continuous (a i j) :=
    ((hρ.comp continuous_fst).mul (hρ.comp continuous_snd)).mul
      ((((hf i).comp continuous_fst).sub ((hf i).comp continuous_snd)).mul
        (((hf j).comp continuous_fst).sub ((hf j).comp continuous_snd)))
  have hb (i j : I) : Continuous (b i j) :=
    ((ha i j).comp continuous_fst).mul ((ha i j).comp continuous_snd)
  have e (p : (X × X) × X × X) : pair (pair ρ) p * kernel f p ^ 2 =
      ∑ i, ∑ j, b i j p := by
    rw [kernel, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold b a pair
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ ↦ cInt ν (continuous_finsetSum _ fun j _ ↦ hb i j)),
    charge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ cInt ν (hb i j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold b
  rw [integral_prod_mul (a i j) (a i j)]
  unfold a
  rw [two_copies μ hρ (hf i) (hf j)]
  ring

/-- Four copies retain the two subtractions in each ordered covariance.
There is no dependence here on the number or the sup norms of the tests. -/
theorem charge_le {ρ σ : X → ℝ} {c : ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (hn : ∀ x, 0 ≤ ρ x) (hc : ∀ x, ρ x ≤ c * σ x) {f : I → X → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    charge μ ρ f ≤ c ^ 4 * charge μ σ f := by
  have hK : Continuous (kernel f) := by
    unfold kernel
    exact continuous_finsetSum _ fun i _ ↦ by
      have hd : Continuous (diff (f i)) :=
        ((hf i).comp continuous_fst).sub ((hf i).comp continuous_snd)
      exact (hd.comp continuous_fst).mul (hd.comp continuous_snd)
  have hW {w : X → ℝ} (h : Continuous w) : Continuous (pair (pair w)) := by
    have ha : Continuous (pair w) := (h.comp continuous_fst).mul (h.comp continuous_snd)
    exact (ha.comp continuous_fst).mul (ha.comp continuous_snd)
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
  rw [← four_copies μ hρ hf, mul_left_comm, ← four_copies μ hσ hf, ← integral_const_mul]
  refine integral_mono (cInt _ ((hW hρ).mul (hK.pow 2)))
    (cInt _ (continuous_const.mul ((hW hσ).mul (hK.pow 2)))) fun p ↦ ?_
  dsimp only
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold pair
  calc
    _ ≤ ((c * σ p.1.1) * (c * σ p.1.2)) * ((c * σ p.2.1) * (c * σ p.2.2)) := by
      have h (x : X) := (hn x).trans (hc x)
      gcongr <;> first | exact hc _ | exact hn _ | exact h _ |
        exact mul_nonneg (hn _) (hn _) | exact mul_nonneg (h _) (h _)
    _ = _ := by ring

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

/-- The actual spatial density on the degree-twelve box. -/
def spatial (V : Ω) : ℝ :=
  ∏ p : Plaquette3D Λ, faceTwelve (endpoint * sqChar p V)

private def expSpatial : Ω → ℝ :=
  spatW SU2Group (wilsonP χ (endpoint : ℝ))

private lemma sp_ct : Continuous spatial ∧ Continuous expSpatial := by
  constructor
  · unfold spatial faceTwelve
    exact continuous_finsetProd _ fun p _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_const.mul (continuous_sqChar p)).pow j).div_const _
  · unfold expSpatial spatW wilsonP
    exact continuous_finsetProd _ fun p _ ↦ (continuous_const.mul (continuous_sqChar p)).rexp

private lemma compare_sp (V : Ω) :
    0 < spatial V ∧ spatial V ≤ 1.0000002 * expSpatial V ∧
    expSpatial V ≤ 1.0000002 * spatial V := by
  let x (p : Plaquette3D Λ) := (endpoint : ℝ) * sqChar p V
  have h (p : Plaquette3D Λ) : |x p| ≤ 1 := by
    have ht : |sqChar p V| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D V p)
    unfold x
    rw [abs_mul]
    exact (mul_le_mul (by norm_num [endpoint] : |(endpoint : ℝ)| ≤ 1/2) ht
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd : (∏ _ : Plaquette3D Λ, Real.exp (1 / 1000000000)) ≤ 1.0000002 := by
    rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, card_plaquettes_side_four,
      nsmul_eq_mul]
    let d : ℝ := ((192 : ℕ) : ℝ) * (1 / 1000000000)
    have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (Real.exp_pos d).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ha
    change Real.exp d ≤ _
    dsimp [d] at ha ⊢
    linarith
  change 0 < (∏ p, faceTwelve (x p)) ∧
    (∏ p, faceTwelve (x p)) ≤ 1.0000002 * ∏ p, Real.exp (x p) ∧
    (∏ p, Real.exp (x p)) ≤ 1.0000002 * ∏ p, faceTwelve (x p)
  have hp (p : Plaquette3D Λ) := (faceTwelve_bound (h p)).1
  refine ⟨Finset.prod_pos fun p _ ↦ hp p, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hd
      (Finset.prod_nonneg fun p _ ↦ (Real.exp_pos (x p)).le))
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ ↦ (hp p).le) fun p _ ↦ (faceTwelve_bound (h p)).2.2
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hd
      (Finset.prod_nonneg fun p _ ↦ (hp p).le))
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p _ ↦
      (faceTwelve_bound (h p)).2.1

set_option maxHeartbeats 800000 in
-- Compare the Taylor and exponential slice laws before applying the walk estimate.
/-- All ordered pairs of the 192 squares and the 48 winding lines.
The covariance here includes two factors of the spatial mass. -/
theorem ordered_four_walks :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.006031 * (∫ V, spatial V ∂μ₃) ^ 4 := by
  have hd := charge_le μ₃ sp_ct.1 sp_ct.2 (fun V ↦ (compare_sp V).1.le)
    (fun V ↦ (compare_sp V).2.1) continuous_walkFam
  have hq : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      fun V ↦ (compare_sp V).2.2
  have hq0 : 0 ≤ ∫ V, expSpatial V ∂μ₃ :=
    integral_nonneg fun V ↦ by
      change 0 ≤ expSpatial V
      unfold expSpatial spatW wilsonP
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  let k : ℝ := 192 * (242164759162465897500 / 10 ^ 20 +
    131 * (18185 / 100000 * (18185 / 100000)) ^ 2) +
    48 * ((10376 / 10000) ^ 2 + 15 * (36955 / 100000) ^ 2)
  have h₁ : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have h₂ : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  have hc : charge μ₃ expSpatial walkFam ≤ k * (∫ V, expSpatial V ∂μ₃) ^ 4 := by
    have h := sum_covW_walkFam_le_of_rows h₁ h₂ (sum_covW_square_row_le_classes h₁ h₂)
    simpa only [k, Nat.cast_ofNat] using! h
  have h₃ : 0 ≤ fundamental := by linarith [fundamental_window.1]
  have hs : 0 ≤ charge μ₃ spatial walkFam :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : 0 ≤ k := by unfold k; positivity
  calc
    _ ≤ 0.23527 ^ 8 * charge μ₃ spatial walkFam :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ fundamental_window.2 _) hs
    _ ≤ 0.23527 ^ 8 * (1.0000002 ^ 4 * (k * (1.0000002 * ∫ V, spatial V ∂μ₃) ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine hd.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 4) hp
    _ = (0.23527 ^ 8 * 1.0000002 ^ 8 * k) * (∫ V, spatial V ∂μ₃) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [k]) (by positivity)


set_option maxHeartbeats 900000 in
-- Normalize two sums on the product of four slices.
/-- A common polynomial spatial law on both coordinate blocks. The left side
contains both mixed orders including overlaps. The free real costs work for
both the low versus higher block and the shared edge versus its complement. -/
theorem joint_charge (s t : ℝ) {J K : Type} [Fintype J] [Fintype K]
    {f : J → Ω → ℝ} {g : K → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (s * t) * charge μ₃ spatial (Sum.elim f g) ≤
      (s + t) * t * charge μ₃ spatial f + (s + t) * s * charge μ₃ spatial g := by
  let _ : BorelSpace (Ω × Ω) := by infer_instance
  let ν := ((μ₃).prod μ₃).prod ((μ₃).prod μ₃)
  let ρ := pair (pair spatial)
  have hfg (x : J ⊕ K) : Continuous (Sum.elim f g x) := by
    cases x with
    | inl j => exact hf j
    | inr k => exact hg k
  have e (p : (Ω × Ω) × Ω × Ω) :
      kernel (Sum.elim f g) p = kernel f p + kernel g p := by
    simp only [kernel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hρ : Continuous ρ := by
    have h : Continuous (pair spatial) :=
      (sp_ct.1.comp continuous_fst).mul (sp_ct.1.comp continuous_snd)
    exact (h.comp continuous_fst).mul (h.comp continuous_snd)
  have hi {A : Type} [Fintype A] {b : A → Ω → ℝ} (hb : ∀ i, Continuous (b i)) :
      Integrable (fun p ↦ ρ p * kernel b p ^ 2) ν := by
    apply cInt
    refine hρ.mul (Continuous.pow ?_ _)
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hd : Continuous (diff (b j)) :=
      ((hb j).comp continuous_fst).sub ((hb j).comp continuous_snd)
    exact (hd.comp continuous_fst).mul (hd.comp continuous_snd)
  have h := integral_mono ((hi hfg).const_mul (s * t))
    (((hi hf).const_mul ((s + t) * t)).add ((hi hg).const_mul ((s + t) * s))) (by
      intro p
      change s * t * (ρ p * kernel (Sum.elim f g) p ^ 2) ≤
        (s + t) * t * (ρ p * kernel f p ^ 2) + (s + t) * s * (ρ p * kernel g p ^ 2)
      rw [e]
      have hp (x : Ω × Ω) : 0 ≤ pair spatial x :=
        mul_nonneg (compare_sp x.1).1.le (compare_sp x.2).1.le
      have hn : 0 ≤ ρ p := mul_nonneg (hp p.1) (hp p.2)
      linear_combination mul_nonneg hn (sq_nonneg (t * kernel f p - s * kernel g p)))
  erw [integral_add ((hi hf).const_mul ((s+t)*t)) ((hi hg).const_mul ((s+t)*s)),
    integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  dsimp only [ρ, ν] at h
  rw [four_copies μ₃ sp_ct.1 hfg, four_copies μ₃ sp_ct.1 hf,
    four_copies μ₃ sp_ct.1 hg] at h
  linear_combination h / 4

end FourCopies

section FullPeriod

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
  (joinSlabs mass wilsonLayer wilsonLayer_symm wilsonLayer_continuous
   wilson_doubled_partition_eq_mass)
open private continuous_join join_assoc from
  Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open private integral_mul_sq_le from
  Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (halfTotal_eq_integral_spatW)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam)
open Aperanton.LayerBlockSplit4D (wilsonP)
open private faceTwelve_bound from
  Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D

/-- Test the two joined slabs against the same wave at both cuts. -/
private lemma test_wave {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (ν : Measure X) [IsProbabilityMeasure ν] {T : X → X → ℝ}
    (hT : Continuous (Function.uncurry T)) (hs : ∀ x y, T x y = T y x)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f x * ∫ y, T x y * f y ∂ν ∂ν) ^ 4 ≤
      (∫ x, f x * f x ∂ν) ^ 4 * mass ν (joinSlabs ν T T) := by
  let u (_ y : X) := f y
  let v (x _ : X) := f x
  let g (x : X) := ∫ y, T x y * f y ∂ν
  let J := joinSlabs ν T T
  have hu : Continuous (Function.uncurry u) := hf.comp continuous_snd
  have hv : Continuous (Function.uncurry v) := hf.comp continuous_fst
  have hg : Continuous g :=
    continuous_integral_compact ν (fun x y ↦ T x y * f y) (hT.mul (hf.comp continuous_snd))
  have hJ : Continuous (Function.uncurry J) := continuous_join ν hT hT
  have hj (x y : X) : joinSlabs ν u T x y = g y := by
    unfold joinSlabs u g
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [hs z y, mul_comm])
  have hq : (∫ x, g x * g x ∂ν) =
      ∫ p : X × X, pair f p * J p.1 p.2 ∂ν.prod ν := by
    let x : X := Classical.arbitrary X
    have h := congrFun (congrFun (join_assoc ν hu hT (continuous_join ν hT hv)) x) x
    rw [← join_assoc ν hT hT hv] at h
    have hp : Continuous (pair f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
    erw [integral_prod _ (cInt (ν.prod ν) (hp.mul hJ))]
    change (∫ y, joinSlabs ν u T x y * g y ∂ν) =
      (∫ y, f y * ∫ z, J y z * f z ∂ν ∂ν) at h
    simp_rw [hj] at h
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp [pair]; ring)
  have hp : Continuous (pair f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have hz := integral_mul_sq_le (ν.prod ν) hp hJ
  have eq : (∫ p, pair f p * pair f p ∂ν.prod ν) = (∫ x, f x * f x ∂ν) ^ 2 := by
    rw [sq, ← integral_prod_mul (μ := ν) (ν := ν) (fun x ↦ f x * f x) (fun x ↦ f x * f x)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp [pair]; ring)
  rw [eq] at hz
  have ht : (∫ x, g x * g x ∂ν) ^ 2 ≤ (∫ x, f x * f x ∂ν) ^ 2 * mass ν J := by
    rw [hq, mass]
    simpa only [Function.uncurry, sq] using hz
  have h₁ := integral_mul_sq_le ν hf hg
  calc
    _ = ((∫ x, f x * g x ∂ν) ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ ((∫ x, f x * f x ∂ν) * ∫ x, g x * g x ∂ν) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ ≤ (∫ x, f x * f x ∂ν) ^ 2 * ((∫ x, f x * f x ∂ν) ^ 2 * mass ν J) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, ← pow_add]

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "W" => wilsonP χ (endpoint : ℝ)

private theorem exp_floor :
    (vacLevel SU2Group Λ W * (∫ V, expSpatial V ∂μ₃)) ^ 4 ≤
    wilsonPartition4D SU2Group χ (endpoint : ℝ) (boxFull4D 2) := by
  have hP := posLayer_wilsonP SU2Group su2FundRep
    (show (0 : ℝ) ≤ endpoint by norm_num [endpoint]) Λ
  have hp := halfTotal_pos SU2Group (M := Λ) hP.cont hP.pos
  have hv := vacLevel_pos SU2Group (M := Λ) hP.cont hP.pos
  have h0 := vacLevel_mul_sq_le_kernelForm_half SU2Group hP
  have h1 := test_wave μ₃ (wilsonLayer_continuous su2GaugeCarrier (endpoint : ℝ) Λ)
    (wilsonLayer_symm su2GaugeCarrier (endpoint : ℝ) Λ)
    (continuous_halfOf SU2Group (M := Λ) hP.cont)
  have hf : kernelForm SU2Group Λ W (halfOf SU2Group W) ^ 4 ≤
      halfTotal SU2Group Λ W ^ 4 *
        wilsonPartition4D SU2Group χ (endpoint : ℝ) (boxFull4D 2) := by
    have hT : kernelOf SU2Group Λ W = wilsonLayer su2GaugeCarrier (endpoint : ℝ) Λ :=
      funext fun x ↦ funext fun y ↦ kernelOf_wilsonP SU2Group su2GaugeCarrier _ Λ x y
    have e : wilsonPartition4D SU2Group χ (endpoint : ℝ) (boxFull4D 2) =
        mass μ₃ (joinSlabs μ₃ (wilsonLayer su2GaugeCarrier (endpoint : ℝ) Λ)
          (wilsonLayer su2GaugeCarrier (endpoint : ℝ) Λ)) := by
      have he : boxFull4D 2 = cons4 (2 * (2 * (0 + 1))) Λ := by funext i; fin_cases i <;> rfl
      rw [wilsonPartition4D_congr_sides SU2Group he]
      exact wilson_doubled_partition_eq_mass su2GaugeCarrier (endpoint : ℝ) Λ 0
    rw [kernelForm, hT, e]
    exact h1
  have he : (∫ V, expSpatial V ∂μ₃) = halfTotal SU2Group Λ W :=
    (halfTotal_eq_integral_spatW SU2Group (M := Λ) (w := W) (fun i g ↦ (hP.pos i g).le)).symm
  rw [he]
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  exact le_trans (le_of_eq (show _ = (vacLevel SU2Group Λ W * halfTotal SU2Group Λ W ^ 2) ^ 4
    by ring)) ((pow_le_pow_left₀ (mul_nonneg hv.le (sq_nonneg _)) h0 4).trans hf)

/-- Constant coefficient for all 192 temporal bonds in one step. -/
def vacuum : ℝ :=
  (∫ u, faceTwelve (endpoint * χ u) ∂μH) ^ 192

private theorem vacuum_le : 0 ≤ vacuum ∧ vacuum ≤ 1.0000002 * vacLevel SU2Group Λ W := by
  have h (u : SU2Group) : |(endpoint : ℝ) * χ u| ≤ 1 := by
    have ht : |χ u| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep u
    rw [abs_mul]
    exact (mul_le_mul (by norm_num [endpoint] : |(endpoint : ℝ)| ≤ 1/2) ht
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : Continuous fun u ↦ (endpoint : ℝ) * χ u :=
    continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)
  have ht : Continuous fun u ↦ faceTwelve (endpoint * χ u) :=
    continuous_finsetSum _ fun j _ ↦ (hc.pow j).div_const _
  have hh : 0 ≤ ∫ u, faceTwelve (endpoint * χ u) ∂μH :=
    integral_nonneg fun u ↦ (faceTwelve_bound (h u)).1.le
  have k : (∫ u, faceTwelve (endpoint * χ u) ∂μH) ≤
      Real.exp (1 / 1000000000) * ∫ u, Real.exp (endpoint * χ u) ∂μH := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μH ht) (cInt μH (continuous_const.mul hc.rexp))
      fun u ↦ (faceTwelve_bound (h u)).2.2
  have he : Real.exp (1 / 1000000000) ^ 192 ≤ 1.0000002 := by
    rw [← Real.exp_nat_mul]
    have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(192 * (1/1000000000))))
      (Real.exp_pos (192 * (1/1000000000))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ha
    push_cast
    linarith
  have hl : Fintype.card (Link3D Λ) = 192 := by
    rw [Fintype.card_prod, Fintype.card_pi]
    simp [ZMod.card]
  refine ⟨pow_nonneg hh _, (pow_le_pow_left₀ hh k 192).trans ?_⟩
  rw [mul_pow, vacLevel]
  unfold wilsonP
  rw [Finset.prod_const, Finset.card_univ, hl]
  exact mul_le_mul_of_nonneg_right he (Even.pow_nonneg (by decide : Even 192) _)

private theorem exp_partition_le :
    wilsonPartition4D SU2Group χ (endpoint : ℝ) (boxFull4D 2) ≤
    1.00000154 * taylorTotal endpoint (boxFull4D 2) := by
  obtain ⟨ht, he⟩ := taylorTotal_error (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint])
    (boxFull4D 2)
  rw [card_plaquette4D_full] at he
  have hw := wilsonPartition4D_pos SU2Group (N := boxFull4D 2)
    (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ)
  have hl := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp he).2)
  rw [Real.exp_log hw, Real.exp_add, Real.exp_log ht] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
  have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1536 * (1/1000000000))))
    (Real.exp_pos (1536 * (1/1000000000))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ha
  norm_num
  linarith

/-- A lower bound using the actual four-period product integral. -/
theorem periodic_floor :
    (vacuum * (∫ V, spatial V ∂μ₃)) ^ 4 ≤
      1.00000315 * taylorTotal endpoint (boxFull4D 2) := by
  have hq : (∫ V, spatial V ∂μ₃) ≤ 1.0000002 * ∫ V, expSpatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.1) (cInt μ₃ (continuous_const.mul sp_ct.2))
      fun V ↦ (compare_sp V).2.1
  have hn : 0 ≤ ∫ V, spatial V ∂μ₃ := integral_nonneg fun V ↦ (compare_sp V).1.le
  have ht := (taylorTotal_error (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint])
    (boxFull4D 2)).1
  obtain ⟨hv, hc⟩ := vacuum_le
  calc
    _ ≤ (1.0000002 * vacLevel SU2Group Λ W * (1.0000002 * ∫ V, expSpatial V ∂μ₃)) ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg hv hn) (mul_le_mul hc hq hn (hv.trans hc)) _
    _ = 1.0000002 ^ 8 * (vacLevel SU2Group Λ W * (∫ V, expSpatial V ∂μ₃)) ^ 4 := by ring
    _ ≤ 1.0000002 ^ 8 * (1.00000154 * taylorTotal endpoint (boxFull4D 2)) :=
      mul_le_mul_of_nonneg_left (exp_floor.trans exp_partition_le) (by norm_num)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) ht.le

/-- The centered four-walk block in the units of the half-period integral. -/
def walkBlock : ℝ :=
  vacuum ^ 2 * (fundamental ^ 8 * charge μ₃ spatial walkFam) / (∫ V, spatial V ∂μ₃) ^ 2

/-- Paid from the four-period denominator, on the unshifted polynomial law.
This is the ordered four-by-four block alone. -/
theorem walkBlock_full :
    walkBlock ≤ 0.006032 * Real.sqrt (taylorTotal (12223/25000) (boxFull4D 2)) := by
  have ht := (taylorTotal_error (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint])
    (boxFull4D 2)).1
  have hq : 0 < ∫ V, spatial V ∂μ₃ := by
    refine (integral_pos_iff_support_of_nonneg (fun V ↦ (compare_sp V).1.le)
      (cInt μ₃ sp_ct.1)).mpr ?_
    rw [show Function.support spatial = Set.univ from
      Set.eq_univ_of_forall fun V ↦ (compare_sp V).1.ne', measure_univ]
    exact zero_lt_one
  have he : (12223/25000 : ℝ) = endpoint := by norm_num [endpoint]
  rw [he]
  calc
    _ ≤ 0.006031 * (vacuum * (∫ V, spatial V ∂μ₃)) ^ 2 := by
      rw [walkBlock, div_le_iff₀ (pow_pos hq 2)]
      exact (mul_le_mul_of_nonneg_left ordered_four_walks (sq_nonneg vacuum)).trans
        (le_of_eq (by ring))
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow (0.006031 : ℝ), mul_pow (0.006032 : ℝ), Real.sq_sqrt ht.le, ← pow_mul]
      exact (mul_le_mul_of_nonneg_left periodic_floor
        (by norm_num : 0 ≤ (0.006031 : ℝ) ^ 2)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) ht.le)

/-- The entire exponential Wilson quadratic form in a real test, including
all its temporal terms, measured against the full four-period denominator.
No denominator from a two-period replica appears here. -/
theorem full_trial (f : Ω → ℝ) (hf : Continuous f) :
    kernelForm SU2Group Λ W f ^ 4 ≤
      (∫ V, f V * f V ∂μ₃)^4 * (1.00000154 * taylorTotal endpoint (boxFull4D 2)) := by
  have hT : kernelOf SU2Group Λ W = wilsonLayer su2GaugeCarrier (endpoint : ℝ) Λ :=
    funext fun x ↦ funext fun y ↦ kernelOf_wilsonP SU2Group su2GaugeCarrier _ Λ x y
  have e : wilsonPartition4D SU2Group χ (endpoint : ℝ) (boxFull4D 2) =
      mass μ₃ (joinSlabs μ₃ (wilsonLayer su2GaugeCarrier (endpoint : ℝ) Λ)
        (wilsonLayer su2GaugeCarrier (endpoint : ℝ) Λ)) := by
    have he : boxFull4D 2 = cons4 (2 * (2 * (0 + 1))) Λ := by funext i; fin_cases i <;> rfl
    rw [wilsonPartition4D_congr_sides SU2Group he]
    exact wilson_doubled_partition_eq_mass su2GaugeCarrier (endpoint : ℝ) Λ 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left exp_partition_le
    (Even.pow_nonneg (by decide : Even 4) _))
  rw [kernelForm, hT, e]
  exact test_wave μ₃ (wilsonLayer_continuous su2GaugeCarrier (endpoint : ℝ) Λ)
    (wilsonLayer_symm su2GaugeCarrier (endpoint : ℝ) Λ) hf

end FullPeriod

section SharedHaar

open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.MeanOfATiltedLink4D (integral_translate_sandwich)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (joinSlabs)
open private continuous_join join_assoc from
  Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

private lemma spin_join (m n : ℕ) (X Y : SU2Group) :
    (∫ U, spinChar m (U * X⁻¹) * spinChar n (U * Y⁻¹) ∂μH) =
    if m = n then spinChar n (X * Y⁻¹) / ((n : ℝ) + 1) else 0 := by
  let R := spinRep n
  let f : SU2Group → ℂ := fun u ↦ spinChar m u
  have hf : Continuous f := Complex.continuous_ofReal.comp (continuous_spinChar m)
  have hc : ∀ g x, f (g * x * g⁻¹) = f x := by
    intro g x
    simp only [f, spinChar_conj]
  have h (i : Fin (n+1)) :
      (∫ U, f (U * X⁻¹) * R.ρ (U * Y⁻¹) i i ∂μH) =
        (∫ u, f u * R.char u ∂μH) / ((n+1 : ℕ) : ℂ) * R.ρ (X * Y⁻¹) i i := by
    simpa only [Matrix.one_mul, inv_inv, R.ρ_mul] using
      integral_translate_sandwich (Nat.succ_pos n) R (spinRep_isSchurIrreducible n)
        hf hc X⁻¹ 1 (R.ρ Y⁻¹) i i
  have ht : (∫ U, f (U * X⁻¹) * R.char (U * Y⁻¹) ∂μH) =
      (∫ u, f u * R.char u ∂μH) / ((n+1 : ℕ) : ℂ) * R.char (X * Y⁻¹) := by
    simp only [ContUnitaryRep.char, Matrix.trace, Matrix.diag, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [ContUnitaryRep.char, Matrix.trace, Matrix.diag, Finset.mul_sum] using h i
    · intro i _
      exact ((hf.comp (continuous_id.mul continuous_const)).mul
        ((R.ρ_cont i i).comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  simp only [f, R, spinRep_char, ← Complex.ofReal_mul, integral_complex_ofReal] at ht
  apply Complex.ofReal_injective
  rw [ht]
  split_ifs with he
  · subst m
    rw [integral_spinChar_mul_self]
    push_cast
    ring
  · rw [integral_spinChar_mul_of_ne he]
    simp

private def oneSpin (m : ℕ) (X Y : SU2Group) : ℝ :=
  ((m : ℝ) + 1) * spinChar m (X * Y⁻¹)

private lemma spin_symm (m : ℕ) (X Y : SU2Group) : oneSpin m X Y = oneSpin m Y X := by
  unfold oneSpin
  rw [← spinChar_inv m (X * Y⁻¹), mul_inv_rev, inv_inv]

private lemma one_join (m n : ℕ) (X Y : SU2Group) :
    (∫ U, oneSpin m X U * oneSpin n U Y ∂μH) =
      if m = n then oneSpin n X Y else 0 := by
  simp_rw [spin_symm m X, oneSpin, mul_mul_mul_comm ((m : ℝ) + 1) _ ((n : ℝ) + 1)]
  rw [integral_const_mul, spin_join]
  split_ifs with he
  · subst m
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · exact mul_zero _

abbrev Pattern := Link3D Λ → Fin 13

/-- One matrix-coefficient projection per label on the positive links.
All strand and invariant multiplicities within one pattern are included. -/
def blockKernel (m : Pattern) (X Y : Ω) : ℝ :=
  ∏ e, oneSpin (m e) (X e) (Y e)

private lemma block_ct (m : Pattern) : Continuous (Function.uncurry (blockKernel m)) := by
  unfold Function.uncurry blockKernel oneSpin
  refine continuous_finsetProd _ fun e _ ↦ ?_
  exact continuous_const.mul ((continuous_spinChar _).comp
    (((continuous_apply e).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd).inv))

private lemma block_slice_ct (m : Pattern) (X : Ω) : Continuous (blockKernel m X) := by
  unfold blockKernel oneSpin
  refine continuous_finsetProd _ fun e _ ↦ ?_
  exact continuous_const.mul ((continuous_spinChar _).comp
    (continuous_const.mul (continuous_apply e).inv))

private lemma block_symm (m : Pattern) (X Y : Ω) : blockKernel m X Y = blockKernel m Y X :=
  Finset.prod_congr rfl fun _ _ ↦ spin_symm _ _ _

private lemma block_join (m n : Pattern) (X Y : Ω) :
    joinSlabs μ₃ (blockKernel m) (blockKernel n) X Y =
      if m = n then blockKernel n X Y else 0 := by
  classical
  unfold joinSlabs blockKernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [sliceHaar3D, integral_fintype_pi_prod μH
    (fun e u ↦ oneSpin (m e) (X e) u * oneSpin (n e) u (Y e))]
  · simp_rw [one_join]
    split_ifs with he
    · subst m
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right (mt Fin.ext hi))
  · intro e
    exact (continuous_const.mul ((continuous_spinChar _).comp
      (continuous_const.mul continuous_id.inv))).mul
        (continuous_const.mul ((continuous_spinChar _).comp (continuous_id.mul continuous_const)))

def readBlock (g : Ω → ℝ) (m : Pattern) (X : Ω) : ℝ :=
  ∫ Y, blockKernel m X Y * g Y ∂μ₃

private lemma read_ct {g : Ω → ℝ} (hg : Continuous g) (m : Pattern) :
    Continuous (readBlock g m) :=
  continuous_integral_compact μ₃ (fun X Y ↦ blockKernel m X Y * g Y)
    ((block_ct m).mul (hg.comp continuous_snd))

private lemma read_inner {g : Ω → ℝ} (hg : Continuous g) (m n : Pattern) :
    (∫ U, readBlock g m U * readBlock g n U ∂μ₃) =
      if m = n then ∫ U, g U * readBlock g n U ∂μ₃ else 0 := by
  let a (_ y : Ω) := g y
  let b (x _ : Ω) := g x
  have ha : Continuous (Function.uncurry a) := hg.comp continuous_snd
  have hb : Continuous (Function.uncurry b) := hg.comp continuous_fst
  let x : Ω := fun _ ↦ 1
  have h := congrFun (congrFun (join_assoc μ₃ ha (block_ct m)
    (continuous_join μ₃ (block_ct n) hb)) x) x
  rw [← join_assoc μ₃ (block_ct m) (block_ct n) hb] at h
  have e (Y : Ω) : joinSlabs μ₃ a (blockKernel m) x Y = readBlock g m Y := by
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      dsimp [a]
      rw [block_symm m U, mul_comm])
  change (∫ U, joinSlabs μ₃ a (blockKernel m) x U * readBlock g n U ∂μ₃) =
    ∫ U, g U * (∫ V, joinSlabs μ₃ (blockKernel m) (blockKernel n) U V * g V ∂μ₃) ∂μ₃ at h
  simp_rw [e, block_join] at h
  rw [h]
  by_cases he : m = n
  · simp only [he, ite_true, readBlock]
  · simp [he]

private lemma read_sum {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern) :
    ∑ m ∈ S, (∫ U, readBlock g m U ^ 2 ∂μ₃) ≤ ∫ U, g U ^ 2 ∂μ₃ := by
  classical
  let h (U : Ω) := ∑ m ∈ S, readBlock g m U
  have hh : Continuous h := continuous_finsetSum _ fun m _ ↦ read_ct hg m
  have hm (m : Pattern) (hm : m ∈ S) :
      (∫ U, h U * readBlock g m U ∂μ₃) = ∫ U, readBlock g m U ^ 2 ∂μ₃ := by
    simp only [h, Finset.sum_mul, sq]
    erw [integral_finsetSum S (fun i _ ↦ cInt μ₃ ((read_ct hg i).mul (read_ct hg m))),
      Finset.sum_eq_single_of_mem m hm]
    · rfl
    · intro i _ hi
      erw [read_inner hg, ite_eq_right hi]
  have ident (f : Ω → ℝ) (hf : Continuous f) :
      (∫ U, f U * h U ∂μ₃) = ∑ m ∈ S, ∫ U, f U * readBlock g m U ∂μ₃ := by
    simp only [h, Finset.mul_sum]
    exact integral_finsetSum _ (fun m _ ↦ cInt _ (hf.mul (read_ct hg m)))
  have hb : 0 ≤ ∫ U, (g U - h U)^2 ∂μ₃ := integral_nonneg fun U ↦ sq_nonneg (g U - h U)
  simp_rw [sub_sq, mul_assoc] at hb
  have hsq : (∫ U, h U ^ 2 ∂μ₃) = ∫ U, h U * h U ∂μ₃ := by simp_rw [sq]
  rw [integral_add, integral_sub, integral_const_mul, hsq, ident g hg, ident h hh,
      Finset.sum_congr rfl hm] at hb
  · have he (m : Pattern) : (∫ U, g U * readBlock g m U ∂μ₃) =
        ∫ U, readBlock g m U ^ 2 ∂μ₃ := by
      simpa only [ite_true, sq] using (read_inner hg m m).symm
    simp_rw [he] at hb
    linarith
  all_goals exact cInt _ (by fun_prop)

/-- Eigenvalues of the unshifted plaquette polynomial on the bond, including
the single character dimension. -/
def eigen (m : Fin 13) : ℝ :=
  tiltPoly 13 m endpoint / (((m : ℝ) + 1) * tiltPoly 13 0 endpoint)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
-- Evaluate the ballot recurrence at its final three indices.
private lemma last_columns :
    ballot 0 10 = 0 ∧ ballot 0 11 = 0 ∧ ballot 0 12 = 0 ∧
    ballot 1 10 = 0 ∧ ballot 1 11 = 0 ∧ ballot 1 12 = 0 ∧
    ballot 2 10 = 0 ∧ ballot 2 11 = 0 ∧ ballot 2 12 = 0 ∧
    ballot 3 10 = 0 ∧ ballot 3 11 = 0 ∧ ballot 3 12 = 0 ∧
    ballot 4 10 = 0 ∧ ballot 4 11 = 0 ∧ ballot 4 12 = 0 ∧
    ballot 5 10 = 0 ∧ ballot 5 11 = 0 ∧ ballot 5 12 = 0 ∧
    ballot 6 10 = 0 ∧ ballot 6 11 = 0 ∧ ballot 6 12 = 0 ∧
    ballot 7 10 = 0 ∧ ballot 7 11 = 0 ∧ ballot 7 12 = 0 ∧
    ballot 8 10 = 0 ∧ ballot 8 11 = 0 ∧ ballot 8 12 = 0 ∧
    ballot 9 10 = 0 ∧ ballot 9 11 = 0 ∧ ballot 9 12 = 0 ∧
    ballot 10 10 = 1 ∧ ballot 10 11 = 0 ∧ ballot 10 12 = 0 ∧
    ballot 11 10 = 0 ∧ ballot 11 11 = 1 ∧ ballot 11 12 = 0 ∧
    ballot 12 10 = 11 ∧ ballot 12 11 = 0 ∧ ballot 12 12 = 1 := by
  repeat' constructor

set_option maxHeartbeats 6000000 in
-- Evaluate the thirteen rational coefficient inequalities.
set_option maxRecDepth 100000 in
theorem eigen_repeated (m : Fin 13) :
    eigen m ≤ (0.23527 : ℝ) ^ (m : ℕ) * (17 / 25) ^ ((m : ℕ) - 1) := by
  fin_cases m <;>
    norm_num [eigen, tiltPoly, endpoint, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab,
      Aperanton.SquareMeanOfSU2AtTheSecondWindow4D.ballot_tab_high, last_columns, Nat.factorial]

private lemma eigen_bound (m : Fin 13) : eigen m ≤ (0.23527 : ℝ) ^ (m : ℕ) :=
  (eigen_repeated m).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)))

def density (U : Ω) : ℝ := spatial U / ∫ V, spatial V ∂μ₃

/-- A single interacting density. The same configuration reads the test
and every plaquette. -/
def source (f : Ω → ℝ) (U : Ω) : ℝ :=
  density U * (f U - ∫ V, density V * f V ∂μ₃)

/-- The two occurrences of the test in this quadratic form are integrated
with the interacting spatial measure before projecting onto a common spin.
No orthogonality under that measure is required. -/
def mixedRow (f : Ω → ℝ) (m : Pattern) : ℝ :=
  ∫ U, source f U * (∫ V, blockKernel m U V * source f V ∂μ₃) ∂μ₃

private lemma read_eq {f : Ω → ℝ} (hf : Continuous f) (m : Pattern) :
    mixedRow f m = ∫ U, readBlock (source f) m U ^ 2 ∂μ₃ := by
  have hg : Continuous (source f) := (sp_ct.1.div_const _).mul (hf.sub continuous_const)
  simpa only [ite_true, sq, mixedRow, readBlock] using (read_inner hg m m).symm

/-- Any sublist of the temporal assignments in a mixed row, with all
occupied indices, including repeats, counted in the total degree. -/
theorem mixed_tail {f : Ω → ℝ} (hf : Continuous f) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) * mixedRow f m ≤
      0.23527 ^ N * ∫ U, (density U * (f U - ∫ V, density V * f V ∂μ₃)) ^ 2 ∂μ₃ := by
  classical
  have hg : Continuous (source f) := (sp_ct.1.div_const _).mul (hf.sub continuous_const)
  apply le_trans _ (mul_le_mul_of_nonneg_left (read_sum hg S) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [read_eq hf]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ ↦ sq_nonneg _)
  have hn (i : Fin 13) : 0 ≤ eigen i :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  refine (Finset.prod_le_prod₀ (fun e _ ↦ hn (m e)) (fun e _ ↦ eigen_bound (m e))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hS m hm)


/-- Each bit belongs to a link, not to an occurrence of a strand. Bits
outside the chosen axis will be integrated out of the mask average. -/
abbrev Bits := Link3D Λ → Bool

private def marked (i : Fin 3) (b : Bits) (e : Link3D Λ) : Prop :=
  e.2 = i ∧ b e = true

private instance decMarked (i : Fin 3) (b : Bits) (e : Link3D Λ) : Decidable (marked i b e) :=
  inferInstanceAs (Decidable (e.2 = i ∧ b e = true))

private def twist (i : Fin 3) (b : Bits) (V : Ω) : Ω :=
  fun e ↦ if marked i b e then V e else 1

private lemma twist_ct (i : Fin 3) (b : Bits) : Continuous (twist i b) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : marked i b e
  · simp only [twist, ite_eq_left h]
    exact continuous_apply _
  · simp only [twist, ite_eq_right h]
    exact continuous_const

def eraseMean (g : Ω → ℝ) (i : Fin 3) (b : Bits) (X : Ω) : ℝ :=
  ∫ V, g (X * twist i b V) ∂μ₃

/-- The two masked samples share the held field. The original normalized
spatial factor occurs on each copy. The test can already be centered. -/
theorem masked_squared_density (f : Ω → ℝ) (i : Fin 3) (b : Bits) :
    (∫ X, (eraseMean (fun Y ↦ density Y * f Y) i b X)^2 ∂μ₃) =
    ∫ X, ∫ U, ∫ V,
      (density (X * twist i b U) * f (X * twist i b U)) *
      (density (X * twist i b V) * f (X * twist i b V)) ∂μ₃ ∂μ₃ ∂μ₃ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  unfold eraseMean
  rw [sq]
  simp_rw [integral_const_mul, integral_mul_const]

private lemma erase_ct {g : Ω → ℝ} (hg : Continuous g) (i : Fin 3) (b : Bits) :
    Continuous (eraseMean g i b) :=
  continuous_integral_compact μ₃ (fun X V ↦ g (X * twist i b V))
    (hg.comp (continuous_fst.mul ((twist_ct i b).comp continuous_snd)))

private def survives (i : Fin 3) (b : Bits) (m : Pattern) : Prop :=
  ∀ e, marked i b e → m e = 0

private instance decSurvives (i : Fin 3) (b : Bits) (m : Pattern) :
    Decidable (survives i b m) :=
  inferInstanceAs (Decidable (∀ e, marked i b e → m e = 0))

set_option maxHeartbeats 850000 in
-- Disintegrate the double Haar integral over the erased sites.
private lemma erase_preserves {g : Ω → ℝ} (hg : Continuous g) {i : Fin 3} {b : Bits}
    {m : Pattern} (h : survives i b m) (X : Ω) :
    readBlock (eraseMean g i b) m X = readBlock g m X := by
  let _ : Measure.IsMulRightInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have hk (U V : Ω) : blockKernel m X (U * twist i b V) = blockKernel m X U := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : marked i b e
    · simp [oneSpin, h e he, spinChar_zero]
    · simp [twist, he]
  have hk' : Continuous (fun Y ↦ blockKernel m X Y) :=
    block_slice_ct m X
  unfold readBlock eraseMean
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_eq_const (Filter.Eventually.of_forall ?_)
    intro V
    have he := integral_mul_right_eq_self (μ := μ₃) (fun U ↦ blockKernel m X U * g U)
      (twist i b V)
    simp only [hk] at he
    exact he
  · exact cInt _ ((hk'.comp continuous_fst).mul
      (hg.comp (continuous_fst.mul ((twist_ct i b).comp continuous_snd))))

private lemma erase_shift (g : Ω → ℝ) (i : Fin 3) (b : Bits) (U V : Ω) :
    eraseMean g i b (U * twist i b V) = eraseMean g i b U := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have h (W : Ω) : twist i b (V * W) = twist i b V * twist i b W := by
    funext e
    by_cases he : marked i b e <;> simp [twist, he]
  have a := integral_mul_left_eq_self (μ := μ₃) (fun W ↦ g (U * twist i b W)) V
  simp only [h, ← mul_assoc] at a
  exact a

set_option maxHeartbeats 850000 in
-- Factor the spin projector at every marked site.
private lemma erase_vanishes {g : Ω → ℝ} (hg : Continuous g) {i : Fin 3} {b : Bits}
    {m : Pattern} (h : ¬ survives i b m) (X : Ω) :
    readBlock (eraseMean g i b) m X = 0 := by
  let _ : Measure.IsMulRightInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  unfold survives at h
  push Not at h
  obtain ⟨e, he, hn⟩ := h
  have hk : Continuous (fun Y ↦ blockKernel m X Y) :=
    block_slice_ct m X
  have hz (U : Ω) : (∫ V, blockKernel m X (U * twist i b V) ∂μ₃) = 0 := by
    let F (a : Link3D Λ) (v : SU2Group) :=
      oneSpin (m a) (X a) (U a * (if marked i b a then v else 1))
    have hF (a : Link3D Λ) : Continuous (F a) := by
      by_cases ha : marked i b a
      · simp only [F, ite_eq_left ha]
        exact continuous_const.mul ((continuous_spinChar _).comp
          (continuous_const.mul (continuous_const.mul continuous_id).inv))
      · simp only [F, ite_eq_right ha]
        exact continuous_const
    change (∫ V : Ω, ∏ a, F a (V a) ∂μ₃) = 0
    rw [sliceHaar3D, integral_fintype_pi_prod μH F hF]
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    have hn' : (m e : ℕ) ≠ 0 := fun h0 ↦ hn (Fin.ext h0)
    have hs := one_join (m e) 0 (X e) 1
    rw [ite_eq_right hn'] at hs
    have h0 (u : SU2Group) : oneSpin 0 u 1 = 1 := by simp [oneSpin, spinChar_zero]
    simp only [h0, mul_one] at hs
    simp only [F, ite_eq_left he]
    exact (integral_mul_left_eq_self (μ := μH) (oneSpin (m e) (X e)) (U e)).trans hs
  let G (V U : Ω) := blockKernel m X (U * twist i b V) * eraseMean g i b U
  have hG : Continuous (Function.uncurry G) :=
    (hk.comp (continuous_snd.mul ((twist_ct i b).comp continuous_fst))).mul
      ((erase_ct hg i b).comp continuous_snd)
  have hv (V : Ω) : (∫ U, G V U ∂μ₃) = readBlock (eraseMean g i b) m X := by
    have a := integral_mul_right_eq_self (μ := μ₃)
      (fun U ↦ blockKernel m X U * eraseMean g i b U) (twist i b V)
    simp only [erase_shift] at a
    exact a
  have hh : (∫ V, ∫ U, G V U ∂μ₃ ∂μ₃) = readBlock (eraseMean g i b) m X :=
    integral_eq_const (Filter.Eventually.of_forall hv)
  rw [← hh, integral_integral_swap (cInt ((μ₃).prod μ₃) hG)]
  simp_rw [G, integral_mul_const, hz, zero_mul, integral_zero]


private def keep : ℝ := 13 / 20

private def bitWeight (b : Bool) : ℝ := if b then 1 - keep ^ 3 else keep ^ 3

def maskWeight (b : Bits) : ℝ := ∏ e, bitWeight (b e)

private lemma mask_nn (b : Bits) : 0 ≤ maskWeight b := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  cases hb : b e <;> norm_num [bitWeight, keep]

private def rootShare (i : Fin 3) (m : Pattern) : ℝ :=
  ∏ e, if e.2 = i ∧ m e ≠ 0 then keep else 1

private lemma survive_mass (i : Fin 3) (m : Pattern) :
    ∑ b : Bits, (if survives i b m then maskWeight b else 0) = (rootShare i m)^3 := by
  classical
  let F (e : Link3D Λ) (x : Bool) := if e.2 = i ∧ x = true ∧ m e ≠ 0 then
    (0 : ℝ) else bitWeight x
  have e (b : Bits) :
      (if survives i b m then maskWeight b else 0) = ∏ e, F e (b e) := by
    split_ifs with hb
    · refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hn : ¬ (u.2 = i ∧ b u = true ∧ m u ≠ 0) :=
        fun ⟨hi, hu, hne⟩ ↦ hne (hb u ⟨hi, hu⟩)
      simp only [F, ite_eq_right hn]
    · unfold survives at hb
      push Not at hb
      obtain ⟨u, hu, hne⟩ := hb
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_left ⟨hu.1, hu.2, hne⟩)
  simp_rw [e]
  rw [← Fintype.prod_sum F, rootShare, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  by_cases hi : u.2 = i <;> by_cases hm : m u = 0 <;>
    simp [F, bitWeight, hi, hm]

private lemma cover (m : Pattern) :
    keep ^ (∑ e, (m e : ℕ)) ≤ (∑ i : Fin 3, (rootShare i m) ^ 3) / 3 := by
  have hk : 0 ≤ keep := by norm_num [keep]
  have hn (i : Fin 3) : 0 ≤ rootShare i m :=
    Finset.prod_nonneg fun _ _ ↦ by split <;> positivity
  have h : keep ^ (∑ e, (m e : ℕ)) ≤ ∏ i, rootShare i m := by
    rw [← Finset.prod_pow_eq_pow_sum]
    unfold rootShare
    rw [Finset.prod_comm]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hk _) fun e _ ↦ ?_
    by_cases h0 : m e = 0
    · simp [h0]
    · have hp : 1 ≤ (m e : ℕ) := Fin.pos_of_ne_zero h0
      simpa [h0] using pow_le_pow_of_le_one hk (by norm_num [keep] : keep ≤ 1) hp
  refine h.trans ?_
  rw [Fin.prod_univ_three, Fin.sum_univ_three, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hsum := add_nonneg (add_nonneg (hn 0) (hn 1)) (hn 2)
  nlinarith only [mul_nonneg hsum (sq_nonneg (rootShare 0 m - rootShare 1 m)),
    mul_nonneg hsum (sq_nonneg (rootShare 1 m - rootShare 2 m)),
    mul_nonneg hsum (sq_nonneg (rootShare 2 m - rootShare 0 m))]

private def along (i : Fin 3) (m : Pattern) :=
  ∑ e, if e.2 = i then (m e : ℕ) else 0

private lemma along_total (m : Pattern) :
    ∑ i, along i m = ∑ e, (m e : ℕ) := by
  unfold along
  rw [Finset.sum_comm]
  simp

private lemma along_share (i : Fin 3) (m : Pattern) :
    keep ^ along i m ≤ rootShare i m := by
  have hk : 0 ≤ keep := by norm_num [keep]
  unfold along rootShare
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hk _) fun e _ ↦ ?_
  by_cases he : e.2 = i
  · by_cases hm : m e = 0
    · simp [hm]
    · have hp : 1 ≤ (m e : ℕ) := Fin.pos_of_ne_zero hm
      simpa [he, hm] using pow_le_pow_of_le_one hk (by norm_num [keep] : keep ≤ 1) hp
  · simp [he]

private lemma slope_discrete (k : ℕ) :
    (1 + ((k : ℝ) - 13) * (keep ^ 3 - 1)) * (keep ^ 3) ^ 13 ≤ (keep ^ 3) ^ k := by
  by_cases h : k ≤ 14
  · interval_cases k <;> norm_num [keep]
  · have hi : (15 : ℝ) ≤ k := by exact_mod_cast (show 15 ≤ k by omega)
    apply le_trans _ (show (0 : ℝ) ≤ (keep ^ 3) ^ k from by unfold keep; positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold keep; positivity)
    unfold keep
    linarith

private lemma cover40 (m : Pattern) (hm : 40 = ∑ e, (m e : ℕ)) :
    (1.166 : ℝ) * keep ^ 40 ≤ (∑ i, (rootShare i m) ^ 3) / 3 := by
  have h (i : Fin 3) :
      (1 + ((along i m : ℝ) - 13) * (keep ^ 3 - 1)) * (keep ^ 3) ^ 13 ≤
        (rootShare i m) ^ 3 := by
    refine (slope_discrete _).trans ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by unfold keep; positivity) (along_share i m) _
  have t := (along_total m).trans hm.symm
  rw [Fin.sum_univ_three] at t
  have ht : (along 0 m : ℝ) + along 1 m + along 2 m = 40 := by exact_mod_cast t
  rw [Fin.sum_univ_three]
  have hs := add_le_add (add_le_add (h 0) (h 1)) (h 2)
  unfold keep at hs ⊢
  linarith only [ht, hs]

private def energy (g : Ω → ℝ) (m : Pattern) : ℝ :=
  ∫ X, readBlock g m X ^ 2 ∂μ₃

private def weightedEnergy (g : Ω → ℝ) (i : Fin 3) (b : Bits) : ℝ :=
  maskWeight b * ∫ X, eraseMean g i b X ^ 2 ∂μ₃

/-- Exact coverage in the Haar sum with every representation space present. -/
theorem mask_identity {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern) (i : Fin 3) :
    (∑ m ∈ S, (∏ e, if e.2 = i ∧ m e ≠ 0 then (13/20 : ℝ) else 1)^3 *
        ∫ X, readBlock g m X ^ 2 ∂μ₃) =
      ∑ b : Bits, maskWeight b * ∑ m ∈ S, ∫ X, readBlock (eraseMean g i b) m X ^ 2 ∂μ₃ := by
  classical
  change (∑ m ∈ S, (rootShare i m)^3 * energy g m) =
    ∑ b : Bits, maskWeight b * ∑ m ∈ S, energy (eraseMean g i b) m
  simp_rw [← survive_mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : survives i b m
  · simp only [ite_eq_left h, energy, erase_preserves hg h]
  · simp [h, energy, erase_vanishes hg h]


private lemma erase_axis {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern) (i : Fin 3) :
    ∑ m ∈ S, (rootShare i m)^3 * energy g m ≤ ∑ b : Bits, weightedEnergy g i b := by
  refine (mask_identity hg S i).le.trans ?_
  exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
    (read_sum (erase_ct hg i b) S) (mask_nn b)

/-- Squared norm after Haar replacement. The density is part of the argument
and is averaged together with the observable. -/
def subsetCost (g : Ω → ℝ) : ℝ :=
  (∑ i, ∑ b, weightedEnergy g i b) / 3

set_option maxHeartbeats 1200000 in
-- Finite mask sums and explicit numerical bounds for this projection.
private lemma subset_cover {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern) :
    ∑ m ∈ S, keep ^ (∑ e, (m e : ℕ)) * energy g m ≤ subsetCost g := by
  classical
  refine le_trans (Finset.sum_le_sum (fun m _ ↦ mul_le_mul_of_nonneg_right (cover m)
    (show 0 ≤ energy g m from integral_nonneg fun _ ↦ sq_nonneg _))) ?_
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ erase_axis hg S i) (by norm_num)

set_option maxHeartbeats 1200000 in
-- Finite mask sums and explicit numerical bounds for this projection.
/-- Averaging over each axis covers the full row, including repeated labels.
The inequality holds for the raw source and for the signed source. -/
theorem weighted_projection {g : Ω → ℝ} (hg : Continuous g) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) * (∫ X, readBlock g m X ^ 2 ∂μ₃) ≤
      (0.23527 / (13 / 20)) ^ N * subsetCost g := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subset_cover hg S) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ ↦ sq_nonneg _)
  have hn (j : Fin 13) : 0 ≤ eigen j :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  refine (Finset.prod_le_prod₀ (fun e _ ↦ hn (m e)) (fun e _ ↦ eigen_bound (m e))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  let d := ∑ e, (m e : ℕ)
  calc
    _ = (0.23527 / keep)^d * keep^d := by rw [← mul_pow, div_mul_cancel₀ _ (by norm_num [keep])]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num [keep]) (by norm_num [keep]) (hS m hm))
      (by unfold keep; positivity)

set_option maxHeartbeats 1600000 in
-- Finite mask sums and explicit numerical bounds for this projection.
/-- The discrete cost at the first omitted degree forty. Using the degree
in each axial direction gives a bound valid also for repeated labels. -/
theorem projection_forty {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern)
    (hS : ∀ m ∈ S, 40 ≤ ∑ e, (m e : ℕ)) :
    (1.166 : ℝ) * (∑ m ∈ S, (∏ e, eigen (m e)) * (∫ X, readBlock g m X ^ 2 ∂μ₃)) ≤
      (0.23527 / (13 / 20)) ^ 40 * subsetCost g := by
  classical
  have bound :
      ∑ m ∈ S, ((∑ i, (rootShare i m)^3) / 3) * energy g m ≤ subsetCost g := by
    unfold subsetCost
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ erase_axis hg S i) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [← mul_assoc, ← mul_assoc]
  let d := ∑ e, (m e : ℕ)
  let r : ℝ := 0.23527 / keep
  have hr : 0 ≤ r := by norm_num [r, keep]
  have hn (j : Fin 13) : 0 ≤ eigen j :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  have hi : (∏ e, eigen (m e)) ≤ r ^ d * keep ^ d := by
    refine (Finset.prod_le_prod₀ (fun e _ ↦ hn (m e)) (fun e _ ↦ eigen_bound (m e))).trans ?_
    rw [Finset.prod_pow_eq_pow_sum, ← mul_pow]
    unfold r
    rw [div_mul_cancel₀ _ (by norm_num [keep])]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ energy g m from integral_nonneg fun _ ↦ sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1.166)).trans ?_
  change 1.166 * (r ^ d * keep ^ d) ≤ r ^ 40 * _
  rcases (hS m hm).eq_or_lt with h | h
  · change 40 = d at h
    rw [← h, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cover40 m h) (pow_nonneg hr _)
  · have hl : r ^ d ≤ r ^ 41 :=
      pow_le_pow_of_le_one hr (by norm_num [r, keep]) h
    have ha : (1.166 : ℝ) * r ^ d ≤ r ^ 40 := by
      refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1.166)).trans ?_
      rw [pow_succ, mul_left_comm]
      exact mul_le_of_le_one_right (pow_nonneg hr _) (by norm_num [r, keep])
    rw [← mul_assoc]
    exact mul_le_mul ha (cover m) (by unfold keep; positivity) (pow_nonneg hr _)

theorem mixed_subset_tail {f : Ω → ℝ} (hf : Continuous f) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) * mixedRow f m ≤
      (0.23527 / (13 / 20)) ^ N * subsetCost (source f) := by
  have hg : Continuous (source f) := (sp_ct.1.div_const _).mul (hf.sub continuous_const)
  simp_rw [read_eq hf]
  exact weighted_projection hg N S hS

theorem raw_subset_tail {f : Ω → ℝ} (hf : Continuous f) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) *
      (∫ X, readBlock (fun V ↦ density V * f V) m X ^ 2 ∂μ₃) ≤
      (0.23527 / (13 / 20)) ^ N * subsetCost (fun V ↦ density V * f V) :=
  weighted_projection ((sp_ct.1.div_const _).mul hf) N S hS

open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_mem_center su2NegOne_mul_self
  charPlaq_negOne_mul)

private lemma spin_sign (m : ℕ) (u : SU2Group) :
    spinChar m (su2NegOne * u) = (-1 : ℝ)^m * spinChar m u := by
  induction m using Nat.twoStepInduction with
  | zero => simp [spinChar_zero]
  | one => simp [spinChar_one, charPlaq_negOne_mul]
  | more m h₀ h₁ =>
    rw [spinChar_add_two, charPlaq_negOne_mul, h₀, h₁, spinChar_add_two, pow_add, pow_succ]
    ring

private def stripe (i : Fin 3) (x : Site3D Λ) : SU2Group :=
  if (x i).val % 2 = 0 then 1 else su2NegOne

private lemma stripe_center (i : Fin 3) (x : Site3D Λ) (v : SU2Group) :
    v * stripe i x = stripe i x * v := by
  unfold stripe
  split
  · simp
  · exact Subgroup.mem_center_iff.mp su2NegOne_mem_center v

private lemma stripe_on_link (i : Fin 3) (U : Ω) (e : Link3D Λ) :
    gauge3D (stripe i) U e = if e.2 = i then su2NegOne * U e else U e := by
  have hi : su2NegOne⁻¹ = su2NegOne := inv_eq_of_mul_eq_one_right su2NegOne_mul_self
  rw [gauge3D, ← stripe_center, mul_assoc]
  by_cases h : e.2 = i
  · subst i
    rw [ite_eq_left rfl]
    have hp : ∀ z : ZMod (2*2), (z+1).val % 2 = 0 ↔ ¬ z.val % 2 = 0 := by decide
    unfold stripe shiftSite3D
    simp only [Function.update_self, hp]
    by_cases he : (e.1 e.2).val % 2 = 0 <;>
      simp [he, hi, Subgroup.mem_center_iff.mp su2NegOne_mem_center (U e)]
  · have he : stripe i (shiftSite3D e.1 e.2) = stripe i e.1 := by
      simp [stripe, shiftSite3D, Function.update_of_ne (Ne.symm h)]
    rw [ite_eq_right h, he, mul_inv_cancel, mul_one]

/-- Vertex-averaged spin block on the actual periodic side-four slice. -/
def physicalBlock (m : Pattern) (U V : Ω) : ℝ :=
  ∫ g, blockKernel m (gauge3D g U) V ∂siteHaar3D SU2Group Λ

/-- With a vertex projection in this slot, every axis has even degree.
The degree uses the full index on a repeated bond. -/
theorem odd_axis_vanishes (m : Pattern) (i : Fin 3) (U V : Ω)
    (ho : Odd (∑ e, if e.2 = i then (m e : ℕ) else 0)) :
    physicalBlock m U V = 0 := by
  let G := Site3D Λ → SU2Group
  let ν := siteHaar3D SU2Group Λ
  let a : G := stripe i
  let F : G → ℝ := fun g ↦ blockKernel m (gauge3D g U) V
  have neg (g : G) : F (g * a) = - F g := by
    have hg : g * a = a * g := funext fun x ↦ stripe_center i x (g x)
    have fac (e : Link3D Λ) :
        oneSpin (m e) (gauge3D (stripe i) (gauge3D g U) e) (V e) =
          (-1 : ℝ) ^ (if e.2 = i then (m e : ℕ) else 0) *
            oneSpin (m e) (gauge3D g U e) (V e) := by
      rw [stripe_on_link]
      split
      · unfold oneSpin
        rw [mul_assoc su2NegOne, spin_sign, mul_left_comm]
      · simp
    unfold F blockKernel
    rw [hg, gauge3D_mul]
    simp_rw [show a = stripe i from rfl, fac, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ho.neg_one_pow, neg_one_mul]
  let me : G ≃ᵐ G := (Homeomorph.mulRight a).toMeasurableEquiv
  have hmp : MeasurePreserving me ν ν := measurePreserving_siteHaar3D_mul_right SU2Group a
  have hs : (∫ g, F g ∂ν) = -(∫ g, F g ∂ν) := by
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    change (∫ g, F (g * a) ∂ν) = _
    simp_rw [neg, integral_neg]
  change (∫ g, F g ∂ν) = 0
  linarith only [hs]

/-- A fixed-cardinality subset is indexed by the base sites of its links.
At population 26 the erased subset has size 38. -/
def erasureBits (R : Finset (Site3D Λ)) : Bits := fun e ↦ decide (e.1 ∈ R)

def vacant (i : Fin 3) (m : Pattern) : Finset (Site3D Λ) :=
  Finset.univ.filter (fun x ↦ m (x,i) = 0)

def erasedMasks (l : ℕ) := (Finset.univ : Finset (Site3D Λ)).powersetCard l

theorem erasedMasks_card (l : ℕ) : (erasedMasks l).card = Nat.choose 64 l := by
  rw [erasedMasks, Finset.card_powersetCard, Finset.card_univ]
  have hc : Fintype.card (Site3D Λ) = 64 := by
    norm_num [Site3D, Fintype.card_pi, ZMod.card, Fin.prod_univ_three]
  rw [hc]

private lemma survivors_exact (i : Fin 3) (m : Pattern) (l : ℕ) :
    ((erasedMasks l).filter fun R ↦ survives i (erasureBits R) m) =
    (vacant i m).powersetCard l := by
  ext R
  simp only [erasedMasks, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_,hn⟩,hs⟩
    refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs (x,i) ⟨rfl, ?_⟩⟩,hn⟩
    exact decide_eq_true hx
  · rintro ⟨hs,hn⟩
    refine ⟨⟨Finset.subset_univ _,hn⟩,?_⟩
    rintro ⟨x,j⟩ ⟨hj,hx⟩
    change j = i at hj
    subst j
    exact (Finset.mem_filter.mp (hs (show x ∈ R from of_decide_eq_true hx))).2

set_option maxHeartbeats 1200000 in
-- Count the surviving subfamilies inside the sum over all masks.
/-- Exact sum with one count per physical mask, before division by
the population size. This applies to both the raw and centered sources. -/
theorem fixed_count_identity {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern)
    (i : Fin 3) (l : ℕ) :
    (∑ m ∈ S, (Nat.choose (vacant i m).card l : ℝ) *
      ∫ X, readBlock g m X ^ 2 ∂μ₃) =
    ∑ R ∈ erasedMasks l, ∑ m ∈ S, ∫ X,
      readBlock (eraseMean g i (erasureBits R)) m X ^ 2 ∂μ₃ := by
  classical
  rw [Finset.sum_comm (s := erasedMasks l)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h (R : Finset (Site3D Λ)) :
      energy (eraseMean g i (erasureBits R)) m =
        if survives i (erasureBits R) m then energy g m else 0 := by
    split_ifs with hs
    · simp only [energy, erase_preserves hg hs]
    · simp [energy, erase_vanishes hg hs]
  change _ * energy g m = ∑ R ∈ erasedMasks l, energy (eraseMean g i (erasureBits R)) m
  simp_rw [h]
  rw [← Finset.sum_filter, survivors_exact, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul]

set_option maxHeartbeats 1200000 in
-- Finite mask sums and explicit numerical bounds for this projection.
/-- Normalized population in one direction on the actual centered spatial law. -/
theorem fixed_count_wilson (f : Ω → ℝ) (hf : Continuous f) (S : Finset Pattern)
    (i : Fin 3) :
    (∑ m ∈ S, (Nat.choose (vacant i m).card 38 : ℝ) * mixedRow f m) /
        (Nat.choose 64 38 : ℝ) ≤
    (∑ R ∈ erasedMasks 38, ∫ X, eraseMean (source f) i (erasureBits R) X ^ 2 ∂μ₃) /
        (Nat.choose 64 38 : ℝ) := by
  have hg : Continuous (source f) := (sp_ct.1.div_const _).mul (hf.sub continuous_const)
  simp_rw [read_eq hf]
  rw [fixed_count_identity hg]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun R _ ↦
    read_sum (erase_ct hg i (erasureBits R)) S) (by positivity)

/-- Multiplicity for two normalized Peter-Weyl rows on one shared link.
The zero index is an allowed output, also when both inputs are nonzero. -/
def fusion (a b c : ℕ) : ℝ :=
  if c ≤ a+b ∧ a ≤ b+c ∧ b ≤ a+c ∧ (a+b+c)%2 = 0
    then ((a:ℝ)+1)*((b:ℝ)+1)/((c:ℝ)+1)
    else 0

set_option maxHeartbeats 6000000 in
-- Finite mask sums and explicit numerical bounds for this projection.
private lemma fusion_link (a b : Fin 5) (X Y : SU2Group) :
    oneSpin a X Y * oneSpin b X Y =
      ∑ j : Fin 13, fusion a b j * oneSpin j X Y := by
  let g := X * Y⁻¹
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ fusion a b k * oneSpin k X Y) 13]
  have h2 : spinChar 2 g = χ g * spinChar 1 g - spinChar 0 g := spinChar_add_two 0 g
  have h3 : spinChar 3 g = χ g * spinChar 2 g - spinChar 1 g := spinChar_add_two 1 g
  have h4 : spinChar 4 g = χ g * spinChar 3 g - spinChar 2 g := spinChar_add_two 2 g
  have h5 : spinChar 5 g = χ g * spinChar 4 g - spinChar 3 g := spinChar_add_two 3 g
  have h6 : spinChar 6 g = χ g * spinChar 5 g - spinChar 4 g := spinChar_add_two 4 g
  have h7 : spinChar 7 g = χ g * spinChar 6 g - spinChar 5 g := spinChar_add_two 5 g
  have h8 : spinChar 8 g = χ g * spinChar 7 g - spinChar 6 g := spinChar_add_two 6 g
  fin_cases a <;> fin_cases b <;>
    norm_num [fusion, oneSpin, Finset.sum_range_succ, ← show g = X * Y⁻¹ from rfl,
      h2, h3, h4, h5, h6, h7, h8, spinChar_zero, spinChar_one] <;> ring

abbrev SmallPattern := Link3D Λ → Fin 5

def expanded (a : SmallPattern) : Pattern := fun e ↦ (a e).castLE (by decide)

def multiplier (a b : SmallPattern) (m : Pattern) : ℝ := ∏ e, fusion (a e) (b e) (m e)

theorem fusion_kernel (a b : SmallPattern) (X Y : Ω) :
    blockKernel (expanded a) X Y * blockKernel (expanded b) X Y =
      ∑ m : Pattern, multiplier a b m * blockKernel m X Y := by
  classical
  let f (e : Link3D Λ) (k : Fin 13) := fusion (a e) (b e) k * oneSpin k (X e) (Y e)
  unfold multiplier blockKernel
  simp_rw [← Finset.prod_mul_distrib]
  change (∏ e, oneSpin (a e) (X e) (Y e) * oneSpin (b e) (X e) (Y e)) =
    ∑ m : Pattern, ∏ e, f e (m e)
  rw [← Fintype.prod_sum f]
  exact Finset.prod_congr rfl fun e _ ↦ fusion_link _ _ _ _

/-- Full unprojected squared block. Both copies have the actual degree-twelve
spatial density. Each copy uses one variable shared by both patterns. -/
def jointRaw (a b : SmallPattern) : ℝ :=
  ∫ X, density X * (∫ Y, blockKernel (expanded a) X Y *
    blockKernel (expanded b) X Y * density Y ∂μ₃) ∂μ₃

set_option maxHeartbeats 850000 in
-- Expand both spin projectors with the original spatial law.
theorem jointRaw_fusion (a b : SmallPattern) :
    jointRaw a b = ∑ m : Pattern, multiplier a b m *
      (∫ X, readBlock density m X ^ 2 ∂μ₃) := by
  classical
  have hd : Continuous density := sp_ct.1.div_const _
  have he (X : Ω) :
      (∫ Y, blockKernel (expanded a) X Y * blockKernel (expanded b) X Y *
        density Y ∂μ₃) =
      ∑ m : Pattern, multiplier a b m * readBlock density m X := by
    simp_rw [fusion_kernel, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, readBlock]
    · intro m _
      have hc : Continuous (fun Y ↦ blockKernel m X Y) :=
        block_slice_ct m X
      exact cInt _ (continuous_const.mul (hc.mul hd))
  unfold jointRaw
  simp_rw [he, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h := read_inner hd m m
    rw [ite_eq_left rfl] at h
    simp_rw [mul_left_comm (density _) (multiplier a b m), integral_const_mul, sq, h]
  · intro m _
    exact cInt _ (hd.mul (continuous_const.mul (read_ct hd m)))

/-- One oriented cut. Its exponent counts indices with their multiplicities. -/
def cutCount (i : Fin 3) (m : Pattern) : ℕ :=
  ∑ e, if e.2 = i ∧ (e.1 i).val = 3 then (m e : ℕ) else 0

def cutFlip (i : Fin 3) : Ω :=
  fun e ↦ if e.2 = i ∧ (e.1 i).val = 3 then su2NegOne else 1

private lemma flip_comm (i : Fin 3) (e : Link3D Λ) (u : SU2Group) :
    cutFlip i e * u = u * cutFlip i e := by
  unfold cutFlip
  split
  · exact (Subgroup.mem_center_iff.mp su2NegOne_mem_center u).symm
  · simp

private lemma flip_pair (i : Fin 3) (e f : Link3D Λ) (X Y : SU2Group) :
    cutFlip i e * X * (cutFlip i f * Y) =
      cutFlip i e * cutFlip i f * (X * Y) := by
  rw [mul_assoc, ← mul_assoc X, ← flip_comm i f X]
  simp only [mul_assoc]

private lemma flip_face (i : Fin 3) (X : Ω) (p : Plaquette3D Λ) :
    plaquetteHolonomy3D (cutFlip i * X) p = plaquetteHolonomy3D X p := by
  obtain ⟨x,⟨⟨a,b⟩,h⟩⟩ := p
  change a < b at h
  have hs (j k : Fin 3) (hne : j ≠ k) :
      cutFlip i (shiftSite3D x k,j) = cutFlip i (x,j) := by
    by_cases hj : j = i
    · subst j
      simp [cutFlip, shiftSite3D, Function.update_of_ne hne]
    · simp [cutFlip, hj]
  simp only [plaquetteHolonomy3D, Pi.mul_apply, hs a b h.ne, hs b a h.ne.symm]
  rw [mul_assoc _ _ (_ * X (x,b))⁻¹, ← mul_inv_rev, flip_pair, flip_pair,
    flip_comm i (x,b) (cutFlip i (x,a)), mul_inv_rev]
  let Z := cutFlip i (x,a) * cutFlip i (x,b)
  have hc (Y : SU2Group) : Z * Y = Y * Z := by
    unfold Z
    rw [mul_assoc, flip_comm i (x,b) Y, ← mul_assoc, flip_comm i (x,a) Y, mul_assoc]
  let A := X (x,a) * X (shiftSite3D x a,b)
  let D := X (x,b) * X (shiftSite3D x b,a)
  change Z * A * (D⁻¹ * Z⁻¹) = A * _ * _
  rw [← mul_assoc, mul_assoc Z, hc, mul_assoc _ Z, mul_inv_cancel, mul_one]
  unfold D
  rw [mul_inv_rev, ← mul_assoc]

theorem cut_density (i : Fin 3) (X : Ω) : density (cutFlip i * X) = density X := by
  unfold density
  apply congrArg (fun z ↦ z / ∫ V, spatial V ∂μ₃)
  unfold spatial
  apply Finset.prod_congr rfl
  intro p _
  simp only [Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D.sqChar, flip_face]

theorem cut_read (i : Fin 3) (m : Pattern) (g : Ω → ℝ) (X : Ω) :
    readBlock g m (cutFlip i * X) = (-1 : ℝ)^cutCount i m * readBlock g m X := by
  have he (Y : Ω) : blockKernel m (cutFlip i * X) Y =
      (-1 : ℝ)^cutCount i m * blockKernel m X Y := by
    unfold blockKernel cutCount
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [Pi.mul_apply, cutFlip, oneSpin]
    split
    · rw [mul_assoc su2NegOne, spin_sign, mul_left_comm]
    · simp
  unfold readBlock
  simp_rw [he, mul_assoc, integral_const_mul]

/-- Only an odd cut charge is killed. This includes the repeated-bond
multiplicity in this slot, independently of every other slot. -/
theorem odd_cut_mean (i : Fin 3) (m : Pattern) (g : Ω → ℝ) (ho : Odd (cutCount i m)) :
    ∫ X, density X * readBlock g m X ∂μ₃ = 0 := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have h := integral_mul_left_eq_self (μ := μ₃)
    (fun X ↦ density X * readBlock g m X) (cutFlip i)
  simp only [cut_density, cut_read, ho.neg_one_pow, neg_one_mul, mul_neg, integral_neg] at h
  linarith only [h]

theorem unequal_cut_product (i : Fin 3) (m n : Pattern) (f g : Ω → ℝ)
    (ho : Odd (cutCount i m + cutCount i n)) :
    ∫ X, density X * (readBlock f m X * readBlock g n X) ∂μ₃ = 0 := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have h := integral_mul_left_eq_self (μ := μ₃)
    (fun X ↦ density X * (readBlock f m X * readBlock g n X)) (cutFlip i)
  simp only [cut_density, cut_read, mul_mul_mul_comm ((-1:ℝ)^cutCount i m) _
    ((-1:ℝ)^cutCount i n), ← pow_add, ho.neg_one_pow, neg_one_mul, mul_neg, integral_neg] at h
  linarith only [h]

open Aperanton.WindingLinesAtTheSecondWindow4D (su2_integral_line_sq_le_second
  nodup_lineWalk_side_four)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)

private lemma twice_trace (g : SU2Group) : χ (g * g) = χ g ^ 2 - 2 := by
  have hc (v : SU2Group) : χ v = 2 * vec v 0 := SU2HotWitness.charPlaq_eq v
  have he : vec (g * g⁻¹) 0 = 1 := by
    rw [mul_inv_cancel]
    have hu := hc 1
    rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one] at hu
    linarith
  rw [hc, hc, hmul_vec]
  rw [hmul_vec, hinv_vec] at he
  have h : 2 * hmul (vec g) (vec g) 0 =
      (2 * vec g 0) ^ 2 - 2 * hmul (vec g) (hinv (vec g)) 0 := by
    simp [hmul, hinv]
    ring
  rw [h, he, mul_one]

/-- A double traversal is neutral under all cut flips. Its mean on the
degree-twelve spatial probability is strictly negative. -/
theorem double_line (s : Site3D Λ) (i : Fin 3) :
    (∫ X, density X * χ (walkVal (lineWalk s i 4) X * walkVal (lineWalk s i 4) X) ∂μ₃)
      ≤ -0.962 := by
  let f (X : Ω) := χ (walkVal (lineWalk s i 4) X)
  have hf : Continuous f :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal _)
  have h := su2_integral_line_sq_le_second (M := Λ) (fun _ ↦ by decide) (fun _ ↦ by decide)
    (β := endpoint) (by norm_num [endpoint]) (by norm_num [endpoint]) s i 4
    (nodup_lineWalk_side_four s i)
  let q := ∫ X, spatial X ∂μ₃
  have hq : 0 < q := by
    refine (integral_pos_iff_support_of_nonneg (fun V ↦ (compare_sp V).1.le)
      (cInt μ₃ sp_ct.1)).mpr ?_
    rw [show Function.support spatial = Set.univ from
      Set.eq_univ_of_forall fun V ↦ (compare_sp V).1.ne', measure_univ]
    exact zero_lt_one
  have h₁ : (∫ X, expSpatial X ∂μ₃) ≤ 1.0000002 * q := by
    unfold q
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) (cInt _ (continuous_const.mul sp_ct.1))
      fun X ↦ (compare_sp X).2.2
  have h₂ : (∫ X, f X ^ 2 * spatial X ∂μ₃) ≤ 1.038 * q := by
    calc
      _ ≤ ∫ X, f X ^ 2 * (1.0000002 * expSpatial X) ∂μ₃ :=
        integral_mono (cInt _ ((hf.pow 2).mul sp_ct.1))
          (cInt _ ((hf.pow 2).mul (continuous_const.mul sp_ct.2)))
          fun X ↦ mul_le_mul_of_nonneg_left (compare_sp X).2.1 (sq_nonneg _)
      _ = 1.0000002 * ∫ X, f X ^ 2 * expSpatial X ∂μ₃ := by
        simp_rw [mul_left_comm (f _ ^ 2) (1.0000002 : ℝ), integral_const_mul]
      _ ≤ 1.0000002 * ((1 + 3 * (3345 / 10000) ^ 4) * (1.0000002 * q)) :=
        mul_le_mul_of_nonneg_left (h.trans
          (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (by norm_num)
      _ ≤ _ := by linarith only [hq]
  have he (X : Ω) : density X * χ (walkVal (lineWalk s i 4) X *
      walkVal (lineWalk s i 4) X) = (f X ^ 2 * spatial X - 2 * spatial X) / q := by
    rw [twice_trace]
    change spatial X / q * (f X ^ 2 - 2) = _
    ring
  simp_rw [he]
  erw [integral_div, integral_sub (cInt _ ((hf.pow 2).mul sp_ct.1))
    (cInt _ (continuous_const.mul sp_ct.1)), integral_const_mul, div_le_iff₀ hq]
  change (∫ X, f X ^ 2 * spatial X ∂μ₃) - 2 * q ≤ -0.962 * q
  linarith only [h₂]

section CommonEdge

/-- Scalar character after joining oppositely oriented readings of b. -/
def joined (A b B : SU2Group) := χ ((A * b) * (b⁻¹ * B))

def repeated (A b B : SU2Group) := χ ((A * b) * (b⁻¹ * B)⁻¹)

/-- This difference is not the remainder after erasing b. -/
def halfDifference (A b B : SU2Group) := (joined A b B - repeated A b B) / 2

def edgeResidual (A b B : SU2Group) :=
  χ (A * b) * χ (b⁻¹ * B) - joined A b B / 2

private lemma two_traces (g h : SU2Group) :
    χ (g * h) + χ (g * h⁻¹) = χ g * χ h := by
  have hc (v : SU2Group) : χ v = 2 * vec v 0 := SU2HotWitness.charPlaq_eq v
  simp only [hc, hmul_vec, hinv_vec]
  simp [hmul, hinv]
  ring

theorem directed_join (A b B : SU2Group) :
    joined A b B = χ (A * B) ∧ repeated A b B = χ (A * b * B⁻¹ * b) ∧
    edgeResidual A b B = repeated A b B + joined A b B / 2 ∧
    halfDifference A b B = 3/4 * joined A b B - edgeResidual A b B / 2 := by
  have ht : joined A b B + repeated A b B = χ (A * b) * χ (b⁻¹ * B) :=
    two_traces _ _
  refine ⟨by simp [joined, mul_assoc], by simp [repeated, mul_inv_rev, mul_assoc], ?_, ?_⟩
  · unfold edgeResidual
    linarith only [ht]
  · unfold halfDifference edgeResidual
    linarith only [ht]

private lemma chi_pair (A B : SU2Group) :
    (∫ b, χ (b * A) * χ (b * B⁻¹) ∂μH) = χ (A * B) / 2 := by
  have h := spin_join 1 1 A⁻¹ B
  have hs : χ (A⁻¹ * B⁻¹) = χ (A * B) := by
    rw [← mul_inv_rev, chi_inv, chi_mul_comm]
  simp only [ite_true, spinChar_one, inv_inv, hs, Nat.cast_one, one_add_one_eq_two] at h
  exact h

theorem common_edge_haar (A B : SU2Group) :
    (∫ b, edgeResidual A b B ∂μH) = 0 ∧
    (∫ b, halfDifference A b B ∂μH) = 3/4 * χ (A * B) := by
  have hinv (b : SU2Group) : χ (b⁻¹ * B) = χ (b * B⁻¹) := by
    rw [chi_mul_comm, ← chi_inv (B * b⁻¹), mul_inv_rev, inv_inv]
  have h (b : SU2Group) : edgeResidual A b B =
      χ (b * A) * χ (b * B⁻¹) - χ (A * B) / 2 := by
    rw [edgeResidual, (directed_join A b B).1, hinv, chi_mul_comm A b]
  have hc := (continuous_chi_mul A).mul (continuous_chi_mul B⁻¹)
  have he : (∫ b, edgeResidual A b B ∂μH) = 0 := by
    simp_rw [h]
    erw [integral_sub (cInt _ hc) (integrable_const _), chi_pair]
    simp
  refine ⟨he, ?_⟩
  have hd (b : SU2Group) : halfDifference A b B =
      3/4 * χ (A * B) - edgeResidual A b B / 2 := by
    rw [(directed_join A b B).2.2.2, (directed_join A b B).1]
  have hr : Continuous (fun b ↦ edgeResidual A b B) := by
    simp_rw [h]
    exact hc.sub continuous_const
  simp_rw [hd]
  rw [integral_sub (integrable_const _) (cInt _ (hr.div_const 2)), integral_div, he]
  simp

private lemma chi_power_two : (∫ b, χ b ^ 2 ∂μH) = 1 := by
  simpa only [spinChar_one, sq] using integral_spinChar_mul_self 1

private lemma chi_cost (X : SU2Group) (c d : ℝ) :
    (∫ Z, (c * χ X * χ Z + d * χ (X * Z)) ^ 2 ∂μH) =
      (c ^ 2 + c*d) * χ X ^ 2 + d ^ 2 := by
  have hc := continuous_charPlaq SU2Group su2FundRep
  have hg := continuous_chi_mul X
  have hm : (∫ Z, χ (Z * X) * χ Z ∂μH) = χ X / 2 := by
    simpa only [inv_one, mul_one] using chi_pair X 1
  have hq : (∫ Z, χ (Z * X) ^ 2 ∂μH) = 1 :=
    (integral_mul_right_eq_self (μ := μH) (fun Z ↦ χ Z ^ 2) X).trans chi_power_two
  have e (Z : SU2Group) : (c * χ X * χ Z + d * χ (X * Z)) ^ 2 =
      ((c * χ X)^2 * χ Z^2 + d^2 * χ (Z * X)^2) +
        (2*c*d*χ X) * (χ (Z * X) * χ Z) := by
    rw [chi_mul_comm X Z]
    ring
  simp_rw [e]
  have h₁ := cInt μH ((continuous_const (y := (c*χ X)^2)).mul (hc.pow 2))
  have h₂ := cInt μH ((continuous_const (y := d^2)).mul (hg.pow 2))
  erw [integral_add (h₁.add h₂) (cInt _ (continuous_const.mul (hg.mul hc))),
    integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul,
    chi_power_two, hm, hq]
  ring

private lemma two_paths (b : SU2Group) (c d : ℝ) :
    (∫ A, ∫ B, (c * χ (A*b) * χ (b⁻¹*B) + d * joined A b B)^2 ∂μH ∂μH) =
      c^2+c*d+d^2 := by
  have e (A : SU2Group) :
      (∫ B, (c * χ (A*b) * χ (b⁻¹*B) + d * joined A b B)^2 ∂μH) =
        (c^2+c*d) * χ (A*b)^2 + d^2 :=
    (integral_mul_left_eq_self (μ := μH)
      (fun Z ↦ (c * χ (A*b) * χ Z + d * χ ((A*b)*Z))^2) b⁻¹).trans (chi_cost _ _ _)
  have hq : (∫ A, χ (A*b)^2 ∂μH) = 1 :=
    (integral_mul_right_eq_self (μ := μH) (fun Z ↦ χ Z ^ 2) b).trans chi_power_two
  simp_rw [e]
  erw [integral_add (cInt _ (continuous_const.mul ((continuous_chi_mul b).pow 2)))
    (integrable_const _), integral_const_mul, hq]
  simp

/-- The same b occurs in both words. For fixed b, the two private
paths are Haar in the two remaining variables. Both squares cost 3/4. -/
theorem same_bond_two_norms (b : SU2Group) :
    (∫ A, ∫ B, edgeResidual A b B ^ 2 ∂μH ∂μH) = 3/4 ∧
    (∫ A, ∫ B, halfDifference A b B ^ 2 ∂μH ∂μH) = 3/4 := by
  have hx (A B : SU2Group) : edgeResidual A b B =
      1 * χ (A*b) * χ (b⁻¹*B) + (-1/2) * joined A b B := by
    unfold edgeResidual
    ring
  have hy (A B : SU2Group) : halfDifference A b B =
      (-1/2) * χ (A*b) * χ (b⁻¹*B) + 1 * joined A b B := by
    rw [(directed_join A b B).2.2.2, edgeResidual]
    ring
  simp_rw [hx, hy, two_paths]
  norm_num

/-- In the product Haar fiber one chosen private link can occur in
either orientation. Left and right factors are held fixed. -/
def orient (s : Bool) (L R u : SU2Group) :=
  L * (if s then u⁻¹ else u) * R

private lemma oriented_haar (s : Bool) (L R : SU2Group) (F : SU2Group → ℝ) :
    (∫ u, F (orient s L R u) ∂μH) = ∫ u, F u ∂μH := by
  have h := (integral_mul_left_eq_self (μ := μH) (fun x ↦ F (x*R)) L).trans
    (integral_mul_right_eq_self (μ := μH) F R)
  cases s
  · exact h
  · exact (integral_inv_eq_self (fun x ↦ F (L*x*R)) μH).trans h

/-- Two separate private variables and one common link b. The maps allow
arbitrary fixed words on both sides of each private variable. -/
theorem two_private_haar (s t : Bool) (L R M N b : SU2Group) :
    (∫ u, ∫ v, edgeResidual (orient s L R u) b (orient t M N v) ^ 2 ∂μH ∂μH) = 3/4 := by
  have h (u : SU2Group) :
      (∫ v, edgeResidual (orient s L R u) b (orient t M N v) ^ 2 ∂μH) =
        ∫ B, edgeResidual (orient s L R u) b B ^ 2 ∂μH :=
    oriented_haar t M N (fun B ↦ edgeResidual (orient s L R u) b B ^ 2)
  simp_rw [h]
  exact (oriented_haar s L R (fun A ↦ ∫ B, edgeResidual A b B ^ 2 ∂μH)).trans
    (same_bond_two_norms b).1

/-- Actual centered integral. The spatial Wilson weight stays inside
each integral. Every word is evaluated on the same configuration. -/
theorem spatial_center (x y : Ω → ℝ) (hx : Continuous x) (hy : Continuous y) :
    (∫ V, source x V * y V ∂μ₃) =
      covariance μ₃ spatial x y / (∫ V, spatial V ∂μ₃)^2 := by
  let q := ∫ V, spatial V ∂μ₃
  let a := ∫ V, x V * spatial V ∂μ₃
  have hmean : (∫ V, density V * x V ∂μ₃) = a / q := by
    unfold a q density
    simp_rw [div_mul_eq_mul_div, mul_comm (spatial _) (x _), integral_div]
  have h (V : Ω) : source x V * y V =
      (q * (x V * y V * spatial V) - a * (y V * spatial V)) / q^2 := by
    rw [source, hmean]
    change spatial V / q * (x V - a / q) * y V = _
    simp only [div_eq_mul_inv]
    by_cases hq : q = 0
    · simp [hq]
    field_simp
  simp_rw [h]
  erw [integral_div, integral_sub (cInt _ (continuous_const.mul ((hx.mul hy).mul sp_ct.1)))
    (cInt _ (continuous_const.mul (hy.mul sp_ct.1))), integral_const_mul, integral_const_mul]
  rfl

theorem edge_spatial_orders (A b B : Ω → SU2Group)
    (hA : Continuous A) (hb : Continuous b) (hB : Continuous B) :
    let x := fun V ↦ χ (A V * b V)
    let y := fun V ↦ edgeResidual (A V) (b V) (B V)
    (∫ V, source x V * y V ∂μ₃)^2 + (∫ V, source y V * x V ∂μ₃)^2 =
      2 * (covariance μ₃ spatial x y)^2 / (∫ V, spatial V ∂μ₃)^4 := by
  intro x y
  have hc := continuous_charPlaq SU2Group su2FundRep
  have hx : Continuous x := hc.comp (hA.mul hb)
  have hy : Continuous y := (hx.mul (hc.comp (hb.inv.mul hB))).sub
    ((hc.comp ((hA.mul hb).mul (hb.inv.mul hB))).div_const 2)
  have hs : covariance μ₃ spatial y x = covariance μ₃ spatial x y := by
    unfold covariance
    simp_rw [mul_comm (y _) (x _)]
    ring
  rw [spatial_center x y hx hy, spatial_center y x hy hx, hs]
  ring

/-- Every entry uses the same positive normalization of the 192 actual
polynomial spatial factors. -/
theorem common_probability :
    0 < (∫ V, spatial V ∂μ₃) ∧ (∫ V, density V ∂μ₃) = 1 := by
  have hq : 0 < (∫ V, spatial V ∂μ₃) := by
    refine (integral_pos_iff_support_of_nonneg (fun V ↦ (compare_sp V).1.le)
      (cInt μ₃ sp_ct.1)).mpr ?_
    rw [show Function.support spatial = Set.univ from
      Set.eq_univ_of_forall fun V ↦ (compare_sp V).1.ne', measure_univ]
    exact zero_lt_one
  refine ⟨hq, ?_⟩
  unfold density
  rw [integral_div, div_self hq.ne']

def squareSum {I : Type} [Fintype I] (f : I → Ω → ℝ) : ℝ :=
  ∑ i, ∑ j, (∫ V, source (f i) V * f j V ∂μ₃)^2

theorem squareSum_eq {I : Type} [Fintype I] {f : I → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    squareSum f = charge μ₃ spatial f / (∫ V, spatial V ∂μ₃)^4 := by
  unfold squareSum charge
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spatial_center (f i) (f j) (hf i) (hf j), div_pow, ← pow_mul]

/-- The two lists are evaluated on one Wilson field. The same inequality
covers every column on the other side, without any disjointness condition
on the two functions. The joint sum includes both orders. -/
theorem common_law_joint (s t : ℝ) {J K : Type} [Fintype J] [Fintype K]
    {f : J → Ω → ℝ} {g : K → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (s * t) * squareSum (Sum.elim f g) ≤
      (s+t) * t * squareSum f + (s+t) * s * squareSum g := by
  have hfg (x : J ⊕ K) : Continuous (Sum.elim f g x) := by
    cases x with
    | inl j => exact hf j
    | inr k => exact hg k
  rw [squareSum_eq hfg, squareSum_eq hf, squareSum_eq hg,
    ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (joint_charge s t hf hg) (by positivity)

theorem unequal_cut_centered (i : Fin 3) (m n : Pattern) (f g : Ω → ℝ)
    (ho : Odd (cutCount i m + cutCount i n)) :
    ∫ X, source (readBlock f m) X * readBlock g n X ∂μ₃ = 0 := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have h := integral_mul_left_eq_self (μ := μ₃)
    (fun X ↦ source (readBlock f m) X * readBlock g n X) (cutFlip i)
  have v := integral_mul_left_eq_self (μ := μ₃)
    (fun X ↦ density X * readBlock f m X) (cutFlip i)
  have he (X : Ω) :
      source (readBlock f m) (cutFlip i * X) =
        (-1 : ℝ)^cutCount i m * source (readBlock f m) X := by
    have hm : (-1 : ℝ)^cutCount i m * (∫ V, density V * readBlock f m V ∂μ₃) =
        ∫ V, density V * readBlock f m V ∂μ₃ := by
      simp only [cut_density, cut_read, mul_left_comm (density _) ((-1:ℝ)^cutCount i m),
        integral_const_mul] at v
      exact v
    unfold source
    rw [cut_density, cut_read, mul_left_comm ((-1:ℝ)^cutCount i m) (density X),
      mul_sub ((-1:ℝ)^cutCount i m), hm]
  simp only [he, cut_read, mul_mul_mul_comm ((-1:ℝ)^cutCount i m) _
    ((-1:ℝ)^cutCount i n), ← pow_add, ho.neg_one_pow, neg_one_mul, integral_neg] at h
  linarith only [h]


/-- The charge on one oriented shortened cycle in both slot orders,
using the upper multiplicity 20. The square on the right is the
contribution of its mean to the length-six part of the vacuum. -/
theorem short_trade (x : ℝ) :
    40 * fundamental ^ 12 * ((1:ℝ)/2 * |x| + 0.113)^2 ≤
      40 * 0.23527 ^ 12 * 0.01505 + 0.0112 * (fundamental ^ 6 * x^2) := by
  have h : ((1:ℝ)/2 * |x| + 0.113)^2 ≤ 1.65 * x^2 + 0.01505 := by
    have hq : |x|^2 = x^2 := sq_abs x
    nlinarith only [hq, sq_nonneg (2800 * |x| - 113)]
  have hp : 0 ≤ fundamental := by linarith [fundamental_window.1]
  have h₆ := pow_le_pow_left₀ hp fundamental_window.2 6
  have h₁₂ := pow_le_pow_left₀ hp fundamental_window.2 12
  have hl : 40 * fundamental ^ 6 * 1.65 ≤ 0.0112 := by
    norm_num at h₆ ⊢
    linarith only [h₆]
  have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ fundamental ^ 6 * x^2 by positivity)
  have hk := mul_le_mul_of_nonneg_left h (show 0 ≤ 40 * fundamental ^ 12 by positivity)
  linear_combination hk + hm + 40 * 0.01505 * h₁₂

/-- The original four-period excess factor pays the varying slope even
after the two mixed orders have been included by common_law_joint. -/
theorem four_period_trade (z : ℝ) :
    102262 * 10100 * (0.00849365 + 0.0112*z^2) + 102262 * 92162 * 0.0101^2 <
      92162 * 10100 * (0.0081264 * (1.1382 + 0.7*z^2)^2 - 0.00006939) := by
  nlinarith only [sq_nonneg z, sq_nonneg (z^2)]

/-- Positivity and the quotient in the source normalization. -/
theorem endpoint_ratio :
    0 < taylorTotal (12223/25000) (boxFull4D 2) ∧
    (taylorTotal (12223/25000) (boxHalf4D 2)^2 /
      taylorTotal (12223/25000) (boxFull4D 2) ≤ 3176/3125 ↔ 0 ≤ credit) := by
  have hp := (taylorTotal_error (show |(12223/25000 : ℝ)| ≤ 1/2 by norm_num)
    (boxFull4D 2)).1
  refine ⟨hp, ?_⟩
  rw [div_le_iff₀ hp, show (3176/3125:ℝ) = 1.01632 by norm_num, endpoint_sign]

/-- The two orders at each neutral support, including the smaller
multiplicity on the second class. The two sets of means are independent
arguments. The estimate holds for their actual correlated values. -/
theorem neutral_trade (x : Fin 1152 → ℝ) (y : Fin 256 → ℝ) :
    (∑ i, 40 * fundamental ^ 12 * ((1:ℝ)/2 * |x i| + 0.113)^2) +
      (∑ i, 36 * fundamental ^ 12 * ((1:ℝ)/2 * |y i| + 0.113)^2) ≤
    0.000023934748 + 0.0112 *
      ((∑ i, fundamental ^ 6 * (x i)^2) + ∑ i, fundamental ^ 6 * (y i)^2) := by
  have h (z : ℝ) :
      36 * fundamental ^ 12 * ((1:ℝ)/2 * |z| + 0.113)^2 ≤
      36 * 0.23527 ^ 12 * 0.01505 + 0.0112 * (fundamental ^ 6 * z^2) := by
    have hz : 0 ≤ fundamental ^ 6 * z^2 := by positivity
    linear_combination 0.9 * short_trade z + 0.00112 * hz
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ short_trade (x i)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (y i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_ofNat] at a b ⊢
  linarith only [a,b]

end CommonEdge

end SharedHaar

end

end Aperanton.WilsonHaarContraction4D

#print axioms Aperanton.WilsonHaarContraction4D.integral_row
#print axioms Aperanton.WilsonHaarContraction4D.integral_eq_contract
#print axioms Aperanton.WilsonHaarContraction4D.read_polynomial
#print axioms Aperanton.WilsonHaarContraction4D.taylorTotal_eq_contract
#print axioms Aperanton.WilsonHaarContraction4D.endpoint_difference
#print axioms Aperanton.WilsonHaarContraction4D.endpoint_sign
#print axioms Aperanton.WilsonHaarContraction4D.face_moment
#print axioms Aperanton.WilsonHaarContraction4D.fundamental_window
#print axioms Aperanton.WilsonHaarContraction4D.separate_prices
#print axioms Aperanton.WilsonHaarContraction4D.charge_le
#print axioms Aperanton.WilsonHaarContraction4D.joint_charge
#print axioms Aperanton.WilsonHaarContraction4D.ordered_four_walks
#print axioms Aperanton.WilsonHaarContraction4D.periodic_floor
#print axioms Aperanton.WilsonHaarContraction4D.walkBlock_full
#print axioms Aperanton.WilsonHaarContraction4D.mixed_tail
#print axioms Aperanton.WilsonHaarContraction4D.eigen_repeated
#print axioms Aperanton.WilsonHaarContraction4D.mask_identity
#print axioms Aperanton.WilsonHaarContraction4D.masked_squared_density
#print axioms Aperanton.WilsonHaarContraction4D.weighted_projection
#print axioms Aperanton.WilsonHaarContraction4D.projection_forty
#print axioms Aperanton.WilsonHaarContraction4D.mixed_subset_tail
#print axioms Aperanton.WilsonHaarContraction4D.raw_subset_tail
#print axioms Aperanton.WilsonHaarContraction4D.odd_axis_vanishes
#print axioms Aperanton.WilsonHaarContraction4D.erasedMasks_card
#print axioms Aperanton.WilsonHaarContraction4D.fixed_count_identity
#print axioms Aperanton.WilsonHaarContraction4D.fixed_count_wilson
#print axioms Aperanton.WilsonHaarContraction4D.fusion_kernel
#print axioms Aperanton.WilsonHaarContraction4D.jointRaw_fusion
#print axioms Aperanton.WilsonHaarContraction4D.cut_density
#print axioms Aperanton.WilsonHaarContraction4D.cut_read
#print axioms Aperanton.WilsonHaarContraction4D.odd_cut_mean
#print axioms Aperanton.WilsonHaarContraction4D.unequal_cut_product
#print axioms Aperanton.WilsonHaarContraction4D.double_line
#print axioms Aperanton.WilsonHaarContraction4D.directed_join
#print axioms Aperanton.WilsonHaarContraction4D.common_edge_haar
#print axioms Aperanton.WilsonHaarContraction4D.same_bond_two_norms
#print axioms Aperanton.WilsonHaarContraction4D.two_private_haar
#print axioms Aperanton.WilsonHaarContraction4D.spatial_center
#print axioms Aperanton.WilsonHaarContraction4D.edge_spatial_orders
#print axioms Aperanton.WilsonHaarContraction4D.common_probability
#print axioms Aperanton.WilsonHaarContraction4D.squareSum_eq
#print axioms Aperanton.WilsonHaarContraction4D.common_law_joint
#print axioms Aperanton.WilsonHaarContraction4D.unequal_cut_centered
#print axioms Aperanton.WilsonHaarContraction4D.short_trade
#print axioms Aperanton.WilsonHaarContraction4D.four_period_trade
#print axioms Aperanton.WilsonHaarContraction4D.endpoint_ratio
#print axioms Aperanton.WilsonHaarContraction4D.neutral_trade
#print axioms Aperanton.WilsonHaarContraction4D.full_trial
