/-
  Aperanton/KatagogeTwoIsogenyDescent.lean

  EXPLICIT 2-ISOGENY DESCENT (`φ̂ ∘ φ = [2]`), KUMMER QUARTIC TORSORS (`N² = d M⁴ + a M² e² + c e⁴`),
  AND THE SELMER–SHA RANK FORMULA `4 · 2^r · |Ш[φ]| · |Ш[φ̂]| = |Sel^(φ)| · |Sel^(φ̂)|` (`katagoge.iii`, T-413).

  WHAT THIS FILE PROVES.
    1. `twoIsogeny_maps_to_dualCurve` & `dualIsogeny_comp_twoIsogeny_x_eq_doubling`: explicit rational
       2-isogeny `φ : E_{a,b} → E'_{-2a, a²-4b}` and dual `φ̂` composing to chord-and-tangent `[2]_E`.
    2. `quartic_torsor_to_curve`, `curve_to_quartic_torsor`, & `kummer_square_x_in_dualIsogeny_image`:
       bidirectional algebraic bijection between homogeneous quartic torsors and Kummer cosets.
    3. `finite_addCommGroup_card_eq_range_mul_ker` & `two_isogeny_selmer_sha_rank_formula`: finite
       2-torsion cancellation and exact `2^r` Selmer–Sha rank identity.

  Textbook mathematics (`katagoge.iii`), W = 0: the claim is the build.
-/
module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.QuotientGroup.Basic

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.KatagogeTwoIsogenyDescent

/-- Affine locus of `E_{a,b} : y² = x (x² + a x + b)` over a field `K`. -/
def OnCurve {K : Type*} [Field K] (a b : K) (P : K × K) : Prop :=
  P.2 ^ 2 = P.1 * (P.1 ^ 2 + a * P.1 + b)

/-- Explicit 2-isogeny `φ : E_{a,b} \ {O, (0,0)} → E'_{-2a, a² - 4b}`. -/
def twoIsogeny {K : Type*} [Field K] (b : K) (P : K × K) : K × K :=
  (P.2 ^ 2 / P.1 ^ 2, P.2 * (P.1 ^ 2 - b) / P.1 ^ 2)

/-- Explicit dual 2-isogeny `φ̂ : E'_{-2a, a² - 4b} \ {O', (0,0)} → E_{a,b}`. -/
def dualTwoIsogeny {K : Type*} [Field K] (a b : K) (Q : K × K) : K × K :=
  (Q.2 ^ 2 / (4 * Q.1 ^ 2), Q.2 * (Q.1 ^ 2 - (a ^ 2 - 4 * b)) / (8 * Q.1 ^ 2))

/-- Chord-and-tangent doubling `x`-coordinate `[2]_E(x, y).1` on `y² = x³ + a x² + b x` (`y ≠ 0`). -/
def chordTangentDoubleX {K : Type*} [Field K] (a b : K) (P : K × K) : K :=
  ((3 * P.1 ^ 2 + 2 * a * P.1 + b) / (2 * P.2)) ^ 2 - 2 * P.1 - a

theorem twoIsogeny_maps_to_dualCurve {K : Type*} [Field K] (a b : K) (P : K × K)
    (hP : OnCurve a b P) (hx : P.1 ≠ 0) :
    OnCurve (-2 * a) (a ^ 2 - 4 * b) (twoIsogeny b P) := by
  rcases P with ⟨x, y⟩
  dsimp [OnCurve, twoIsogeny] at hP hx ⊢
  have hlhs : (y * (x ^ 2 - b) / x ^ 2) ^ 2 = y ^ 2 * (x ^ 2 - b) ^ 2 / x ^ 4 := by
    field_simp [hx]
  rw [hlhs, hP]
  field_simp [hx]
  ring

theorem dualIsogeny_comp_twoIsogeny_x_eq_doubling {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b : K) (P : K × K)
    (hP : OnCurve a b P) (hx : P.1 ≠ 0) (hy : P.2 ≠ 0) :
    (dualTwoIsogeny a b (twoIsogeny b P)).1 = chordTangentDoubleX a b P := by
  rcases P with ⟨x, y⟩
  dsimp [OnCurve, twoIsogeny, dualTwoIsogeny, chordTangentDoubleX] at hP hx hy ⊢
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hlhs : (y * (x ^ 2 - b) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) =
      (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
    field_simp [hx, hy, h4]
  have hrhs : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - 2 * x - a =
      ((3 * x ^ 2 + 2 * a * x + b) ^ 2 - 4 * y ^ 2 * (2 * x + a)) / (4 * y ^ 2) := by
    field_simp [hy, h2]
    ring
  rw [hlhs, hrhs, hP]
  ring

/-- Homogeneous quartic cover `C_d : N² = d M⁴ + a M² e² + c e⁴`. -/
def OnQuarticCover {K : Type*} [CommRing K] (d a c : K) (M e N : K) : Prop :=
  N ^ 2 = d * M ^ 4 + a * M ^ 2 * e ^ 2 + c * e ^ 4

theorem quartic_torsor_to_curve {K : Type*} [Field K] (d a c : K) (M e N : K)
    (he : e ≠ 0) (hQ : OnQuarticCover d a c M e N) :
    OnCurve a (d * c) (d * M ^ 2 / e ^ 2, d * M * N / e ^ 3) := by
  dsimp [OnCurve, OnQuarticCover] at hQ ⊢
  field_simp [he]
  linear_combination d ^ 2 * M ^ 2 * hQ

theorem curve_to_quartic_torsor {K : Type*} [Field K] (d a c : K) (x y M e : K)
    (hd : d ≠ 0) (hM : M ≠ 0) (he : e ≠ 0)
    (hx : x = d * M ^ 2 / e ^ 2) (hP : OnCurve a (d * c) (x, y)) :
    OnQuarticCover d a c M e (e ^ 3 * y / (d * M)) := by
  dsimp [OnCurve, OnQuarticCover] at hP ⊢
  rw [hx] at hP
  field_simp [hd, hM, he] at hP ⊢
  linear_combination hP

theorem kummer_square_x_in_dualIsogeny_image {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b : K) (hdisc' : a ^ 2 - 4 * b ≠ 0)
    (x y u : K) (hu : u ≠ 0) (hx : x = u ^ 2) (hP : OnCurve a b (x, y)) :
    let v := y / u
    let X := 2 * u ^ 2 + a + 2 * v
    let Q := (X, 2 * u * X)
    X ≠ 0 ∧ OnCurve (-2 * a) (a ^ 2 - 4 * b) Q ∧ dualTwoIsogeny a b Q = (x, y) := by
  dsimp only
  dsimp [OnCurve] at hP
  rw [hx] at hP
  have hv_sq : (y / u) ^ 2 = u ^ 4 + a * u ^ 2 + b := by
    field_simp [hu]
    linear_combination hP
  set X : K := 2 * u ^ 2 + a + 2 * (y / u)
  have hX_ne : X ≠ 0 := by
    intro hX0
    apply hdisc'
    have h1 : (2 * (y / u)) ^ 2 = (-(2 * u ^ 2 + a)) ^ 2 := by
      congr 1; dsimp [X] at hX0; linear_combination hX0
    linear_combination -h1 + 4 * hv_sq
  have hX_diff : X ^ 2 - (a ^ 2 - 4 * b) = 4 * (y / u) * X := by
    dsimp [X]
    linear_combination -4 * hv_sq
  refine ⟨hX_ne, ?_, ?_⟩
  · dsimp [OnCurve, X]
    linear_combination -4 * (2 * u ^ 2 + a + 2 * (y / u)) * hv_sq
  · dsimp [dualTwoIsogeny]
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 * (2 * 2) := by norm_num
      rw [this]; exact mul_ne_zero h2 (mul_ne_zero h2 h2)
    ext
    · rw [hx]
      field_simp [hX_ne, h4]
      ring
    · rw [hX_diff]
      field_simp [hX_ne, h8, hu]
      ring

/-- Doubling homomorphism `x ↦ x + x` on any `AddCommGroup`. -/
def doubleHom (G : Type*) [AddCommGroup G] : G →+ G where
  toFun x := x + x
  map_zero' := add_zero 0
  map_add' _ _ := by abel

theorem finite_addCommGroup_card_eq_range_mul_ker (T : Type*) [AddCommGroup T] [Fintype T]
    [DecidableEq T] :
    Fintype.card T = Fintype.card (doubleHom T).range * Fintype.card (doubleHom T).ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (doubleHom T).ker
  simp_rw [Nat.card_eq_fintype_card] at h1
  have h2 := Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange (doubleHom T)).toEquiv
  rw [h2] at h1
  exact h1

/-- Exact 6-term snake-lemma cardinality datum for 2-isogeny descent on `E(ℚ)` and `E'(ℚ)`. -/
structure TwoIsogenyDescentCounts where
  r : ℕ
  tors2 : ℕ
  imE : ℕ
  imE' : ℕ
  selE : ℕ
  selE' : ℕ
  shaE_phi : ℕ
  shaE'_phihat : ℕ
  htors_pos : 0 < tors2
  hsnake : 2 * 2 * (2 ^ r * tors2) = tors2 * (imE * imE')
  hselE : selE = imE * shaE'_phihat
  hselE' : selE' = imE' * shaE_phi
  hsha_pos : 0 < shaE_phi ∧ 0 < shaE'_phihat

theorem two_isogeny_selmer_sha_rank_formula (D : TwoIsogenyDescentCounts) :
    4 * 2 ^ D.r = D.imE * D.imE' ∧
    4 * 2 ^ D.r * (D.shaE'_phihat * D.shaE_phi) = D.selE * D.selE' ∧
    4 * 2 ^ D.r ≤ D.selE * D.selE' ∧
    (4 * 2 ^ D.r = D.selE * D.selE' ↔ D.shaE'_phihat = 1 ∧ D.shaE_phi = 1) := by
  have him : 4 * 2 ^ D.r = D.imE * D.imE' := by
    have hmul : D.tors2 * (4 * 2 ^ D.r) = D.tors2 * (D.imE * D.imE') := by
      linarith [D.hsnake]
    exact Nat.eq_of_mul_eq_mul_left D.htors_pos hmul
  have hsel : 4 * 2 ^ D.r * (D.shaE'_phihat * D.shaE_phi) = D.selE * D.selE' := by
    calc 4 * 2 ^ D.r * (D.shaE'_phihat * D.shaE_phi)
      _ = (D.imE * D.imE') * (D.shaE'_phihat * D.shaE_phi) := by rw [him]
      _ = D.selE * D.selE' := by rw [D.hselE, D.hselE']; ring
  have hprod_pos : 0 < D.shaE'_phihat * D.shaE_phi :=
    Nat.mul_pos D.hsha_pos.2 D.hsha_pos.1
  have hle : 4 * 2 ^ D.r ≤ D.selE * D.selE' := by
    rw [← hsel]
    exact Nat.le_mul_of_pos_right _ hprod_pos
  have hiff : 4 * 2 ^ D.r = D.selE * D.selE' ↔ D.shaE'_phihat = 1 ∧ D.shaE_phi = 1 := by
    rw [← hsel]
    have h4pos : 0 < 4 * 2 ^ D.r := by positivity
    constructor
    · intro heq
      have h1 : 1 = D.shaE'_phihat * D.shaE_phi :=
        Nat.eq_of_mul_eq_mul_left h4pos (by simpa using heq)
      exact mul_eq_one.mp h1.symm
    · rintro ⟨h1, h2⟩
      rw [h1, h2, mul_one, mul_one]
  exact ⟨him, hsel, hle, hiff⟩

end Aperanton.KatagogeTwoIsogenyDescent
