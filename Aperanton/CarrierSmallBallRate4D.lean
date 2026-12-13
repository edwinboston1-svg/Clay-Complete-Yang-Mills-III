/-
  CarrierSmallBallRate4D: the mass of a small ball of every unitary carrier by counting, and
  the rate of the large-field bound for every simple group of the target (the slope page's
  section 117; the operator's roadmap of 2026-11-20 02:3x, Step B, third item, its first half
  in the form the structure allows; seat iii-5e, 2026-11-20).

  `IsCompactConnectedSimpleLieGroup G` holds a continuous unitary representation and no
  dimension of the group, so the small-ball mass `r ^ dim` of a Lie group cannot be stated from
  its fields.  A count through the representation can.  Write `δ g = d - charPlaq G R g`.

  * CB1 `two_deficit_eq`: `2 (d - charPlaq G R (g⁻¹ * h))` is the sum over the entries of
    `normSq (R.ρ h i j - R.ρ g i j)`: the deficit is half a squared distance.
  * CB2 `deficit_mul_le`, `carrier_plaquette_floor`: `δ (x * y) ≤ 2 δ x + 2 δ y`, and four
    elements of deficit below `ε` have a plaquette of value at least `d - 16 ε`.
  * CB3 `carrier_ball_mass_ge`: for a natural `M ≥ 1` and `4 d² < ε M²`, the Haar mass of
    `{δ < ε}` is at least `(M ^ (d * (d * 2)))⁻¹` (a grid of `M` cells on each of the `2 d²`
    real coordinates of the image; one cell carries its share; left invariance).
  * CB4 `carrier_exp_plaquette_deficit_le_evenBox`, `carrier_plaquette_largeField_evenBox`: at
    `β ≥ 1`, on every box of four even sides and at every plaquette, the exponential moment of
    the deficit is at most `carrierRateConst d * β ^ (d * d * 16)`, and the probability of a
    deficit of at least `δ₀` at most that times `exp (-(β δ₀))`; through
    `carrier_rate_of_ballMoment`, a step free of the box.
  * CB5 `simple_exp_plaquette_deficit_le_evenBox`, `simple_plaquette_largeField_evenBox`: every
    `L : IsCompactConnectedSimpleLieGroup G`, in its plaquette function `L.carrier.wilsonPlaq`.

  WHAT IT IS NOT.  The exponent `16 d²` is the count's, not the group's (`64` for SU(2), where
  `PlaquetteLargeFieldRate4D` has `24`).  The rows hold for the circle with its representation
  of dimension one: nothing here is a step to `(UNB)`.  No force identity.  `(UNB)` is not
  proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.EvenBoxPlaquetteChessboard4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.ClayYangMillsDefs

namespace Aperanton.CarrierSmallBallRate4D

noncomputable section

/-! ## 0. Two facts on complex numbers and one on the unit cells -/

/-- The squared distance of two complex numbers. -/
theorem normSq_sub_eq (z w : ℂ) :
    Complex.normSq (z - w) = Complex.normSq z + Complex.normSq w - 2 * (star w * z).re := by
  rw [Complex.star_def]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The squared distance obeys the triangle inequality up to the factor `2`. -/
theorem normSq_sub_le (x y z : ℂ) :
    Complex.normSq (x - z) ≤ 2 * Complex.normSq (x - y) + 2 * Complex.normSq (y - z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (x.re - y.re - (y.re - z.re)), sq_nonneg (x.im - y.im - (y.im - z.im))]

/-- A real number of `[0, M]` lies in one of the `M` unit cells. -/
theorem exists_cell {M : ℕ} (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    ∃ k : Fin M, ((k : ℕ) : ℝ) ≤ y ∧ y ≤ ((k : ℕ) : ℝ) + 1 := by
  by_cases hlt : y < M
  · exact ⟨⟨⌊y⌋₊, (Nat.floor_lt hy0).mpr hlt⟩, Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
  · have hyeq : y = M := le_antisymm hyM (not_lt.mp hlt)
    have h1 : ((M - 1 : ℕ) : ℝ) + 1 = M := by
      have hnat : M - 1 + 1 = M := Nat.sub_add_cancel hM
      exact_mod_cast hnat
    refine ⟨⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, ?_, ?_⟩
    · change ((M - 1 : ℕ) : ℝ) ≤ y
      linarith
    · change y ≤ ((M - 1 : ℕ) : ℝ) + 1
      linarith

/-! ## 1. CB1 and CB2: the deficit of the plaquette function of a unitary representation -/

section Rep

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- The plaquette function at the identity is the dimension. -/
theorem charPlaq_one_dim (R : ContUnitaryRep G d) : charPlaq G R 1 = (d : ℝ) := by
  unfold charPlaq ContUnitaryRep.char
  rw [R.ρ_one, Matrix.trace_one]
  simp

/-- A row of the image of a unitary representation has the sum of squares `1`. -/
theorem row_normSq (R : ContUnitaryRep G d) (g : G) (i : Fin d) :
    ∑ j : Fin d, Complex.normSq (R.ρ g i j) = 1 := by
  have hdiag := congrFun (congrFun (R.ρ_unitary g) i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  rw [Complex.re_sum, Complex.one_re] at hre
  have hnorm : ∀ k : Fin d,
      (R.ρ g i k * star (R.ρ g i k)).re = Complex.normSq (R.ρ g i k) := fun k ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun k _ ↦ hnorm k] at hre
  exact hre

/-- The image of a unitary representation has the sum of squares `d`. -/
theorem sum_normSq (R : ContUnitaryRep G d) (g : G) :
    ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ g i j) = (d : ℝ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ row_normSq R g i]
  simp

/-- An entry of the image of a unitary representation has a squared norm at most `1`. -/
theorem entry_normSq_le_one (R : ContUnitaryRep G d) (g : G) (i j : Fin d) :
    Complex.normSq (R.ρ g i j) ≤ 1 :=
  (Finset.single_le_sum (f := fun k ↦ Complex.normSq (R.ρ g i k))
    (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)).trans_eq (row_normSq R g i)

/-- **CB1, THE DEFICIT IS HALF A SQUARED DISTANCE.**  For a unitary representation `R` of
dimension `d` and every `g`, `h`: twice the deficit `d - charPlaq G R (g⁻¹ * h)` is the sum over
the entries of the squared distances of the images of `h` and `g`. -/
theorem two_deficit_eq (R : ContUnitaryRep G d) (g h : G) :
    2 * ((d : ℝ) - charPlaq G R (g⁻¹ * h)) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g i j) := by
  have htr : charPlaq G R (g⁻¹ * h) =
      ∑ i : Fin d, ∑ j : Fin d, (star (R.ρ g i j) * R.ρ h i j).re := by
    have h1 : (R.ρ (g⁻¹ * h)).trace =
        ∑ j : Fin d, ∑ i : Fin d, star (R.ρ g i j) * R.ρ h i j := by
      rw [R.ρ_mul, R.ρ_inv]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    unfold charPlaq ContUnitaryRep.char
    rw [h1]
    simp only [Complex.re_sum]
    exact Finset.sum_comm
  have hexp : ∀ i j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g i j) =
      Complex.normSq (R.ρ h i j) + Complex.normSq (R.ρ g i j) -
        2 * (star (R.ρ g i j) * R.ρ h i j).re := fun i j ↦ normSq_sub_eq _ _
  have hsum : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g i j) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ h i j) +
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ g i j) -
          2 * ∑ i : Fin d, ∑ j : Fin d, (star (R.ρ g i j) * R.ρ h i j).re := by
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum, sum_normSq R h, sum_normSq R g, ← htr]
  ring

/-- The triangle inequality of the deficit, up to the factor `2`. -/
theorem deficit_triangle (R : ContUnitaryRep G d) (g h k : G) :
    (d : ℝ) - charPlaq G R (g⁻¹ * k) ≤
      2 * ((d : ℝ) - charPlaq G R (g⁻¹ * h)) + 2 * ((d : ℝ) - charPlaq G R (h⁻¹ * k)) := by
  have h1 := two_deficit_eq R g k
  have h2 := two_deficit_eq R g h
  have h3 := two_deficit_eq R h k
  have hle : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ k i j - R.ρ g i j) ≤
      2 * ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ k i j - R.ρ h i j) +
        2 * ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ normSq_sub_le _ _ _
  linarith

/-- **CB2, first half.**  The deficit of a product is at most twice the sum of the deficits. -/
theorem deficit_mul_le (R : ContUnitaryRep G d) (x y : G) :
    (d : ℝ) - charPlaq G R (x * y) ≤
      2 * ((d : ℝ) - charPlaq G R x) + 2 * ((d : ℝ) - charPlaq G R y) := by
  have h := deficit_triangle R x⁻¹ 1 y
  rw [inv_inv, mul_one, inv_one, one_mul] at h
  exact h

/-- **CB2, THE FLOOR OF A UNITARY CARRIER.**  Four elements of deficit below `ε` have a
plaquette of value at least `d - 16 ε`. -/
theorem carrier_plaquette_floor (R : ContUnitaryRep G d) {ε : ℝ} {a b c e : G}
    (ha : (d : ℝ) - charPlaq G R a < ε) (hb : (d : ℝ) - charPlaq G R b < ε)
    (hc : (d : ℝ) - charPlaq G R c < ε) (he : (d : ℝ) - charPlaq G R e < ε) :
    (d : ℝ) - 16 * ε ≤ charPlaq G R (a * b * c⁻¹ * e⁻¹) := by
  have h1 := deficit_mul_le R (a * b) (c⁻¹ * e⁻¹)
  have h2 := deficit_mul_le R a b
  have h3 := deficit_mul_le R c⁻¹ e⁻¹
  rw [charPlaq_inv G R c, charPlaq_inv G R e] at h3
  have hassoc : a * b * c⁻¹ * e⁻¹ = a * b * (c⁻¹ * e⁻¹) := mul_assoc (a * b) c⁻¹ e⁻¹
  rw [hassoc]
  linarith

/-- The real coordinates of the image of a group element: the real parts (`true`) and the
imaginary parts (`false`) of the entries. -/
def coord (R : ContUnitaryRep G d) (g : G) (t : Fin d × Fin d × Bool) : ℝ :=
  if t.2.2 then (R.ρ g t.1 t.2.1).re else (R.ρ g t.1 t.2.1).im

/-- The coordinates lie in `[-1, 1]`. -/
theorem coord_mem (R : ContUnitaryRep G d) (g : G) (t : Fin d × Fin d × Bool) :
    -1 ≤ coord R g t ∧ coord R g t ≤ 1 := by
  have h := entry_normSq_le_one R g t.1 t.2.1
  rw [Complex.normSq_apply] at h
  unfold coord
  split_ifs
  · constructor
    · nlinarith [sq_nonneg ((R.ρ g t.1 t.2.1).re + 1), mul_self_nonneg (R.ρ g t.1 t.2.1).im]
    · nlinarith [sq_nonneg ((R.ρ g t.1 t.2.1).re - 1), mul_self_nonneg (R.ρ g t.1 t.2.1).im]
  · constructor
    · nlinarith [sq_nonneg ((R.ρ g t.1 t.2.1).im + 1), mul_self_nonneg (R.ρ g t.1 t.2.1).re]
    · nlinarith [sq_nonneg ((R.ρ g t.1 t.2.1).im - 1), mul_self_nonneg (R.ρ g t.1 t.2.1).re]

/-- The squared distance of two entries in the coordinates. -/
theorem normSq_sub_coord (R : ContUnitaryRep G d) (g h : G) (i j : Fin d) :
    Complex.normSq (R.ρ h i j - R.ρ g i j) =
      (coord R h (i, j, true) - coord R g (i, j, true)) ^ 2 +
        (coord R h (i, j, false) - coord R g (i, j, false)) ^ 2 := by
  have e1 : ∀ x : G, coord R x (i, j, true) = (R.ρ x i j).re := fun x ↦ by simp [coord]
  have e2 : ∀ x : G, coord R x (i, j, false) = (R.ρ x i j).im := fun x ↦ by simp [coord]
  rw [e1 h, e1 g, e2 h, e2 g, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

end Rep

/-! ## 2. CB3: the mass of a small ball, by counting -/

section Ball

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **CB3, THE MASS OF A SMALL BALL OF A UNITARY CARRIER, BY COUNTING.**  For a natural
`M ≥ 1` and a real `ε` with `4 d² < ε M²`, the Haar mass of the set of the elements of deficit
below `ε` is at least `(M ^ (d * (d * 2)))⁻¹`. -/
theorem carrier_ball_mass_ge (R : ContUnitaryRep G d) {M : ℕ} (hM : 0 < M) {ε : ℝ}
    (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2) :
    ((M : ℝ) ^ (d * (d * 2)))⁻¹ ≤
      ((probHaar G) {g : G | (d : ℝ) - charPlaq G R g < ε}).toReal := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos hMr 2
  -- the scaled coordinates, in `[0, M]`
  obtain ⟨y, hy⟩ : ∃ y : G → Fin d × Fin d × Bool → ℝ,
      ∀ g t, y g t = (coord R g t + 1) * M / 2 :=
    ⟨fun g t ↦ (coord R g t + 1) * M / 2, fun _ _ ↦ rfl⟩
  have hy0 : ∀ g t, 0 ≤ y g t := fun g t ↦ by
    rw [hy]
    have hc := (coord_mem R g t).1
    exact div_nonneg (mul_nonneg (by linarith) hMr.le) (by norm_num)
  have hyM : ∀ g t, y g t ≤ M := fun g t ↦ by
    rw [hy, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hc := (coord_mem R g t).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hMr.le]
  -- the cells cover the group
  obtain ⟨B, hB⟩ : ∃ B : (Fin d × Fin d × Bool → Fin M) → Set G,
      ∀ κ g, g ∈ B κ ↔ ∀ t, ((κ t : ℕ) : ℝ) ≤ y g t ∧ y g t ≤ ((κ t : ℕ) : ℝ) + 1 :=
    ⟨fun κ ↦ {g | ∀ t, ((κ t : ℕ) : ℝ) ≤ y g t ∧ y g t ≤ ((κ t : ℕ) : ℝ) + 1},
      fun _ _ ↦ Iff.rfl⟩
  have hcover : (⋃ κ, B κ) = Set.univ := by
    refine Set.eq_univ_of_forall fun g ↦ ?_
    choose κ hκ using fun t ↦ exists_cell hM (hy0 g t) (hyM g t)
    exact Set.mem_iUnion.mpr ⟨κ, (hB κ g).mpr hκ⟩
  have hsum : (1 : ENNReal) ≤ ∑ κ : Fin d × Fin d × Bool → Fin M, (probHaar G) (B κ) := by
    calc (1 : ENNReal) = (probHaar G) Set.univ := (probHaar_univ G).symm
      _ = (probHaar G) (⋃ κ, B κ) := by rw [hcover]
      _ ≤ ∑ κ : Fin d × Fin d × Bool → Fin M, (probHaar G) (B κ) :=
          measure_iUnion_fintype_le _ _
  -- one cell carries its share of the mass
  have hne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = Fintype.card (Fin d × Fin d × Bool → Fin M) := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    exact Fintype.card_pos
  have hK0 : (K : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hshare : ∑ _κ : Fin d × Fin d × Bool → Fin M, (K : ENNReal)⁻¹ ≤
      ∑ κ : Fin d × Fin d × Bool → Fin M, (probHaar G) (B κ) := by
    rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hK0 (ENNReal.natCast_ne_top K)]
    exact hsum
  obtain ⟨κ, -, hκ⟩ := ENNReal.exists_le_of_sum_le Finset.univ_nonempty hshare
  have hcell_ne : (B κ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hκ
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top K)) (nonpos_iff_eq_zero.mp hκ)
  obtain ⟨g₀, hg₀⟩ := hcell_ne
  -- the cell lies in the translate of the ball
  have hsub : B κ ⊆ (fun h : G ↦ g₀⁻¹ * h) ⁻¹' {g : G | (d : ℝ) - charPlaq G R g < ε} := by
    intro h hh
    change (d : ℝ) - charPlaq G R (g₀⁻¹ * h) < ε
    have hcg := (hB κ g₀).mp hg₀
    have hch := (hB κ h).mp hh
    have hcell : ∀ t, (coord R h t - coord R g₀ t) ^ 2 * (M : ℝ) ^ 2 ≤ 4 := by
      intro t
      have h1 := hcg t
      have h2 := hch t
      rw [hy] at h1 h2
      have hu1 : (coord R h t - coord R g₀ t) * M ≤ 2 := by linarith [h1.1, h2.2]
      have hu2 : -2 ≤ (coord R h t - coord R g₀ t) * M := by linarith [h1.2, h2.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu1)
        (by linarith : (0 : ℝ) ≤ (coord R h t - coord R g₀ t) * M + 2)]
    have hterm : ∀ i j : Fin d,
        Complex.normSq (R.ρ h i j - R.ρ g₀ i j) * (M : ℝ) ^ 2 ≤ 8 := by
      intro i j
      rw [normSq_sub_coord R g₀ h i j]
      nlinarith [hcell (i, j, true), hcell (i, j, false)]
    have hrow : ∀ i : Fin d,
        (∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g₀ i j)) * (M : ℝ) ^ 2 ≤ 8 * (d : ℝ) := by
      intro i
      rw [Finset.sum_mul]
      calc ∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g₀ i j) * (M : ℝ) ^ 2
          ≤ ∑ _j : Fin d, (8 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = 8 * (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hall : (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g₀ i j)) *
        (M : ℝ) ^ 2 ≤ 8 * (d : ℝ) ^ 2 := by
      rw [Finset.sum_mul]
      calc ∑ i : Fin d, (∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g₀ i j)) * (M : ℝ) ^ 2
          ≤ ∑ _i : Fin d, 8 * (d : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = 8 * (d : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    rw [← two_deficit_eq R g₀ h] at hall
    have h4 : ((d : ℝ) - charPlaq G R (g₀⁻¹ * h)) * (M : ℝ) ^ 2 < ε * (M : ℝ) ^ 2 := by
      linarith
    exact lt_of_mul_lt_mul_right h4 hM2.le
  have hmono : (probHaar G) (B κ) ≤ (probHaar G) {g : G | (d : ℝ) - charPlaq G R g < ε} :=
    (measure_mono hsub).trans_eq (measure_preimage_mul (probHaar G) g₀⁻¹ _)
  have hreal := ENNReal.toReal_mono (measure_ne_top (probHaar G) _) (hκ.trans hmono)
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] at hreal
  have hKval : K = M ^ (d * (d * 2)) := by
    rw [hK, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  rw [hKval, Nat.cast_pow] at hreal
  exact hreal

/-! ## 3. CB4: the rate -/

/-- The constant of the rate of a carrier of dimension `d`:
`(3 d) ^ (d * (d * 2) * 16) * exp 384`. -/
def carrierRateConst (d : ℕ) : ℝ := (3 * (d : ℝ)) ^ (d * (d * 2) * 16) * Real.exp 384

/-- **CB4, the step free of the box (the slot of the first forgery).**  A number bounded, at
every `ε > 0`, by the sixteenth power of the inverse Haar mass of the set of deficit below `ε`
times `exp (24 β (d - (d - 16 ε)))` is at most `carrierRateConst d * β ^ (d * d * 16)`, at every
`β ≥ 1`. -/
theorem carrier_rate_of_ballMoment (R : ContUnitaryRep G d) (hd : 1 ≤ d) {X β : ℝ}
    (hβ : 1 ≤ β)
    (hPC : ∀ ε : ℝ, 0 < ε →
      X ≤ (((probHaar G) {g : G | (d : ℝ) - charPlaq G R g < ε}).toReal)⁻¹ ^ 16 *
        Real.exp (24 * β * ((d : ℝ) - ((d : ℝ) - 16 * ε)))) :
    X ≤ carrierRateConst d * β ^ (d * d * 16) := by
  have hβ0 : 0 < β := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
  have hprod0 : 0 ≤ 2 * (d : ℝ) * Real.sqrt β := by positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌊2 * (d : ℝ) * Real.sqrt β⌋₊ + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.succ_pos _
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hMcast : (M : ℝ) = (⌊2 * (d : ℝ) * Real.sqrt β⌋₊ : ℝ) + 1 := by
    rw [hMdef, Nat.cast_add, Nat.cast_one]
  have hMgt : 2 * (d : ℝ) * Real.sqrt β < M := by
    rw [hMcast]
    exact Nat.lt_floor_add_one _
  have hMle : (M : ℝ) ≤ 3 * (d : ℝ) * Real.sqrt β := by
    have hfl : (⌊2 * (d : ℝ) * Real.sqrt β⌋₊ : ℝ) ≤ 2 * (d : ℝ) * Real.sqrt β :=
      Nat.floor_le hprod0
    have h1 : (1 : ℝ) ≤ (d : ℝ) * Real.sqrt β := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hsqrt1)]
    rw [hMcast]
    linarith
  have hε : (0 : ℝ) < 1 / β := by positivity
  have hMε : 4 * (d : ℝ) ^ 2 < 1 / β * (M : ℝ) ^ 2 := by
    have h2 : (2 * (d : ℝ) * Real.sqrt β) ^ 2 < (M : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hMgt hprod0 (by norm_num)
    have h3 : (2 * (d : ℝ) * Real.sqrt β) ^ 2 = 4 * (d : ℝ) ^ 2 * β := by
      rw [mul_pow, mul_pow, hsq]
      ring
    rw [h3] at h2
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hβ0]
    exact h2
  have hmass := carrier_ball_mass_ge R hMpos hMε
  have hPC' := hPC (1 / β) hε
  have hexp : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * (1 / β))) = 384 := by
    have h : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * (1 / β))) = 384 * (β * (1 / β)) := by ring
    rw [h, mul_one_div, div_self hβ0.ne', mul_one]
  rw [hexp] at hPC'
  obtain ⟨v, hv⟩ : ∃ v : ℝ,
      v = ((probHaar G) {g : G | (d : ℝ) - charPlaq G R g < 1 / β}).toReal := ⟨_, rfl⟩
  rw [← hv] at hmass hPC'
  have hpowpos : (0 : ℝ) < (M : ℝ) ^ (d * (d * 2)) := pow_pos hMr _
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.mpr hpowpos) hmass
  have hinv : v⁻¹ ≤ (M : ℝ) ^ (d * (d * 2)) := (inv_le_comm₀ hv0 hpowpos).mpr hmass
  have h16 : v⁻¹ ^ 16 ≤ ((M : ℝ) ^ (d * (d * 2))) ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hv0.le) hinv 16
  have hMpow : ((M : ℝ) ^ (d * (d * 2))) ^ 16 ≤
      (3 * (d : ℝ)) ^ (d * (d * 2) * 16) * β ^ (d * d * 16) := by
    rw [← pow_mul]
    have h1 : (M : ℝ) ^ (d * (d * 2) * 16) ≤
        (3 * (d : ℝ) * Real.sqrt β) ^ (d * (d * 2) * 16) := pow_le_pow_left₀ hMr.le hMle _
    have he : d * (d * 2) * 16 = 2 * (d * d * 16) := by ring
    have h2 : (3 * (d : ℝ) * Real.sqrt β) ^ (d * (d * 2) * 16) =
        (3 * (d : ℝ)) ^ (d * (d * 2) * 16) * β ^ (d * d * 16) := by
      rw [mul_pow, he, pow_mul (Real.sqrt β) 2 (d * d * 16), hsq]
    exact h1.trans_eq h2
  have hfinal : carrierRateConst d * β ^ (d * d * 16) =
      (3 * (d : ℝ)) ^ (d * (d * 2) * 16) * β ^ (d * d * 16) * Real.exp 384 := by
    unfold carrierRateConst
    ring
  rw [hfinal]
  exact hPC'.trans (mul_le_mul_of_nonneg_right (h16.trans hMpow) (Real.exp_pos _).le)

end Ball

/-! ## 4. CB4 and CB5 on the boxes of four even sides -/

section Boxes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **CB4, THE MOMENT WITH ITS RATE, EVERY UNITARY CARRIER.**  For a unitary representation of
dimension `d ≥ 1` with its plaquette function, at every `β ≥ 1`, every `0 ≤ θ ≤ β` and every
plaquette of every box of four even sides:
`E[exp (θ (d - s (U_p)))] ≤ carrierRateConst d * β ^ (d * d * 16)`. -/
theorem carrier_exp_plaquette_deficit_le_evenBox (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β θ : ℝ} (hβ : 1 ≤ β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.exp (θ * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) ≤
      carrierRateConst d * β ^ (d * d * 16) := by
  refine carrier_rate_of_ballMoment R hd hβ fun ε hε ↦ ?_
  have hW : IsOpen {g : G | (d : ℝ) - charPlaq G R g < ε} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G R)) continuous_const
  have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G R g < ε} := by
    change (d : ℝ) - charPlaq G R 1 < ε
    rw [charPlaq_one_dim, sub_self]
    exact hε
  have hmax : ∀ g : G, charPlaq G R g ≤ charPlaq G R 1 := fun g ↦ by
    rw [charPlaq_one_dim]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G R g)
  have hPC := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN
    (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) hmax hW h1W
    (m := (d : ℝ) - 16 * ε)
    (fun a ha b hb c hc e he ↦ carrier_plaquette_floor R ha hb hc he) hθ0 hθβ p
  rw [charPlaq_one_dim] at hPC
  exact hPC

/-- **CB4, THE LARGE-FIELD BOUND WITH ITS RATE, EVERY UNITARY CARRIER.**  At every `β ≥ 1`,
every real `δ` and every plaquette of every box of four even sides, the probability of a deficit
of at least `δ` is at most `carrierRateConst d * β ^ (d * d * 16) * exp (-(β δ))`. -/
theorem carrier_plaquette_largeField_evenBox (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N) (δ : ℝ) :
    wilsonProb4D G (charPlaq G R) β N
        {U | δ ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)} ≤
      carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * δ)) := by
  have hmom := carrier_exp_plaquette_deficit_le_evenBox R hd n hN hβ
    (by linarith : (0 : ℝ) ≤ β) le_rfl p
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq G R)
    β p (θ := β) (δ := δ) (K := carrierRateConst d * β ^ (d * d * 16)) (by linarith)
    (by rw [charPlaq_one_dim]; exact hmom)
  rw [charPlaq_one_dim] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

/-- **CB5, THE MOMENT WITH ITS RATE, EVERY SIMPLE GROUP OF THE TARGET.**  For
`L : IsCompactConnectedSimpleLieGroup G` with its plaquette function `L.carrier.wilsonPlaq`, at
every `β ≥ 1`, every `0 ≤ θ ≤ β` and every plaquette of every box of four even sides. -/
theorem simple_exp_plaquette_deficit_le_evenBox (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β θ : ℝ} (hβ : 1 ≤ β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ Real.exp (θ * ((L.repDim : ℝ) -
          L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      carrierRateConst L.repDim * β ^ (L.repDim * L.repDim * 16) :=
  carrier_exp_plaquette_deficit_le_evenBox L.carrier.rep
    (le_trans (by norm_num) L.hrepDim) n hN hβ hθ0 hθβ p

/-- **CB5, THE LARGE-FIELD BOUND WITH ITS RATE, EVERY SIMPLE GROUP OF THE TARGET.**  For
`L : IsCompactConnectedSimpleLieGroup G` with its plaquette function `L.carrier.wilsonPlaq`, at
every `β ≥ 1`, every real `δ` and every plaquette of every box of four even sides, the
probability of a deficit of at least `δ` is at most
`carrierRateConst L.repDim * β ^ (L.repDim * L.repDim * 16) * exp (-(β δ))`. -/
theorem simple_plaquette_largeField_evenBox (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N) (δ : ℝ) :
    wilsonProb4D G L.carrier.wilsonPlaq β N
        {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
      carrierRateConst L.repDim * β ^ (L.repDim * L.repDim * 16) * Real.exp (-(β * δ)) :=
  carrier_plaquette_largeField_evenBox L.carrier.rep
    (le_trans (by norm_num) L.hrepDim) n hN hβ p δ

end Boxes

end

end Aperanton.CarrierSmallBallRate4D

#print axioms Aperanton.CarrierSmallBallRate4D.two_deficit_eq
#print axioms Aperanton.CarrierSmallBallRate4D.carrier_plaquette_floor
#print axioms Aperanton.CarrierSmallBallRate4D.carrier_ball_mass_ge
#print axioms Aperanton.CarrierSmallBallRate4D.carrier_rate_of_ballMoment
#print axioms Aperanton.CarrierSmallBallRate4D.carrier_exp_plaquette_deficit_le_evenBox
#print axioms Aperanton.CarrierSmallBallRate4D.carrier_plaquette_largeField_evenBox
#print axioms Aperanton.CarrierSmallBallRate4D.simple_exp_plaquette_deficit_le_evenBox
#print axioms Aperanton.CarrierSmallBallRate4D.simple_plaquette_largeField_evenBox
