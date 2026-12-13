/-
  Aperanton/Su2SharpEquipartition4D.lean -- THE ONE-LINK ALGEBRA OF SU(2), EXACT:
  `lieDim = 3`; THE TANGENT SPACE OF THE RANGE IS ALL OF THE SKEW-HERMITIAN TRACELESS MATRICES;
  THE SQUARED FORCE AT A LINK IS EXACTLY `(1/2) (N² - A²)`; THE MULTIPLIER IDENTITY IN `A`, `N`.

  The page: DOCS/III-OS-RESCALED-SCHEDULE-AND-FINE-FIBRE-4D-PREREGISTRATION.md, section 9
  (staked at 12dc61b14f, before any line of this file).  Seat iii-5e, 2026-11-20.

  `A = stapleSumRange L e₀` is the sum of the plaquette function over the plaquettes of a link,
  `N = stapleAbsMax L e₀` the maximum of `|A|` over the values of the link, `forceSq L e₀` the
  sum of the squared forces over the kernel's orthonormal basis of the Lie algebra; `L` is
  `su2IsCompactConnectedSimpleLieGroup` from SQ1 on.

   SQ1  `su2_range_det`, `su2_range_shape`: a member `V` of the matrix range of SU(2) has
        determinant one, `V 1 1 = conj (V 0 0)` and `V 0 1 = -conj (V 1 0)`.
   SQ2  `skewTraceless2`, `finrank_skewTraceless2_le`: the skew-Hermitian traceless `2 × 2`
        matrices are a real space of dimension at most three.
   SQ3  `su2_lieDim`: `lieDim = 3`.  `su2_rangeTangent_eq`: the tangent space of the range is
        `skewTraceless2` (through `su2Tangent`, the same space read as `2 × 2` matrices).
   SQ4  `staple_pairing` (every simple group): at every configuration there are members `V p`
        of the range, one for each plaquette of the link, with
        `A (g · U) = Σ_p Re tr (V p · g)` and `force along X = Σ_p Re tr (X · V p)`.
        `su2_staple_pairing`: on SU(2) the matrix `W = Σ_p V p` has the shape of SQ1,
        `A (g · U) = Re tr (W g)` and `force along X = Re tr (W X)`.
   SQ5  `linkForceAlong_sq_le` (every simple group): `force² ≤ ‖X‖² · forceSq`.
        `su2_forceSq_eq`: `forceSq = (1/2) (N² - A²)`.
   SQ6  `closed_form_of_identity`, `bound_of_identity` (every compact group, free functions,
        each with its hypothesis on `ymExpect4D`): the multiplier identity, and a bound of
        `β E[S / D]`, with `S = c₀ (Nn² - A²)` substituted.
   SQ7  `sharp_identity_of_forceSq` (every simple group whose squared force is
        `c₀ (N² - A²)`): `β c₀ E[(N² - A²)/D] = E[(κ A D + c₀ (N² - A²))/D²]`,
        `κ = lieDim / repDim`, `D = N + η + A`.
        `su2_sharp_identity`, `su2_sharp_subEquipartition`: on SU(2),
        `β (1/2) E[(N² - A²)/D] = E[((3/2) A D + (1/2)(N² - A²))/D²]` and
        `β E[(N² - A²)/(N + η + A)] ≤ 3/2`.

  WHAT THIS IS NOT.  A statement at two scales, or one that separates SU(2) from the circle in
  any consequence: the circle obeys the inequality of SQ7 with another constant (a desk reading
  on the page, not a statement here).  The limit `η → 0` is not taken.  (UNB), `hoffB`, `hrot`,
  `hUrsell4_lb` are not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneLinkSubEquipartition4D

set_option linter.style.header false

open MeasureTheory Finset
open scoped Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.OneLinkSubEquipartition4D

namespace Aperanton.Su2SharpEquipartition4D

noncomputable section

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

/-! ## Part 1. Real numbers -/

private lemma split_quot (κ a c₀ q : ℝ) {D : ℝ} (hD : D ≠ 0) :
    (κ * a * D + c₀ * q) / D ^ 2 = κ * (a / D) + c₀ * (q / D ^ 2) := by
  rw [add_div, mul_div_assoc c₀ q, sq D, mul_div_mul_right _ _ hD, mul_div_assoc]

/-- The inequality behind SQ5: with `2 b² + v = 2` and `f² ≤ v S`,
`(b A + f)² ≤ A² + 2 S`. -/
private lemma key_ineq {b A f v S : ℝ} (hv : 0 ≤ v) (hS : 0 ≤ S) (hb : 2 * b ^ 2 + v = 2)
    (hf : f ^ 2 ≤ v * S) : (b * A + f) ^ 2 ≤ A ^ 2 + 2 * S := by
  have e1 : A ^ 2 * (2 * b ^ 2 + v) = A ^ 2 * 2 := by rw [hb]
  have e2 : S * (2 * b ^ 2 + v) = S * 2 := by rw [hb]
  have hX : 0 ≤ v / 2 * A ^ 2 + 2 * b ^ 2 * S - 2 * b * A * f := by
    rcases hv.eq_or_lt with h0 | hpos
    · have hf0 : f ^ 2 ≤ 0 := by
        rw [← h0, zero_mul] at hf
        exact hf
      have hf1 : f = 0 := by nlinarith [sq_nonneg f]
      rw [hf1, ← h0]
      have := mul_nonneg (sq_nonneg b) hS
      linarith
    · by_contra hneg
      have hneg' : v / 2 * A ^ 2 + 2 * b ^ 2 * S - 2 * b * A * f < 0 := not_le.mp hneg
      have h1 := mul_neg_of_pos_of_neg hpos hneg'
      have h2 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hf)
      nlinarith [sq_nonneg (v * A - 2 * b * f)]
  nlinarith

/-! ## Part 2. SQ1: the shape of a member of SU(2) -/

/-- The shape of a member of SU(2), and of every real combination of members. -/
def QShape (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = (starRingEnd ℂ) (M 0 0) ∧ M 0 1 = -(starRingEnd ℂ) (M 1 0)

theorem qShape_of_unitary_det_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hU : M * Mᴴ = 1)
    (hd : M.det = 1) : QShape M := by
  have h1 : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  have h2 : Mᴴ * M = 1 := mul_eq_one_comm.mp hU
  have hadj : Mᴴ = M.adjugate := by
    calc Mᴴ = Mᴴ * (M * M.adjugate) := by rw [h1, Matrix.mul_one]
      _ = Mᴴ * M * M.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = M.adjugate := by rw [h2, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have r00 : (!![M 1 1, -M 0 1; -M 1 0, M 0 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = M 1 1 := rfl
  have r01 : (!![M 1 1, -M 0 1; -M 1 0, M 0 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -M 0 1 := rfl
  have e00 : (starRingEnd ℂ) (M 0 0) = M 1 1 := by
    have h := congrFun (congrFun hadj 0) 0
    rw [Matrix.conjTranspose_apply, r00] at h
    exact h
  have e01 : (starRingEnd ℂ) (M 1 0) = -M 0 1 := by
    have h := congrFun (congrFun hadj 0) 1
    rw [Matrix.conjTranspose_apply, r01] at h
    exact h
  exact ⟨e00.symm, by rw [e01, neg_neg]⟩

theorem qShape_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i ∈ s, QShape (M i)) : QShape (∑ i ∈ s, M i) := by
  constructor
  · rw [Matrix.sum_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).1
  · rw [Matrix.sum_apply, Matrix.sum_apply, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2

/-- The matrix of a member of the range of SU(2), as a `2 × 2` matrix. -/
def mat2 (g : carrierRange L₂) : Matrix (Fin 2) (Fin 2) ℂ := g.1.1

theorem mat2_one : mat2 1 = 1 := rfl

/-- **SQ1a.**  A member of the matrix range of SU(2) has determinant one. -/
theorem su2_range_det (V : carrierRange L₂) : Matrix.det (mat2 V) = 1 := by
  rcases V with ⟨V, hV⟩
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hV
  exact g.2

theorem su2_range_unitary (V : carrierRange L₂) : mat2 V * (mat2 V)ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp V.1.2
  rw [Matrix.star_eq_conjTranspose] at h
  exact h

/-- **SQ1b.**  The shape of a member of the range. -/
theorem su2_range_shape (V : carrierRange L₂) : QShape (mat2 V) :=
  qShape_of_unitary_det_one (su2_range_unitary V) (su2_range_det V)

/-! ## Part 3. SQ2: the skew-Hermitian traceless matrices -/

/-- **SQ2a.**  The real space of the skew-Hermitian traceless `2 × 2` complex matrices. -/
def skewTraceless2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | Xᴴ = -X ∧ Matrix.trace X = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    rintro X Y ⟨hX, hXt⟩ ⟨hY, hYt⟩
    exact ⟨skew_add hX hY, by rw [Matrix.trace_add, hXt, hYt, add_zero]⟩
  smul_mem' := by
    rintro c X ⟨hX, hXt⟩
    exact ⟨skew_real_smul c hX, by rw [Matrix.trace_smul, hXt, smul_zero]⟩

/-- Three real coordinates of a `2 × 2` matrix. -/
def skewCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![(X 0 0).im, (X 1 0).re, (X 1 0).im]
  map_add' X Y := by
    funext i
    fin_cases i <;> simp
  map_smul' c X := by
    funext i
    fin_cases i <;> simp

theorem eq_zero_of_skewCoord {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ skewTraceless2)
    (h0 : skewCoord X = 0) : X = 0 := by
  obtain ⟨hsk, htr⟩ := hX
  have e : ∀ i j : Fin 2, (starRingEnd ℂ) (X j i) = -X i j := fun i j ↦ by
    have h := congrFun (congrFun hsk i) j
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    exact h
  have c0 : (X 0 0).im = 0 := congrFun h0 0
  have c1 : (X 1 0).re = 0 := congrFun h0 1
  have c2 : (X 1 0).im = 0 := congrFun h0 2
  have r0 : (X 0 0).re = 0 := by
    have h := congrArg Complex.re (e 0 0)
    rw [Complex.conj_re, Complex.neg_re] at h
    linarith
  have h00 : X 0 0 = 0 := Complex.ext r0 c0
  have h10 : X 1 0 = 0 := Complex.ext c1 c2
  have h01 : X 0 1 = 0 := by
    have h := e 0 1
    rw [h10, map_zero] at h
    exact neg_eq_zero.mp h.symm
  have h11 : X 1 1 = 0 := by
    rw [Matrix.trace_fin_two, h00, zero_add] at htr
    exact htr
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · exact ⟨h00, h01⟩
  · exact ⟨h10, h11⟩

/-- The three coordinates are injective on the space. -/
theorem skewCoord_injective :
    Function.Injective (skewCoord.domRestrict skewTraceless2) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  exact Subtype.ext (eq_zero_of_skewCoord X.2 hX)

instance finiteDimensional_skewTraceless2 : FiniteDimensional ℝ skewTraceless2 :=
  FiniteDimensional.of_injective _ skewCoord_injective

/-- **SQ2b.**  The space has dimension at most three. -/
theorem finrank_skewTraceless2_le : Module.finrank ℝ skewTraceless2 ≤ 3 := by
  have h := LinearMap.finrank_le_finrank_of_injective skewCoord_injective
  rwa [Module.finrank_fin_fun] at h

/-! ## Part 4. SQ3: the Lie dimension of SU(2) -/

/-- The tangent space of the matrix range of SU(2), read as a space of `2 × 2` matrices: by
definition it is `rangeTangent` at SU(2), whose matrices are indexed by `Fin repDim`. -/
def su2Tangent : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) := rangeTangent L₂

theorem su2Tangent_le : su2Tangent ≤ skewTraceless2 :=
  fun _ hX ↦ ⟨hX.1, lieTangent_trace_eq_zero_general L₂ hX⟩

/-- Its dimension is the kernel's `lieDim`, by definition. -/
theorem finrank_su2Tangent : Module.finrank ℝ su2Tangent = lieDim L₂ := rfl

/-- **SQ3a.**  The Lie dimension of SU(2) is three. -/
theorem su2_lieDim : lieDim L₂ = 3 := by
  have h3 : 3 ≤ lieDim L₂ := three_le_finrank_lieTangent L₂
  have hle : Module.finrank ℝ su2Tangent ≤ Module.finrank ℝ skewTraceless2 :=
    Submodule.finrank_mono su2Tangent_le
  rw [finrank_su2Tangent] at hle
  exact le_antisymm (hle.trans finrank_skewTraceless2_le) h3

theorem su2Tangent_eq : su2Tangent = skewTraceless2 := by
  refine Submodule.eq_of_le_of_finrank_le su2Tangent_le ?_
  rw [finrank_su2Tangent, su2_lieDim]
  exact finrank_skewTraceless2_le

/-- **SQ3b.**  The tangent space of the matrix range of SU(2) is the whole space of the
skew-Hermitian traceless matrices. -/
theorem su2_rangeTangent_eq :
    (rangeTangent L₂ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) = skewTraceless2 :=
  su2Tangent_eq

/-! ## Part 5. A matrix of the shape is a real multiple of one plus a tangent vector -/

theorem qShape_sub_mem {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) :
    M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ skewTraceless2 := by
  obtain ⟨h11, h01⟩ := h
  have v00 : (M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
      M 0 0 - ((M 0 0).re : ℂ) := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one]
  have v11 : (M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 =
      M 1 1 - ((M 0 0).re : ℂ) := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one]
  have v01 : (M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = M 0 1 := by
    rw [Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_zero, sub_zero]
  have v10 : (M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = M 1 0 := by
    rw [Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_zero, sub_zero]
  have hz : M 0 0 + (starRingEnd ℂ) (M 0 0) = 2 * ((M 0 0).re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    rfl
  have s00 : (starRingEnd ℂ) ((M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0) =
      -(M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := by
    rw [v00, map_sub, Complex.conj_ofReal]
    linear_combination hz
  have s01 : (starRingEnd ℂ) ((M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0) =
      -(M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 := by
    rw [v10, v01, h01, neg_neg]
  have s10 : (starRingEnd ℂ) ((M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1) =
      -(M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 := by
    rw [v01, v10, h01, map_neg, Complex.conj_conj]
  have s11 : (starRingEnd ℂ) ((M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1) =
      -(M - (M 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 := by
    rw [v11, h11, map_sub, Complex.conj_conj, Complex.conj_ofReal]
    linear_combination hz
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    revert i j
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨s00, s01⟩
    · exact ⟨s10, s11⟩
  · rw [Matrix.trace_fin_two, v00, v11, h11]
    linear_combination hz

/-- The real part of a member of the range. -/
def reP (g : carrierRange L₂) : ℝ := (mat2 g 0 0).re

/-- The skew-Hermitian traceless part of a member of the range. -/
def skP (g : carrierRange L₂) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 g - reP g • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem skP_mem (g : carrierRange L₂) : skP g ∈ skewTraceless2 :=
  qShape_sub_mem (su2_range_shape g)

theorem mat2_eq (g : carrierRange L₂) :
    mat2 g = reP g • (1 : Matrix (Fin 2) (Fin 2) ℂ) + skP g :=
  (add_sub_cancel _ _).symm

/-- A member of the range has `2 b² + ‖v‖² = 2`, `b` its real part and `v` its skew part. -/
theorem range_norm_split (g : carrierRange L₂) :
    2 * reP g ^ 2 + frobInner (skP g) (skP g) = 2 := by
  have h2 : (mat2 g)ᴴ * mat2 g = 1 := mul_eq_one_comm.mp (su2_range_unitary g)
  have hgg : frobInner (mat2 g) (mat2 g) = 2 := by
    unfold frobInner
    rw [h2, Matrix.trace_one]
    simp
  have h11 : frobInner (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 := by
    unfold frobInner
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
    simp
  have h1v : frobInner (1 : Matrix (Fin 2) (Fin 2) ℂ) (skP g) = 0 := by
    unfold frobInner
    rw [Matrix.conjTranspose_one, Matrix.one_mul, (skP_mem g).2]
    rfl
  have hv1 : frobInner (skP g) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [frobInner_symm, h1v]
  rw [mat2_eq g] at hgg
  simp only [frobInner_add_left, frobInner_add_right, frobInner_smul_left,
    frobInner_smul_right, h11, h1v, hv1] at hgg
  linear_combination hgg

/-! ## Part 6. SQ4: the staple sum and the force as pairings -/

/-- **SQ4a (every simple group).**  On a box with every side at least two, at every link and
every configuration there are members `V p` of the range, one for each plaquette of the link,
such that the staple sum at the link moved by `g` is `Σ_p Re tr (V p · g)` and the force along
`X` is `Σ_p Re tr (X · V p)`: the same `V` in both. -/
theorem staple_pairing {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) :
    ∃ V : Plaquette4D N → carrierRange L,
      (∀ g : carrierRange L, stapleSumRange L e₀ (linkMul e₀ g U) =
        ∑ p ∈ linkStaplePlaquettes N e₀, trPair L 1 (V p * g)) ∧
      ∀ X : rangeTangent L, linkForceAlong L X e₀ U =
        ∑ p ∈ linkStaplePlaquettes N e₀, trPair L X.1 (V p) := by
  have hsh : ∀ p ∈ linkStaplePlaquettes N e₀,
      ∃ V : (Link4D N → carrierRange L) → carrierRange L,
        ∀ (U : Link4D N → carrierRange L) (g : carrierRange L),
          matrixPlaq L (plaquetteHolonomy4D (linkMul e₀ g U) p) =
            matrixPlaq L (V U * g) := by
    intro p hp
    obtain ⟨V, -, hV⟩ := class_shape hN e₀ hp (s := matrixPlaq L)
      (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u)
      (fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u)
    exact ⟨V, hV⟩
  choose! Vf hVf using hsh
  have hfun : ∀ g : carrierRange L, stapleSumRange L e₀ (linkMul e₀ g U) =
      ∑ p ∈ linkStaplePlaquettes N e₀, trPair L 1 (Vf p U * g) := by
    intro g
    unfold stapleSumRange
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hVf p hp U g, matrixPlaq_eq_trPair]
  refine ⟨fun p ↦ Vf p U, hfun, fun X ↦ ?_⟩
  have h1 := hasDerivAt_stapleSumRange_flow L hN e₀ X U 0
  rw [oneParam_zero, linkMul_one_eq] at h1
  have hfun' : (fun τ : ℝ ↦ stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U)) =
      fun τ : ℝ ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
        trPair L 1 (Vf p U * oneParam L X τ) :=
    funext fun τ ↦ hfun (oneParam L X τ)
  rw [hfun'] at h1
  have h2 : HasDerivAt (fun τ : ℝ ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
        trPair L 1 (Vf p U * oneParam L X τ))
      (∑ p ∈ linkStaplePlaquettes N e₀,
        trPair L (X.1 * 1) (Vf p U * oneParam L X 0)) 0 :=
    HasDerivAt.fun_sum fun p _ ↦ hasDerivAt_trPair (L := L) 1 (Vf p U) X 0
  refine (h1.unique h2).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [oneParam_zero, mul_one (Vf p U), Matrix.mul_one]

/-- The matrix of a tangent vector of the range of SU(2), as a `2 × 2` matrix. -/
def tan2 (X : rangeTangent L₂) : Matrix (Fin 2) (Fin 2) ℂ := X.1

private lemma re_trace_sum_mul {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace ((∑ i ∈ s, M i) * B)).re = ∑ i ∈ s, (Matrix.trace (M i * B)).re := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

private lemma re_trace_mul_split (W Y : Matrix (Fin 2) (Fin 2) ℂ) (b : ℝ) :
    (Matrix.trace (W * (b • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Y))).re =
      b * (Matrix.trace W).re + (Matrix.trace (W * Y)).re := by
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_one, Complex.smul_re, smul_eq_mul]

/-- The kernel's pairing with one, at SU(2), in `2 × 2` matrices. -/
private lemma trPair_one_mul (V g : carrierRange L₂) :
    trPair L₂ 1 (V * g) = (Matrix.trace (mat2 V * mat2 g)).re := by
  change (Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * (mat2 V * mat2 g))).re = _
  rw [Matrix.one_mul]

/-- The kernel's pairing with a tangent vector, at SU(2), in `2 × 2` matrices. -/
private lemma trPair_tangent (X : rangeTangent L₂) (V : carrierRange L₂) :
    trPair L₂ X.1 V = (Matrix.trace (mat2 V * tan2 X)).re := by
  change (Matrix.trace (tan2 X * mat2 V)).re = _
  rw [Matrix.trace_mul_comm]

/-- **SQ4b.**  On SU(2), at every configuration there is a matrix `W` of the shape of SQ1 such
that the staple sum at the link moved by `g` is `Re tr (W g)` and the force along `X` is
`Re tr (W X)`. -/
theorem su2_staple_pairing {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (e₀ : Link4D N) (U : Link4D N → carrierRange L₂) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ, QShape W ∧
      (∀ g : carrierRange L₂, stapleSumRange L₂ e₀ (linkMul e₀ g U) =
        (Matrix.trace (W * mat2 g)).re) ∧
      ∀ X : rangeTangent L₂, linkForceAlong L₂ X e₀ U =
        (Matrix.trace (W * tan2 X)).re := by
  obtain ⟨V, hV1, hV2⟩ := staple_pairing L₂ hN e₀ U
  refine ⟨∑ p ∈ linkStaplePlaquettes N e₀, mat2 (V p),
    qShape_sum _ _ fun p _ ↦ su2_range_shape (V p), fun g ↦ ?_, fun X ↦ ?_⟩
  · have hsum : (Matrix.trace ((∑ p ∈ linkStaplePlaquettes N e₀, mat2 (V p)) * mat2 g)).re =
        ∑ p ∈ linkStaplePlaquettes N e₀, (Matrix.trace (mat2 (V p) * mat2 g)).re :=
      re_trace_sum_mul _ _ _
    have hterms : (∑ p ∈ linkStaplePlaquettes N e₀, trPair L₂ 1 (V p * g)) =
        ∑ p ∈ linkStaplePlaquettes N e₀, (Matrix.trace (mat2 (V p) * mat2 g)).re :=
      Finset.sum_congr rfl fun p _ ↦ trPair_one_mul (V p) g
    exact ((hV1 g).trans hterms).trans hsum.symm
  · have hsum : (Matrix.trace ((∑ p ∈ linkStaplePlaquettes N e₀, mat2 (V p)) * tan2 X)).re =
        ∑ p ∈ linkStaplePlaquettes N e₀, (Matrix.trace (mat2 (V p) * tan2 X)).re :=
      re_trace_sum_mul _ _ _
    have hterms : (∑ p ∈ linkStaplePlaquettes N e₀, trPair L₂ X.1 (V p)) =
        ∑ p ∈ linkStaplePlaquettes N e₀, (Matrix.trace (mat2 (V p) * tan2 X)).re :=
      Finset.sum_congr rfl fun p _ ↦ trPair_tangent X (V p)
    exact ((hV2 X).trans hterms).trans hsum.symm

/-! ## Part 7. SQ5: the squared force, exactly -/

/-- **SQ5a.**  For every simple group: the squared force along `X` is at most `‖X‖²` times the
sum of the squared forces over the kernel's orthonormal basis. -/
theorem linkForceAlong_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) (U : Link4D N → carrierRange L) :
    linkForceAlong L X e₀ U ^ 2 ≤ frobInner X.1 X.1 * forceSq L e₀ U := by
  have hX : X.1 = linComb (canonicalLieBasis L)
      (fun a ↦ frobInner (canonicalLieBasis L a).1 X.1) := span_canonicalLieBasis L X
  have hXe : X = ⟨linComb (canonicalLieBasis L)
      (fun a ↦ frobInner (canonicalLieBasis L a).1 X.1), linComb_mem _ _⟩ := Subtype.ext hX
  have hf : linkForceAlong L X e₀ U = ∑ a, frobInner (canonicalLieBasis L a).1 X.1 *
      linkForceAlong L (canonicalLieBasis L a) e₀ U :=
    (congrArg (fun Z ↦ linkForceAlong L Z e₀ U) hXe).trans
      (linkForceAlong_linComb L hN e₀ _ U)
  have hP : frobInner X.1 X.1 = ∑ a, frobInner (canonicalLieBasis L a).1 X.1 ^ 2 := by
    have h1 : frobInner X.1 X.1 = frobInner (linComb (canonicalLieBasis L)
        (fun a ↦ frobInner (canonicalLieBasis L a).1 X.1)) X.1 := by rw [← hX]
    rw [h1]
    unfold linComb
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [frobInner_smul_left, sq]
  rw [hf, hP]
  unfold forceSq
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- On SU(2) the staple maximum is at most `√(A² + 2 · forceSq)`. -/
theorem su2_stapleAbsMax_sq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (U : Link4D N → carrierRange L₂) :
    stapleAbsMax L₂ e₀ U ^ 2 ≤ stapleSumRange L₂ e₀ U ^ 2 + 2 * forceSq L₂ e₀ U := by
  obtain ⟨W, -, hpair, hforce⟩ := su2_staple_pairing hN e₀ U
  have hS0 : 0 ≤ forceSq L₂ e₀ U := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hA : stapleSumRange L₂ e₀ U = (Matrix.trace W).re := by
    have h := hpair 1
    rw [linkMul_one_eq, mat2_one, Matrix.mul_one] at h
    exact h
  have hg : ∀ g : carrierRange L₂, stapleSumRange L₂ e₀ (linkMul e₀ g U) ^ 2 ≤
      stapleSumRange L₂ e₀ U ^ 2 + 2 * forceSq L₂ e₀ U := by
    intro g
    have hmem : skP g ∈ (rangeTangent L₂ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [su2_rangeTangent_eq]
      exact skP_mem g
    have hfY : linkForceAlong L₂ ⟨skP g, hmem⟩ e₀ U = (Matrix.trace (W * skP g)).re :=
      hforce ⟨skP g, hmem⟩
    have hcs : linkForceAlong L₂ ⟨skP g, hmem⟩ e₀ U ^ 2 ≤
        frobInner (skP g) (skP g) * forceSq L₂ e₀ U :=
      linkForceAlong_sq_le L₂ hN e₀ ⟨skP g, hmem⟩ U
    have hv0 : 0 ≤ frobInner (skP g) (skP g) := by
      rw [frobInner_self_eq_frobNorm_sq]
      exact sq_nonneg _
    have e1 : (Matrix.trace (W * mat2 g)).re =
        reP g * (Matrix.trace W).re + (Matrix.trace (W * skP g)).re := by
      rw [mat2_eq g]
      exact re_trace_mul_split W (skP g) (reP g)
    have hval : stapleSumRange L₂ e₀ (linkMul e₀ g U) =
        reP g * stapleSumRange L₂ e₀ U + linkForceAlong L₂ ⟨skP g, hmem⟩ e₀ U := by
      rw [hpair g, e1, hA, hfY]
    rw [hval]
    exact key_ineq hv0 hS0 (range_norm_split g) hcs
  have hN0 : 0 ≤ stapleAbsMax L₂ e₀ U :=
    le_trans (abs_nonneg _) (abs_stapleSumRange_le_stapleAbsMax L₂ e₀ U)
  have hR0 : 0 ≤ stapleSumRange L₂ e₀ U ^ 2 + 2 * forceSq L₂ e₀ U := by
    have := sq_nonneg (stapleSumRange L₂ e₀ U)
    linarith
  have hle : stapleAbsMax L₂ e₀ U ≤
      Real.sqrt (stapleSumRange L₂ e₀ U ^ 2 + 2 * forceSq L₂ e₀ U) := by
    unfold stapleAbsMax
    refine csSup_le ⟨_, ⟨1, Set.mem_univ _, rfl⟩⟩ ?_
    rintro x ⟨g, -, rfl⟩
    exact Real.abs_le_sqrt (hg g)
  calc stapleAbsMax L₂ e₀ U ^ 2
      ≤ Real.sqrt (stapleSumRange L₂ e₀ U ^ 2 + 2 * forceSq L₂ e₀ U) ^ 2 :=
        pow_le_pow_left₀ hN0 hle 2
    _ = stapleSumRange L₂ e₀ U ^ 2 + 2 * forceSq L₂ e₀ U := Real.sq_sqrt hR0

/-- **SQ5b. THE SQUARED FORCE OF SU(2), EXACTLY.**  On a box with every side at least two, at
every link and every configuration: `forceSq = (1/2) (stapleAbsMax² - stapleSumRange²)`. -/
theorem su2_forceSq_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (e₀ : Link4D N) (U : Link4D N → carrierRange L₂) :
    forceSq L₂ e₀ U =
      1 / 2 * (stapleAbsMax L₂ e₀ U ^ 2 - stapleSumRange L₂ e₀ U ^ 2) := by
  have hle := forceSq_le_of_clifford L₂ hN e₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (fun X ↦ su2_tangent_sq X) U
  have hge := su2_stapleAbsMax_sq_le hN e₀ U
  linarith

/-! ## Part 8. SQ6: the multiplier identity with the squared force substituted -/

/-- **SQ6.**  For a compact group and continuous functions `A`, `Nn` of the configuration with
`|A| ≤ Nn`, a function `S = c₀ (Nn² - A²)` and `0 < η`: the identity
`β E[S / D] = κ E[A / D] + E[S / D²]`, `D = Nn + η + A`, reads
`β c₀ E[(Nn² - A²) / D] = E[(κ A D + c₀ (Nn² - A²)) / D²]`. -/
theorem closed_form_of_identity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {S A Nn : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hNn : Continuous Nn) {c₀ κ η : ℝ} (hη : 0 < η)
    (hAN : ∀ U, |A U| ≤ Nn U) (hSeq : ∀ U, S U = c₀ * (Nn U ^ 2 - A U ^ 2))
    (hid : β * ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U)) =
      κ * ymExpect4D G s β N (fun U ↦ A U / (Nn U + η + A U)) +
        ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U) ^ 2)) :
    β * (c₀ * ymExpect4D G s β N
        (fun U ↦ (Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U))) =
      ymExpect4D G s β N (fun U ↦
        (κ * A U * (Nn U + η + A U) + c₀ * (Nn U ^ 2 - A U ^ 2)) /
          (Nn U + η + A U) ^ 2) := by
  have hDpos : ∀ U, 0 < Nn U + η + A U := fun U ↦ by
    have h1 := abs_le.mp (hAN U)
    linarith [h1.1]
  have hDc : Continuous fun U : Link4D N → G ↦ Nn U + η + A U :=
    (hNn.add continuous_const).add hA
  have hQc : Continuous fun U : Link4D N → G ↦ Nn U ^ 2 - A U ^ 2 :=
    (hNn.pow 2).sub (hA.pow 2)
  have hcA : Continuous fun U : Link4D N → G ↦ A U / (Nn U + η + A U) :=
    hA.div hDc fun U ↦ (hDpos U).ne'
  have hcS2 : Continuous fun U : Link4D N → G ↦
      c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U) ^ 2) :=
    continuous_const.mul (hQc.div (hDc.pow 2) fun U ↦ (pow_pos (hDpos U) 2).ne')
  have f1 : (fun U : Link4D N → G ↦ S U / (Nn U + η + A U)) =
      fun U ↦ c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U)) := by
    funext U
    rw [hSeq U, mul_div_assoc]
  have f2 : (fun U : Link4D N → G ↦ S U / (Nn U + η + A U) ^ 2) =
      fun U ↦ c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U) ^ 2) := by
    funext U
    rw [hSeq U, mul_div_assoc]
  have f3 : (fun U : Link4D N → G ↦
        (κ * A U * (Nn U + η + A U) + c₀ * (Nn U ^ 2 - A U ^ 2)) /
          (Nn U + η + A U) ^ 2) =
      fun U ↦ κ * (A U / (Nn U + η + A U)) +
        c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U) ^ 2) := by
    funext U
    exact split_quot κ (A U) c₀ (Nn U ^ 2 - A U ^ 2) (hDpos U).ne'
  have e1 : ymExpect4D G s β N
        (fun U ↦ c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U))) =
      c₀ * ymExpect4D G s β N (fun U ↦ (Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U)) :=
    ymExpect4D_const_mul G s β N c₀ _
  have e2 : ymExpect4D G s β N (fun U ↦ κ * (A U / (Nn U + η + A U))) =
      κ * ymExpect4D G s β N (fun U ↦ A U / (Nn U + η + A U)) :=
    ymExpect4D_const_mul G s β N κ _
  have hcκA : Continuous fun U : Link4D N → G ↦ κ * (A U / (Nn U + η + A U)) :=
    continuous_const.mul hcA
  have e3 : ymExpect4D G s β N (fun U ↦ κ * (A U / (Nn U + η + A U)) +
        c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U) ^ 2)) =
      ymExpect4D G s β N (fun U ↦ κ * (A U / (Nn U + η + A U))) +
        ymExpect4D G s β N (fun U ↦ c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U) ^ 2)) :=
    ymExpect4D_add G hs β N hcκA hcS2
  rw [f1, f2, e1] at hid
  rw [f3, e3, e2]
  exact hid

/-- **SQ6b.**  The same substitution in an inequality: from `β E[S / D] ≤ K` and
`S = c₀ (Nn² - A²)`, `D = Nn + η + A`: `β c₀ E[(Nn² - A²) / D] ≤ K`. -/
theorem bound_of_identity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (β : ℝ) {S A Nn : (Link4D N → G) → ℝ} {c₀ η K : ℝ}
    (hSeq : ∀ U, S U = c₀ * (Nn U ^ 2 - A U ^ 2))
    (h : β * ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U)) ≤ K) :
    β * (c₀ * ymExpect4D G s β N
        (fun U ↦ (Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U))) ≤ K := by
  have f1 : (fun U : Link4D N → G ↦ S U / (Nn U + η + A U)) =
      fun U ↦ c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U)) := by
    funext U
    rw [hSeq U, mul_div_assoc]
  have e1 : ymExpect4D G s β N
        (fun U ↦ c₀ * ((Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U))) =
      c₀ * ymExpect4D G s β N (fun U ↦ (Nn U ^ 2 - A U ^ 2) / (Nn U + η + A U)) :=
    ymExpect4D_const_mul G s β N c₀ _
  rw [f1, e1] at h
  exact h

/-! ## Part 9. SQ7: the sharp identity and the bound with its numbers -/

/-- **SQ7 (every simple group).**  If the squared force at a link is `c₀ (N² - A²)` at every
configuration, then on a box with every side at least two, at every real `β` and every
`η > 0`, with `D = N + η + A` and `κ = lieDim / repDim`:
`β c₀ E[(N² - A²) / D] = E[(κ A D + c₀ (N² - A²)) / D²]`. -/
theorem sharp_identity_of_forceSq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ)
    {η : ℝ} (hη : 0 < η) {c₀ : ℝ}
    (hF : ∀ U : Link4D N → carrierRange L, forceSq L e₀ U =
      c₀ * (stapleAbsMax L e₀ U ^ 2 - stapleSumRange L e₀ U ^ 2)) :
    β * (c₀ * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ (stapleAbsMax L e₀ U ^ 2 - stapleSumRange L e₀ U ^ 2) /
          (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U))) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β N (fun U ↦
        ((lieDim L : ℝ) / (L.repDim : ℝ) * stapleSumRange L e₀ U *
              (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U) +
            c₀ * (stapleAbsMax L e₀ U ^ 2 - stapleSumRange L e₀ U ^ 2)) /
          (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U) ^ 2) := by
  have hNc : Continuous fun U : Link4D N → carrierRange L ↦ stapleAbsMax L e₀ U + η :=
    (continuous_stapleAbsMax L e₀).add continuous_const
  have hpos : ∀ U : Link4D N → carrierRange L,
      0 < stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U := fun U ↦ by
    have h1 := abs_le.mp (abs_stapleSumRange_le_stapleAbsMax L e₀ U)
    linarith [h1.1]
  have hid : β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ forceSq L e₀ U / (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U)) =
      ((lieDim L : ℝ) / (L.repDim : ℝ)) * ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ stapleSumRange L e₀ U /
            (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U)) +
        ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ forceSq L e₀ U /
            (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U) ^ 2) :=
    multiplier_force_identity L hN e₀ β hNc
      (fun X t U ↦ by rw [stapleAbsMax_linkMul]) hpos
  exact closed_form_of_identity (continuous_matrixPlaq L) β
    (continuous_stapleSumRange L e₀) (continuous_stapleAbsMax L e₀) hη
    (fun U ↦ abs_stapleSumRange_le_stapleAbsMax L e₀ U) hF hid

/-- The constant `lieDim / repDim` of the multiplier identity is `3/2` at SU(2). -/
theorem su2_lieDim_div_repDim :
    (lieDim su2IsCompactConnectedSimpleLieGroup : ℝ) /
      (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) = 3 / 2 := by
  have hd : ((su2IsCompactConnectedSimpleLieGroup.repDim : ℕ) : ℝ) = 2 := by
    change ((2 : ℕ) : ℝ) = 2
    norm_num
  rw [su2_lieDim, hd]
  norm_num

/-- **SQ7a. THE ONE-LINK IDENTITY OF SU(2) IN `A` AND `N` ALONE.**  On a box with every side at
least two, at every link, every real `β` and every `η > 0`, with `D = N + η + A`:
`β (1/2) E[(N² - A²) / D] = E[((3/2) A D + (1/2) (N² - A²)) / D²]`. -/
theorem su2_sharp_identity {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (e₀ : Link4D N) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    β * (1 / 2 * ymExpect4D (carrierRange L₂) (matrixPlaq L₂) β N
        (fun U ↦ (stapleAbsMax L₂ e₀ U ^ 2 - stapleSumRange L₂ e₀ U ^ 2) /
          (stapleAbsMax L₂ e₀ U + η + stapleSumRange L₂ e₀ U))) =
      ymExpect4D (carrierRange L₂) (matrixPlaq L₂) β N (fun U ↦
        (3 / 2 * stapleSumRange L₂ e₀ U *
              (stapleAbsMax L₂ e₀ U + η + stapleSumRange L₂ e₀ U) +
            1 / 2 * (stapleAbsMax L₂ e₀ U ^ 2 - stapleSumRange L₂ e₀ U ^ 2)) /
          (stapleAbsMax L₂ e₀ U + η + stapleSumRange L₂ e₀ U) ^ 2) := by
  have h := sharp_identity_of_forceSq L₂ hN e₀ β hη (fun U ↦ su2_forceSq_eq hN e₀ U)
  rw [su2_lieDim_div_repDim] at h
  exact h

/-- **SQ7b. THE ONE-LINK SUB-EQUIPARTITION OF SU(2), WITH ITS NUMBERS.**  On a box with every
side at least two, at every link, every real `β` and every `η > 0`:
`β E[(N² - A²) / (N + η + A)] ≤ 3/2`. -/
theorem su2_sharp_subEquipartition {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    β * ymExpect4D (carrierRange L₂) (matrixPlaq L₂) β N
        (fun U ↦ (stapleAbsMax L₂ e₀ U ^ 2 - stapleSumRange L₂ e₀ U ^ 2) /
          (stapleAbsMax L₂ e₀ U + η + stapleSumRange L₂ e₀ U)) ≤ 3 / 2 := by
  have h := bound_of_identity β (fun U ↦ su2_forceSq_eq hN e₀ U)
    (su2_subEquipartition hN e₀ β hη)
  rw [su2_lieDim_div_repDim] at h
  linarith

end

end Aperanton.Su2SharpEquipartition4D
