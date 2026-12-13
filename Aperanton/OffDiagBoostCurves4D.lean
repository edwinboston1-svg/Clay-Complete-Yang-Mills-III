/-
  Aperanton/OffDiagBoostCurves4D.lean -- THE CURVES OF THE DATUM: THE GENERATORS ROTATED IN THE
  PLANE OF THE TIME AND THE FIRST AXIS OF THE SPACE, AT THE ANGLES OF AN INTERVAL, ARE A FAMILY
  `SumCurves`.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4,
  row C1 (staked 2026-11-17 05:42 EST, before any line of this file), and section 52.7.
  Seat bb5b99c7, 2026-11-18.

  `S` is a family with the four properties (`OffDiagOSHyp S`), invariant under `O(4)` at every
  order; `K` is the complexified space of its datum; `rot01Angle σ` is the rotation of the angle
  `σ` in the plane of the time and the first axis of the space.

  What is proved.
   C1a `rot_slab`: a function with its support in a ball of radius `R` and in a slab of times,
       rotated by `(c, s)`, has its support in the slab widened by `(|1 − c| + |s|) R`.
   C1b `exists_uniform_class`: every generator `P` has a radius `δ > 0` and a class `(r, n)` of
       section 42 that holds its rotations at every angle `|σ| ≤ δ`.
   C1c `RotGen`: a generator with such a radius and class; `curveV hS x σ` is the vector of `x.P`
       rotated by `σ`; `exists_rotGen`: every generator is the generator of one.
   C1d `inner_curveV_sum`: the Gram of two curves depends on the sum of the angles.
   C1e `continuous_rotTens_l1`, `continuousOn_curveV`: the curve is continuous on its interval.
   C1  `datum_sumCurves`: the curves are a family `SumCurves` of section 49.
   Known answer: `curveV_zero`, the curve at the angle `0` is the vector of the generator.

  NOT proved here: rows C2 to C6; a boost; anything about a lattice.  The four-dimensional
  continuum gap is not proved.  Classical (Fröhlich 1980; Klein and Landau 1981).  W = 0; the
  claim is the build.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeSpaceRot4D
import Aperanton.OffDiagTimeGapLimit4D
import Aperanton.SymmetricCurves

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle rot01Angle_zero rot01Angle_add
  rot01Angle_neg_mul_self)

noncomputable section

/-! ## C1a. The support of a rotated function -/

/-- **C1a.** A function with its support in the ball of radius `R` and in the slab `[lo, hi]` of
times, rotated by the planar rotation `(c, s)`, has its support in the slab widened by
`(|1 − c| + |s|) R`. -/
lemma rot_slab {f : SchwartzMap Spacetime4 ℂ} {R lo hi : ℝ} (hR : 0 < R)
    (hBdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hSlab : ∀ v : Spacetime4, f v ≠ 0 → lo ≤ v 0 ∧ v 0 ≤ hi)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) {v : Spacetime4}
    (hv : o4Fn (rot01Orthogonal c s h) f v ≠ 0) :
    lo - (|1 - c| + |s|) * R ≤ v 0 ∧ v 0 ≤ hi + (|1 - c| + |s|) * R := by
  have hsl := hSlab (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) hv
  have hb := hBdd (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) hv
  rw [euclidNormSq4_eq] at hb
  have hv0 : v 0 = c * (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) 0 -
      s * (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) 1 := by
    rw [← rot01_apply_zero c s h, o4_apply_inv]
  generalize o4Equiv4 (rot01Orthogonal c s h)⁻¹ v = w at hsl hb hv0
  have hw0 : |w 0| ≤ R := by
    have h0 : (w 0) ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    exact abs_le_of_sq_le_sq h0 hR.le
  have hw1 : |w 1| ≤ R := by
    have h0 : (w 1) ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
    exact abs_le_of_sq_le_sq h0 hR.le
  have ha : |(1 - c) * w 0| ≤ |1 - c| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg _)
  have hb' : |s * w 1| ≤ |s| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
  have ha1 := le_abs_self ((1 - c) * w 0)
  have ha2 := neg_abs_le ((1 - c) * w 0)
  have hb1 := le_abs_self (s * w 1)
  have hb2 := neg_abs_le (s * w 1)
  have e : v 0 = w 0 - (1 - c) * w 0 - s * w 1 := by
    rw [hv0]
    ring
  constructor
  · rw [e]
    nlinarith [hsl.1]
  · rw [e]
    nlinarith [hsl.2]

/-! ## C1b. One class for the rotations of a generator at the angles of an interval -/

/-- **C1b.** Every generator has a radius `δ > 0` and a class of section 42 that holds its
rotations at every angle `|σ| ≤ δ`.  With `m` below every lower time and every gap of its slabs
and `R` a radius of its supports, `δ = m / (8R)` serves: the slabs widen by at most `m / 4`. -/
theorem exists_uniform_class (P : PChain) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ ∀ σ : ℝ, |σ| ≤ δ →
      InClass P.r n (fun k ↦ o4Fn (rot01Angle σ) (P.f k)) := by
  obtain ⟨tLow, tHigh, R, hR, hReal, hBdd, hSlab, hPos, hLH, hOrd⟩ := P.hex
  obtain ⟨m₁, hm₁, hm₁le⟩ := exists_pos_le_of_finite (Finset.univ : Finset (Fin P.r)) tLow
    (fun k _ ↦ hPos k)
  obtain ⟨m₂, hm₂, hm₂le⟩ := exists_pos_le_of_finite
    (Finset.univ.filter (fun p : Fin P.r × Fin P.r ↦ p.1 < p.2))
    (fun p ↦ tLow p.2 - tHigh p.1)
    (fun p hp ↦ sub_pos.mpr (hOrd p.1 p.2 (Finset.mem_filter.mp hp).2))
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = min m₁ m₂ := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hm_def]
    exact lt_min hm₁ hm₂
  have hmLow : ∀ k : Fin P.r, m ≤ tLow k := fun k ↦ by
    rw [hm_def]
    exact (min_le_left _ _).trans (hm₁le k (Finset.mem_univ k))
  have hmGap : ∀ i j : Fin P.r, i < j → m ≤ tLow j - tHigh i := fun i j hij ↦ by
    rw [hm_def]
    exact (min_le_right _ _).trans
      (hm₂le (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  obtain ⟨n, hn⟩ := exists_nat_ge (max R (2 / m))
  have hnR : R ≤ (n : ℝ) + 1 := by linarith [le_max_left R (2 / m)]
  have hn2 : 2 / m ≤ (n : ℝ) + 1 := by linarith [le_max_right R (2 / m)]
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgap : 1 / ((n : ℝ) + 1) ≤ m / 2 := by
    rw [div_le_iff₀ hnpos]
    have h := (div_le_iff₀ hm).mp hn2
    nlinarith
  have h8R : (0 : ℝ) < 8 * R := by linarith
  refine ⟨m / (8 * R), n, div_pos hm h8R, fun σ hσ ↦ ?_⟩
  have hw : (|1 - Real.cos σ| + |Real.sin σ|) * R ≤ m / 4 := by
    have h1 : |1 - Real.cos σ| ≤ |σ| := by
      have h := Real.abs_cos_sub_cos_le 0 σ
      rwa [Real.cos_zero, zero_sub, abs_neg] at h
    have h2 : |Real.sin σ| ≤ |σ| := Real.abs_sin_le_abs
    have h3 : |σ| * (8 * R) ≤ m := (le_div_iff₀ h8R).mp hσ
    have e1 := mul_le_mul_of_nonneg_right h1 hR.le
    have e2 := mul_le_mul_of_nonneg_right h2 hR.le
    nlinarith [e1, e2, h3]
  refine ⟨fun k ↦ tLow k - m / 4, fun k ↦ tHigh k + m / 4,
    ⟨hnpos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro k v
    exact hReal k _
  · intro k v hv
    have hb := hBdd k (o4Equiv4 (rot01Angle σ)⁻¹ v) hv
    rw [euclidNormSq4_o4Equiv4] at hb
    exact hb.trans (pow_le_pow_left₀ hR.le hnR 2)
  · intro k v hv
    have h := rot_slab hR (hBdd k) (hSlab k) (Real.cos σ) (Real.sin σ)
      (Real.cos_sq_add_sin_sq σ) hv
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro k
    show 0 < tLow k - m / 4
    linarith [hmLow k]
  · intro k
    show tLow k - m / 4 ≤ tHigh k + m / 4
    linarith [hLH k]
  · intro i j hij
    show tHigh i + m / 4 < tLow j - m / 4
    linarith [hmGap i j hij]
  · intro k
    show 1 / ((n : ℝ) + 1) ≤ tLow k - m / 4
    linarith [hmLow k]
  · intro i j hij
    show tHigh i + m / 4 + 1 / ((n : ℝ) + 1) ≤ tLow j - m / 4
    linarith [hmGap i j hij]

/-! ## C1c. The generators with a radius, and their curves -/

/-- **A GENERATOR WITH A RADIUS OF ANGLES** and a class that holds its rotations at the angles of
the radius. -/
structure RotGen where
  /-- The generator. -/
  P : PChain
  /-- The radius of the angles. -/
  δ : ℝ
  /-- The index of the class. -/
  n : ℕ
  hδ : 0 < δ
  hcls : ∀ σ : ℝ, |σ| ≤ δ → InClass P.r n (fun k ↦ o4Fn (rot01Angle σ) (P.f k))

/-- **C1c.** Every generator is the generator of a `RotGen`. -/
theorem exists_rotGen (P : PChain) : ∃ x : RotGen, x.P = P := by
  obtain ⟨δ, n, hδ, h⟩ := exists_uniform_class P
  exact ⟨⟨P, δ, n, hδ, h⟩, rfl⟩

/-- The generator is admissible at the rotations of its radius. -/
lemma RotGen.adm (x : RotGen) {σ : ℝ} (hσ : |σ| ≤ x.δ) : x.P.O4Adm (rot01Angle σ) := by
  obtain ⟨tLow, tHigh, hsb, -⟩ := x.hcls σ hσ
  exact ⟨tLow, tHigh, _, hsb⟩

/-- The rotated functions, as a tuple of the class. -/
def RotGen.cls (x : RotGen) {σ : ℝ} (hσ : |σ| ≤ x.δ) : ClassT x.P.r x.n :=
  ⟨fun k ↦ o4Fn (rot01Angle σ) (x.P.f k), x.hcls σ hσ⟩

/-- The generator of the tuple is the rotated generator. -/
lemma RotGen.cGen_cls (x : RotGen) {σ : ℝ} (hσ : |σ| ≤ x.δ) :
    cGen (x.cls hσ) = x.P.o4 (rot01Angle σ) := by
  rw [PChain.o4_of (x.adm hσ)]
  exact PChain.eq_of_f rfl

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **THE CURVE OF A GENERATOR**: the vector of the generator rotated by the angle `σ`. -/
def curveV (hS : OffDiagOSHyp S) (x : RotGen) (σ : ℝ) : OSHilbertC (osDataOfOffDiag hS) :=
  chainVec hS (x.P.o4 (rot01Angle σ))

/-- **Known answer.** The curve at the angle `0` is the vector of the generator. -/
theorem curveV_zero (hS : OffDiagOSHyp S) (x : RotGen) : curveV hS x 0 = chainVec hS x.P := by
  unfold curveV
  rw [rot01Angle_zero, PChain.o4_one]

/-! ## C1d. The Gram depends on the sum of the angles -/

/-- **C1d.** For a family invariant under `O(4)` at every order, the Gram of two curves at the
angles `θ`, `φ` is the Gram at `θ'`, `φ'` when `θ + φ = θ' + φ'`, the four angles in the radii. -/
theorem inner_curveV_sum (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {θ θ' φ φ' : ℝ} (hθ : |θ| ≤ x.δ) (hθ' : |θ'| ≤ x.δ) (hφ : |φ| ≤ y.δ)
    (hφ' : |φ'| ≤ y.δ) (hsum : θ + φ = θ' + φ') :
    inner ℂ (curveV hS x θ) (curveV hS y φ) = inner ℂ (curveV hS x θ') (curveV hS y φ') := by
  have hA : TimeRev (rot01Angle (-(θ' - θ))) := rot01_timeRev _ _ _
  have e1 : rot01Angle (-(θ' - θ)) * rot01Angle θ' = rot01Angle θ := by
    rw [← rot01Angle_add]
    congr 1
    ring
  have e2 : rot01Angle (-(θ' - θ)) * rot01Angle φ = rot01Angle φ' := by
    rw [← rot01Angle_add]
    congr 1
    linarith
  have hP : (x.P.o4 (rot01Angle θ')).O4Adm (rot01Angle (-(θ' - θ))) := by
    rw [PChain.o4Adm_o4_iff (x.adm hθ'), e1]
    exact x.adm hθ
  have hQ : (y.P.o4 (rot01Angle φ)).O4Adm (rot01Angle (-(θ' - θ))) := by
    rw [PChain.o4Adm_o4_iff (y.adm hφ), e2]
    exact y.adm hφ'
  have h := kern_o4_symm ho4 hA hP hQ
  rw [PChain.o4_o4 _ (x.adm hθ'), e1, PChain.o4_o4 _ (y.adm hφ), e2] at h
  unfold curveV
  rw [inner_chainVec, inner_chainVec, h]

/-! ## C1e. The continuity of a curve on its interval -/

/-- The distance of the vectors of two generators in the complexified space is the distance of
their real vectors. -/
lemma norm_chainVec_sub (hS : OffDiagOSHyp S) (P Q : PChain) :
    ‖chainVec hS P - chainVec hS Q‖ =
      ‖osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1) -
        osEmbed (osDataOfOffDiag hS) (Finsupp.single Q 1)‖ := by
  have e : ∀ a b : OSHilbert (osDataOfOffDiag hS),
      Cx.ofReal (a - b) = Cx.ofReal a - Cx.ofReal b := by
    intro a b
    have h1 : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
    rw [h1, Cx.ofReal_add, Cx.ofReal_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      sub_eq_add_neg]
  unfold chainVec
  rw [← e, Cx.norm_ofReal]

/-- The inverse of the rotation of the angle `σ` is the rotation of the angle `−σ`. -/
lemma inv_rot01Angle (σ : ℝ) : (rot01Angle σ)⁻¹ = rot01Angle (-σ) :=
  (eq_inv_of_mul_eq_one_left (rot01Angle_neg_mul_self σ)).symm

/-- A point moved by the inverse of the rotation of the angle `σ` is continuous in `σ`. -/
lemma continuous_rot_apply (v : Spacetime4) :
    Continuous fun σ : ℝ ↦ o4Equiv4 (rot01Angle σ)⁻¹ v := by
  have hc : Continuous fun σ : ℝ ↦ Real.cos (-σ) := Real.continuous_cos.comp continuous_neg
  have hs : Continuous fun σ : ℝ ↦ Real.sin (-σ) := Real.continuous_sin.comp continuous_neg
  refine continuous_pi fun μ ↦ ?_
  rcases fin4_cases' μ with rfl | rfl | rfl | rfl
  · have e : (fun σ : ℝ ↦ o4Equiv4 (rot01Angle σ)⁻¹ v 0) =
        fun σ ↦ Real.cos (-σ) * v 0 - Real.sin (-σ) * v 1 := by
      funext σ
      rw [inv_rot01Angle]
      exact rot01_apply_zero _ _ _ v
    rw [e]
    exact (hc.mul continuous_const).sub (hs.mul continuous_const)
  · have e : (fun σ : ℝ ↦ o4Equiv4 (rot01Angle σ)⁻¹ v 1) =
        fun σ ↦ Real.sin (-σ) * v 0 + Real.cos (-σ) * v 1 := by
      funext σ
      rw [inv_rot01Angle]
      exact rot01_apply_one _ _ _ v
    rw [e]
    exact (hs.mul continuous_const).add (hc.mul continuous_const)
  · have e : (fun σ : ℝ ↦ o4Equiv4 (rot01Angle σ)⁻¹ v 2) = fun _ ↦ v 2 := by
      funext σ
      rw [inv_rot01Angle]
      exact rot01_apply_two _ _ _ v
    rw [e]
    exact continuous_const
  · have e : (fun σ : ℝ ↦ o4Equiv4 (rot01Angle σ)⁻¹ v 3) = fun _ ↦ v 3 := by
      funext σ
      rw [inv_rot01Angle]
      exact rot01_apply_three _ _ _ v
    rw [e]
    exact continuous_const

/-- The product of the rotated functions of a generator, as a function of the angle and the
points. -/
def rotTens (P : PChain) (σ : ℝ) (z : SpacetimeN P.r) : ℂ :=
  ∏ j : Fin P.r, P.f j (o4Equiv4 (rot01Angle σ)⁻¹ (z j))

lemma continuous_rotTens_angle (P : PChain) (z : SpacetimeN P.r) :
    Continuous fun σ : ℝ ↦ rotTens P σ z := by
  unfold rotTens
  exact continuous_finsetProd _ fun j _ ↦ (P.f j).continuous.comp (continuous_rot_apply (z j))

lemma continuous_rotTens_point (P : PChain) (σ : ℝ) : Continuous (rotTens P σ) := by
  unfold rotTens
  exact continuous_finsetProd _ fun j _ ↦
    (P.f j).continuous.comp ((o4Equiv4 (rot01Angle σ)⁻¹).continuous.comp (continuous_apply j))

lemma norm_le_seminorm_one (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    ‖f v‖ ≤ SchwartzMap.seminorm ℂ 0 0 f := by
  have h := SchwartzMap.le_seminorm ℂ 0 0 f v
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h

/-- The product of the rotated functions vanishes outside the ball of the radius of the
supports, at every angle. -/
lemma rotTens_eq_zero_of_far (P : PChain) {R : ℝ} (hR : 0 < R)
    (hBdd : ∀ (k : Fin P.r) (v : Spacetime4), P.f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (σ : ℝ)
    {z : SpacetimeN P.r} (hz : z ∉ Metric.closedBall (0 : SpacetimeN P.r) R) :
    rotTens P σ z = 0 := by
  by_contra hne
  apply hz
  rw [mem_closedBall_zero_iff]
  unfold rotTens at hne
  have hall := Finset.prod_ne_zero_iff.mp hne
  refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun j ↦ (pi_norm_le_iff_of_nonneg hR.le).mpr
    fun μ ↦ ?_
  have hb := hBdd j _ (hall j (Finset.mem_univ j))
  rw [euclidNormSq4_o4Equiv4] at hb
  have hμ : (z j μ) ^ 2 ≤ euclidNormSq4 (z j) :=
    Finset.single_le_sum (f := fun ν : Fin 4 ↦ (z j ν) ^ 2) (fun ν _ ↦ sq_nonneg _)
      (Finset.mem_univ μ)
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq (hμ.trans hb) hR.le

/-- **C1e.** The `L¹` distance of the product of the rotated functions at the angle `σ` from the
product at the angle `σ₀` is continuous in `σ`. -/
theorem continuous_rotTens_l1 (P : PChain) (σ₀ : ℝ) :
    Continuous fun σ : ℝ ↦ ∫ z : SpacetimeN P.r, ‖rotTens P σ z - rotTens P σ₀ z‖ := by
  obtain ⟨tLow, tHigh, R, hR, hReal, hBdd, -⟩ := P.hex
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∏ j : Fin P.r, SchwartzMap.seminorm ℂ 0 0 (P.f j) := ⟨_, rfl⟩
  have hMb : ∀ (σ : ℝ) (z : SpacetimeN P.r), ‖rotTens P σ z‖ ≤ M := by
    intro σ z
    unfold rotTens
    rw [norm_prod, hM]
    exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ norm_le_seminorm_one _ _
  refine MeasureTheory.continuous_of_dominated
    (bound := (Metric.closedBall (0 : SpacetimeN P.r) R).indicator fun _ ↦ 2 * M) ?_ ?_ ?_ ?_
  · intro σ
    exact ((continuous_rotTens_point P σ).sub
      (continuous_rotTens_point P σ₀)).norm.aestronglyMeasurable
  · intro σ
    refine Eventually.of_forall fun z ↦ ?_
    rw [norm_norm]
    by_cases hz : z ∈ Metric.closedBall (0 : SpacetimeN P.r) R
    · rw [Set.indicator_of_mem hz]
      calc ‖rotTens P σ z - rotTens P σ₀ z‖ ≤ ‖rotTens P σ z‖ + ‖rotTens P σ₀ z‖ :=
            norm_sub_le _ _
        _ ≤ M + M := add_le_add (hMb σ z) (hMb σ₀ z)
        _ = 2 * M := by ring
    · rw [Set.indicator_of_notMem hz, rotTens_eq_zero_of_far P hR hBdd σ hz,
        rotTens_eq_zero_of_far P hR hBdd σ₀ hz, sub_zero, norm_zero]
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : SpacetimeN P.r) R))
  · refine Eventually.of_forall fun z ↦ ?_
    exact ((continuous_rotTens_angle P z).sub continuous_const).norm

/-- **C1e.** The curve of a generator is continuous on the interval of its radius. -/
theorem continuousOn_curveV (hS : OffDiagOSHyp S) (x : RotGen) :
    ContinuousOn (curveV hS x) (Set.Icc (-x.δ) x.δ) := by
  obtain ⟨B, hB0, hB⟩ := norm_sq_class_le hS x.P.r x.n
  intro σ₀ hσ₀
  have hσ₀' : |σ₀| ≤ x.δ := abs_le.mpr hσ₀
  have hI := continuous_rotTens_l1 x.P σ₀
  have hI0 : (∫ z : SpacetimeN x.P.r, ‖rotTens x.P σ₀ z - rotTens x.P σ₀ z‖) = 0 := by simp
  have hlim : Tendsto
      (fun σ : ℝ ↦ Real.sqrt B * ∫ z : SpacetimeN x.P.r, ‖rotTens x.P σ z - rotTens x.P σ₀ z‖)
      (𝓝[Set.Icc (-x.δ) x.δ] σ₀) (𝓝 0) := by
    have h : Tendsto
        (fun σ : ℝ ↦ Real.sqrt B * ∫ z : SpacetimeN x.P.r, ‖rotTens x.P σ z - rotTens x.P σ₀ z‖)
        (𝓝 σ₀)
        (𝓝 (Real.sqrt B * ∫ z : SpacetimeN x.P.r, ‖rotTens x.P σ₀ z - rotTens x.P σ₀ z‖)) :=
      ((continuous_const (y := Real.sqrt B)).mul hI).tendsto σ₀
    rw [hI0, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun σ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : |σ| ≤ x.δ := abs_le.mpr hσ
  have hest := hB (x.cls hσ') (x.cls hσ₀')
  rw [x.cGen_cls hσ', x.cGen_cls hσ₀'] at hest
  have hint : (∫ z : SpacetimeN x.P.r, ‖tens (x.cls hσ') z - tens (x.cls hσ₀') z‖) =
      ∫ z : SpacetimeN x.P.r, ‖rotTens x.P σ z - rotTens x.P σ₀ z‖ := rfl
  rw [hint] at hest
  have hI_nonneg : 0 ≤ ∫ z : SpacetimeN x.P.r, ‖rotTens x.P σ z - rotTens x.P σ₀ z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  show ‖chainVec hS (x.P.o4 (rot01Angle σ)) - chainVec hS (x.P.o4 (rot01Angle σ₀))‖ ≤ _
  rw [norm_chainVec_sub]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) hI_nonneg)
    two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt hB0]
  exact hest

/-! ## C1. The curves of the datum are a family `SumCurves` -/

/-- **C1: THE CURVES OF THE DATUM.**  For a family with the four properties, invariant under
`O(4)` at every order: the curves `σ ↦ [x.P rotated by σ]`, `|σ| ≤ x.δ`, are a family `SumCurves`
of section 49 in the complexified space of the datum: the radii are positive, each curve is
continuous on its interval, the Gram of two curves depends on the sum of the angles, and the
vectors at the angle `0` span a dense subspace. -/
theorem datum_sumCurves (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) :
    SumCurves (curveV hS) (fun x : RotGen ↦ x.δ) where
  pos := fun x ↦ x.hδ
  cont := fun x ↦ continuousOn_curveV hS x
  sum := fun x y θ θ' φ φ' hθ hθ' hφ hφ' hsum ↦
    inner_curveV_sum hS ho4 x y hθ hθ' hφ hφ' hsum
  dense := by
    have hr : (Set.range fun x : RotGen ↦ curveV hS x 0) = Set.range (chainVec hS) := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.P, (curveV_zero hS x).symm⟩
      · rintro ⟨P, rfl⟩
        obtain ⟨x, rfl⟩ := exists_rotGen P
        exact ⟨x, curveV_zero hS x⟩
    rw [hr]
    exact dense_span_chainVec hS

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.rot_slab
#print axioms Aperanton.OffDiagBoostCurves.exists_uniform_class
#print axioms Aperanton.OffDiagBoostCurves.inner_curveV_sum
#print axioms Aperanton.OffDiagBoostCurves.continuous_rotTens_l1
#print axioms Aperanton.OffDiagBoostCurves.continuousOn_curveV
#print axioms Aperanton.OffDiagBoostCurves.datum_sumCurves
