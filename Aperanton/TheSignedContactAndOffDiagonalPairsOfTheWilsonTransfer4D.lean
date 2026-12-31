/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D

/-!
# The contact and the off-diagonal pairs of the Wilson transfer

The same two spatial moments determine the first and second insertions.
Project the differentiated waves in the spectral frame at one coupling.
The skew part of their oriented amplitudes cancels the degree correction
in the second contact exactly, without division by an eigenvalue gap.

For the circles of lengths n and 2n, write z and w for the two traces.
An ordered square then has the sign of w - z (xᵢⁿ + xⱼⁿ). The entire
positive contribution uses rows and pairs below this threshold.
The second expression for the same sum subtracts the full-circle mean
of the joint response from every row and retains a nonnegative overlap
with negative sign.

The last theorem passes both identities to the SU(2) covariance. The
cost of returning to ordinary coupling is bounded for every slope.
The signed row contrast minus the overlap remains in the estimate.
-/

namespace Aperanton.WilsonJointContact

set_option autoImplicit false
noncomputable section

section SpatialMoments

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.WilsonContact (ceiling contact)
open private spatial core_cont radial integral_deriv integral_second normalize from
  Aperanton.SecondContactOfTheWilsonTransferDerivative4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (K : ℕ) {β : ℝ}
variable [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma first_normalize (s w p m : ℝ) (hw : w ≠ 0) :
    s * p + w * (m * p) = (s / w + m) * (w * p) := by
  rw [add_mul, ← mul_assoc (s / w), div_mul_cancel₀ _ hw]
  ring

set_option maxHeartbeats 3600000 in
-- Joint differentiation under the Haar integral expands both dependent slice-mode types.
/-- One pair of spatial moments gives both derivatives of every transfer entry. -/
theorem both_jet (hβ : 0 < β) :
    ∃ s h : (Link3D M → G) → ℝ, Continuous s ∧ Continuous h ∧
      (∀ V, 0 ≤ s V ∧ s V ≤ ceiling M d β ∧ s V ^ 2 ≤ h V ∧
        h V ≤ (ceiling M d β) ^ 2 + ceiling M d β) ∧
      ∀ i j : SliceMode M d K,
        WilsonRows.insertion G M R β K i j =
          (∫ V : Link3D M → G, (s V + ((sliceModeDeg i : ℝ) + sliceModeDeg j) / 2) *
            (avgSliceFeat G R β i V * avgSliceFeat G R β j V) ∂(sliceHaar3D G M)) ∧
        HasDerivAt (fun t ↦ WilsonRows.insertion G M R (β * Real.exp t) K i j)
          (contact G M R K β s h i j) 0 := by
  let W := fun t (V : Link3D M → G) ↦ spatWeight3D G R (β * Real.exp t) K V
  obtain ⟨S,H,cw,cs,ch,dw,ds,bounds⟩ := spatial G M R K hβ
  have wc : Continuous (W 0) := cw.comp (continuous_const.prodMk continuous_id)
  have sc : Continuous (S 0) := cs.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (H 0) := ch.comp (continuous_const.prodMk continuous_id)
  have wp : ∀ V, 0 < W 0 V := fun V ↦ (bounds V).1
  refine ⟨fun V ↦ S 0 V / W 0 V, fun V ↦ H 0 V / W 0 V,
    sc.div wc fun V ↦ (wp V).ne', hc.div wc fun V ↦ (wp V).ne', ?_, ?_⟩
  · intro V
    obtain ⟨w,s,l,h,u⟩ := bounds V
    refine ⟨div_nonneg s w.le, (div_le_iff₀ w).mpr l, ?_, (div_le_iff₀ w).mpr u⟩
    change S 0 V ^ 2 ≤ W 0 V * H 0 V at h
    have p := wp V
    rw [div_pow, div_le_div_iff₀ (pow_pos p 2) p]
    exact (mul_le_mul_of_nonneg_right h p.le).trans_eq (by ring)
  intro i j
  let n := sliceModeDeg i + sliceModeDeg j
  let P := fun t V ↦ Real.sqrt (β * Real.exp t) ^ n *
    (avgUnitSliceLink G R i V * avgUnitSliceLink G R j V)
  have cp : Continuous (fun p : ℝ × (Link3D M → G) ↦ P p.1 p.2) :=
    ((Real.continuous_sqrt.comp (continuous_const.mul
      (Real.continuous_exp.comp continuous_fst))).pow n).mul
      (((core_cont G R i).mul (core_cont G R j)).comp continuous_snd)
  have eq (t : ℝ) (V : Link3D M → G) :
      avgSliceFeat G R (β * Real.exp t) i V * avgSliceFeat G R (β * Real.exp t) j V =
        W t V * P t V := by
    have p := mul_pos hβ (Real.exp_pos t)
    have fac := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M (K := K) R p).1
    rw [fac i V, fac j V]
    unfold W P n
    rw [pow_add, ← halfSpat3D_sq G R p.le K V]
    ring
  have der (t : ℝ) : HasDerivAt (fun r ↦ ∫ V, W r V * P r V ∂(sliceHaar3D G M))
      ((β * Real.exp t) * gramFactoredDeriv G M R (β * Real.exp t) K i j) t := by
    have hd := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M (K := K) R
      (mul_pos hβ (Real.exp_pos t))).2.2.2 i j
    have hh := hd.comp t ((Real.hasDerivAt_exp t).const_mul β)
    rw [mul_comm (β * Real.exp t) (gramFactoredDeriv G M R (β * Real.exp t) K i j)]
    apply hh.congr_of_eventuallyEq
    filter_upwards with r
    change (∫ V, W r V * P r V ∂(sliceHaar3D G M)) =
      gramSlice G M R (β * Real.exp r) i j
    unfold gramSlice
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (eq r V).symm)
  have dp (t : ℝ) (V : Link3D M → G) :
      HasDerivAt (fun r ↦ P r V) ((n : ℝ) / 2 * P t V) t := by
    simpa only [P, mul_assoc] using (radial hβ n t).mul_const
      (avgUnitSliceLink G R i V * avgUnitSliceLink G R j V)
  constructor
  · let F := fun t V ↦ S t V * P t V + W t V * ((n : ℝ) / 2 * P t V)
    have cf : Continuous (fun p : ℝ × (Link3D M → G) ↦ F p.1 p.2) :=
      (cs.mul cp).add (cw.mul (continuous_const.mul cp))
    have hj := (der 0).unique (integral_deriv (sliceHaar3D G M)
      (fun t V ↦ W t V * P t V) F 0 (cw.mul cp) cf fun t V ↦ (dw t V).mul (dp t V))
    rw [Real.exp_zero, mul_one] at hj
    change β * gramFactoredDeriv G M R β K i j = _
    refine hj.trans (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_))
    have he := eq 0 V
    rw [Real.exp_zero, mul_one] at he
    dsimp only [F, n]
    rw [he, Nat.cast_add]
    exact first_normalize (S 0 V) (W 0 V) (P 0 V)
      (((sliceModeDeg i : ℝ) + sliceModeDeg j) / 2) (wp V).ne'
  have hd := integral_second (sliceHaar3D G M) (P := P) (W := W) (S := S) (H := H)
    (D := fun t ↦ (β * Real.exp t) * gramFactoredDeriv G M R (β * Real.exp t) K i j)
    (m := (n : ℝ) / 2) cp cw cs ch dp dw ds der
  change HasDerivAt (fun t ↦ (β * Real.exp t) * gramFactoredDeriv G M R (β * Real.exp t) K i j)
    (contact G M R K β _ _ i j) 0
  unfold contact
  apply hd.congr_deriv
  symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have he := eq 0 V
  rw [Real.exp_zero, mul_one] at he
  dsimp only [n]
  rw [he, Nat.cast_add]
  exact normalize (S 0 V) (H 0 V) (W 0 V) (P 0 V)
    ((sliceModeDeg i : ℝ) + sliceModeDeg j) (wp V).ne'

end SpatialMoments

section Projection

open MeasureTheory

/-- The projection onto the orthogonal slice waves, including waves of zero norm. -/
theorem wave_bound {Y I : Type*} [Fintype I] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (u : I → Y → ℝ) (cu : ∀ i, Continuous (u i)) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    [DecidableEq I] (hu : ∀ i j, (∫ y, u i y * u j y ∂μ) = if i = j then x i else 0)
    (v : Y → ℝ) (cv : Continuous v) :
    let a := fun j ↦ ∫ y, v y * u j y ∂μ
    (∀ j, x j = 0 → a j = 0) ∧ (∑ j, a j ^ 2 / x j) ≤ ∫ y, v y ^ 2 ∂μ := by
  intro a
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 (j : I) (hj : x j = 0) : a j = 0 := by
    have hm : (∫ y, u j y * u j y ∂μ) = 0 := by rw [hu, ite_eq_left rfl, hj]
    have he := (integral_eq_zero_iff_of_nonneg (f := fun y ↦ u j y * u j y)
      (fun y ↦ mul_self_nonneg (u j y)) (hi ((cu j).mul (cu j)))).mp hm
    change (∫ y, v y * u j y ∂μ) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [he] with y hy
    change u j y * u j y = 0 at hy
    change v y * u j y = 0
    rw [(mul_eq_zero.mp hy).elim id id, mul_zero]
  refine ⟨h0, ?_⟩
  let c := fun j ↦ a j / x j
  let p := fun y ↦ ∑ j, u j y * c j
  have cp : Continuous p :=
    continuous_finsetSum _ fun j _ ↦ (cu j).mul continuous_const
  have pair (f : Y → ℝ) (cf : Continuous f) :
      (∫ y, f y * p y ∂μ) = ∑ j, (∫ y, f y * u j y ∂μ) * c j := by
    simp only [p, Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ (f := fun j y ↦ f y * u j y * c j)
      (fun j _ ↦ (hi (cf.mul (cu j))).mul_const (c j))]
    simp only [integral_mul_const]
  have hp (i : I) : (∫ y, p y * u i y ∂μ) = a i := by
    rw [show (fun y ↦ p y * u i y) = (fun y ↦ u i y * p y) from
      funext (fun y ↦ mul_comm _ _), pair _ (cu i)]
    simp only [hu, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rcases (hx i).eq_or_lt with h|h
    · rw [← h, zero_mul, h0 i h.symm]
    · exact mul_div_cancel₀ _ h.ne'
  have hvp : (∫ y, v y * p y ∂μ) = ∑ j, a j ^ 2 / x j := by
    rw [pair _ cv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change a j * (a j / x j) = a j ^ 2 / x j
    rw [← mul_div_assoc, sq]
  have hpp : (∫ y, p y * p y ∂μ) = ∫ y, v y * p y ∂μ := by
    rw [pair _ cp, pair _ cv]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun t ↦ t * c j) (hp j)
  have hh : 0 ≤ ∫ y, v y ^ 2 - 2 * (v y * p y) + p y * p y ∂μ := by
    apply integral_nonneg
    intro y
    change 0 ≤ v y ^ 2 - 2 * (v y * p y) + p y * p y
    nlinarith only [sq_nonneg (v y - p y)]
  have h₁ : Integrable (fun y ↦ v y ^ 2) μ := hi (cv.pow 2)
  have h₂ : Integrable (fun y ↦ 2 * (v y * p y)) μ := (hi (cv.mul cp)).const_mul 2
  have h₃ : Integrable (fun y ↦ v y ^ 2 - 2 * (v y * p y)) μ := h₁.sub h₂
  have h₄ : Integrable (fun y ↦ p y * p y) μ := hi (cp.mul cp)
  rw [integral_add h₃ h₄, integral_sub h₁ h₂,
    integral_const_mul, hpp, hvp] at hh
  linarith only [hh]

end Projection

section Frame

open MeasureTheory Matrix
open Aperanton.WilsonContact (pairing)
open private pair_integral factor square_split eigen_pair from
  Aperanton.SecondContactOfTheWilsonTransferDerivative4D
open private compression col_degree from
  Aperanton.SignedSecondContactAndTheWilsonCovarianceAtAllCutoffs4D
open private row_square from Aperanton.ExcitedRowsAndDiagonalEnergyDifferencesOfTheWilsonTransfer4D

private theorem rotated_pair {I : Type*} [Fintype I] (U B : Matrix I I ℝ) (i j : I) :
    (Uᵀ * B * U) i j = pairing (fun k ↦ U k i) B (fun k ↦ U k j) := by
  simp only [pairing, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem first_wave {I : Type*} [Fintype I] (p q d f : I → ℝ) (s : ℝ) :
    (∑ i, ∑ j, p i * ((s + (d i + d j) / 2) * (f i * f j)) * q j) =
      ((s * (∑ i, p i * f i) + ∑ i, d i * p i * f i) * (∑ j, q j * f j) +
        (s * (∑ j, q j * f j) + ∑ j, d j * q j * f j) * (∑ i, p i * f i)) / 2 := by
  let a := ∑ i, p i * f i
  let b := ∑ i, q i * f i
  let c := ∑ i, d i * p i * f i
  let e := ∑ i, d i * q i * f i
  calc
    _ = s * (a * b) + (c * b) / 2 + (a * e) / 2 := by
      unfold a b c e
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = _ := by unfold a b c e; ring

set_option maxHeartbeats 2400000 in
-- The three integral identities share the rotated Gram matrix and its column equations.
/-- The two derivatives use the same oriented wave. Its norm controls
the second contact after an explicit degree correction on every row. -/
theorem rotate_wave {Y I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (f : I → Y → ℝ) (cf : ∀ i, Continuous (f i))
    (d : I → ℝ) (s h : Y → ℝ) (cs : Continuous s) (ch : Continuous h)
    (hs : ∀ y, s y ^ 2 ≤ h y) (T B C U : Matrix I I ℝ) (x : I → ℝ)
    (hV : U * Uᵀ = 1) (hT : Uᵀ * T * U = diagonal x)
    (ht : ∀ i j, T i j = ∫ y, f i y * f j y ∂μ)
    (hb : ∀ i j, B i j = ∫ y, (s y + (d i + d j) / 2) * (f i y * f j y) ∂μ)
    (hc : ∀ i j, C i j = ∫ y, (h y + (d i + d j) * s y + ((d i + d j) / 2) ^ 2) *
      (f i y * f j y) ∂μ) :
    ∃ (u v : I → Y → ℝ) (D : Matrix I I ℝ), (∀ i, Continuous (u i)) ∧
      (∀ i, Continuous (v i)) ∧
      (∀ i j, (∫ y, u i y * u j y ∂μ) = if i = j then x i else 0) ∧
      D = Uᵀ * diagonal d * U ∧ Dᵀ = D ∧
      let a := fun i j ↦ ∫ y, v i y * u j y ∂μ
      (∀ i j, (Uᵀ * B * U) i j = (a i j + a j i) / 2) ∧
      (∀ i j, a i j - a j i = (x j - x i) * D i j) ∧
      (∀ i, (∫ y, v i y ^ 2 ∂μ) ≤
        (Uᵀ * C * U) i i - (∑ j, (x i - x j) * (D i j) ^ 2) / 2) := by
  let w (p : I → ℝ) (y : Y) := ∑ k, p k * f k y
  let p (i : I) := fun k ↦ U k i
  let u (i : I) := w (p i)
  let g (i : I) := w (fun k ↦ d k * U k i)
  let r (i : I) := w (fun k ↦ d k ^ 2 * U k i)
  let v (i : I) (y : Y) := s y * u i y + g i y
  let D := Uᵀ * diagonal d * U
  have hD : Dᵀ = D := WilsonPairs.rotated_symm U _ (Matrix.diagonal_transpose d)
  have cw (q : I → ℝ) : Continuous (w q) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (cf k)
  have cu (i : I) : Continuous (u i) := cw _
  have cg (i : I) : Continuous (g i) := cw _
  have cr (i : I) : Continuous (r i) := cw _
  have cv (i : I) : Continuous (v i) := (cs.mul (cu i)).add (cg i)
  have integ {F : Y → ℝ} (cF : Continuous F) : Integrable F μ :=
    cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have vu (i j : I) : Integrable (fun y ↦ v i y * u j y) μ :=
    integ ((cv i).mul (cu j))
  have gram (q t : I → ℝ) : (∫ y, w q y * w t y ∂μ) = pairing q T t := by
    rw [show T = fun i j ↦ ∫ y, f i y * f j y ∂μ from funext fun i ↦ funext (ht i),
      pair_integral μ q t (fun i j y ↦ f i y * f j y) (fun i j ↦ (cf i).mul (cf j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      (factor q t (fun i ↦ f i y)).symm)
  have htu : T * U = U * diagonal x := by
    rw [← hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have eig (i : I) : T *ᵥ p i = x i • p i := by
    funext j
    change (T * U) j i = x i * U j i
    rw [htu, Matrix.mul_diagonal, mul_comm]
  have diag (i j : I) : (∫ y, u i y * u j y ∂μ) = if i = j then x i else 0 := by
    rw [show (∫ y, u i y * u j y ∂μ) = pairing (p i) T (p j) from gram _ _]
    unfold p
    rw [← rotated_pair, hT, Matrix.diagonal_apply]
  refine ⟨u, v, D, cu, cv, diag, rfl, hD, ?_⟩
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [rotated_pair, show B = fun l k ↦
        ∫ y, (s y + (d l + d k)/2) * (f l y * f k y) ∂μ from
          funext fun l ↦ funext (hb l),
      pair_integral μ _ _ (fun l k y ↦ (s y + (d l + d k)/2) * (f l y * f k y))
        (fun l k ↦ (cs.add continuous_const).mul ((cf l).mul (cf k)))]
    unfold a
    rw [← integral_add (vu i j) (vu j i), ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      first_wave (p i) (p j) d (fun k ↦ f k y) (s y))
  · have gu (i j : I) : (∫ y, g i y * u j y ∂μ) = x j * D i j := by
      unfold g u
      rw [gram, eigen_pair (eig j)]
      unfold D
      rw [Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      unfold p
      ring
    have av (i j : I) : a i j = (∫ y, s y * u i y * u j y ∂μ) + x j * D i j := by
      have isg : Integrable (fun y ↦ s y * u i y * u j y) μ :=
        integ ((cs.mul (cu i)).mul (cu j))
      have igu : Integrable (fun y ↦ g i y * u j y) μ := integ ((cg i).mul (cu j))
      rw [← gu, ← integral_add isg igu]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ add_mul _ _ _)
    intro i j
    have eq : (∫ y, s y * u i y * u j y ∂μ) = ∫ y, s y * u j y * u i y ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    have he : D j i = D i j := congrArg (fun M : Matrix I I ℝ ↦ M i j) hD
    rw [av, av, eq, he]
    ring
  · intro i
    have hT' : T = U * diagonal x * Uᵀ := by
      rw [← htu, Matrix.mul_assoc, hV, Matrix.mul_one]
    have gg : (∫ y, g i y ^ 2 ∂μ) = ∑ j, x j * D i j ^ 2 := by
      rw [show (fun y ↦ g i y ^ 2) = fun y ↦ g i y * g i y from funext fun _ ↦ sq _]
      unfold g
      rw [gram]
      exact compression hT' d i
    have ru : (∫ y, r i y * u i y ∂μ) = x i * ∑ j, D i j ^ 2 := by
      unfold r u D
      rw [gram, eigen_pair (eig i), row_square (diagonal d) U
        (Matrix.diagonal_transpose d) hV i, ← col_degree]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold p
      ring
    let q := fun y ↦ h y * u i y ^ 2 + 2 * s y * u i y * g i y + g i y ^ 2 / 2 +
      r i y * u i y / 2
    have cq : Continuous q := (((ch.mul ((cu i).pow 2)).add
      (((continuous_const.mul cs).mul (cu i)).mul (cg i))).add
      (((cg i).pow 2).div_const _)).add (((cr i).mul (cu i)).div_const _)
    have cii : (Uᵀ * C * U) i i = ∫ y, q y ∂μ := by
      rw [rotated_pair, show C = fun l k ↦ ∫ y,
          (h y + (d l + d k)*s y + ((d l+d k)/2) ^ 2) * (f l y * f k y) ∂μ from
            funext fun l ↦ funext (hc l),
        pair_integral μ _ _ (fun l k y ↦
          (h y + (d l + d k)*s y + ((d l+d k)/2) ^ 2) * (f l y * f k y))
          (fun l k ↦ ((ch.add (continuous_const.mul cs)).add continuous_const).mul
            ((cf l).mul (cf k)))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        square_split (p i) d (fun k ↦ f k y) (s y) (h y))
    have iru : Integrable (fun y ↦ r i y * u i y) μ := integ ((cr i).mul (cu i))
    have igg : Integrable (fun y ↦ g i y ^ 2) μ := integ ((cg i).pow 2)
    have idiff : Integrable (fun y ↦ (r i y * u i y - g i y ^ 2) / 2) μ :=
      (iru.sub igg).div_const _
    have ivv : Integrable (fun y ↦ v i y ^ 2) μ := integ ((cv i).pow 2)
    rw [cii, show (∑ j, (x i - x j) * D i j ^ 2) =
        (∫ y, r i y * u i y ∂μ) - (∫ y, g i y ^ 2 ∂μ) by
          rw [ru, gg, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _,
      ← integral_sub iru igg, ← integral_div, ← integral_sub (integ cq) idiff]
    refine integral_mono ivv ((integ cq).sub idiff) fun y ↦ ?_
    change v i y ^ 2 ≤ q y - (r i y * u i y - g i y ^ 2) / 2
    unfold q v
    linarith only [mul_le_mul_of_nonneg_right (hs y) (sq_nonneg (u i y))]

end Frame

section PairCancellation

open Finset Matrix Aperanton.WilsonPairs Aperanton.WilsonConnected Aperanton.WilsonContrast

/-- The geometric sum including the separation supplied by the contact. -/
def kernel (n : ℕ) (x y : ℝ) := x ^ (n - 1) + y * pair n x y

private theorem twice {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    kernel (2 * n) x y = (x ^ n + y ^ n) * kernel n x y := by
  unfold kernel
  rw [pair_double hn, mul_pow, show 2 * n - 1 = n + (n - 1) by omega, pow_add]
  have e : y * y ^ (n - 1) = y ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
  linear_combination x ^ (n - 1) * e

private theorem pairing_cancel {n : ℕ} (_hn : 2 ≤ n)
    (x y a b d : ℝ) (he : a - b = (y - x) * d) :
    (x ^ (n - 1) * ((x-y) * d ^ 2 / 2) + pair n x y * ((a + b) / 2) ^ 2) +
    (y ^ (n - 1) * ((y-x) * d ^ 2 / 2) + pair n y x * ((b + a) / 2) ^ 2) =
    pair n x y * a^2 + pair n y x * b^2 := by
  have h : pair n x y * (x - y) = x ^ (n - 1) - y ^ (n - 1) := by
    simpa only [pair, Nat.sub_sub] using geom_sum₂_mul x y (n - 1)
  rw [WilsonPairs.pair_comm n y x]
  have hv : (a - b) ^ 2 = ((y - x) * d) ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) he
  linear_combination - (x-y) * d ^ 2 / 2 * h - pair n x y / 2 * hv

variable {I : Type*} [Fintype I]

private theorem twins (f g : I → I → ℝ)
    (h : ∀ i j, f i j + f j i = g i j + g j i) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  have ht : (∑ i, ∑ j, (f i j + f j i)) = ∑ i, ∑ j, (g i j + g j i) := by
    simp_rw [h]
  simp only [sum_add_distrib] at ht
  have hf : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  have hg : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := sum_comm
  linarith only [ht,hf,hg]

/-- Split one contact into its orthogonal residual and all projected entries.
The last term cancels exactly with the skew part of the two ordered insertions. -/
def residue (x : I → ℝ) (C D : Matrix I I ℝ) (a : I → I → ℝ) (i : I) :=
  C i i - (∑ j, (x i - x j) * D i j ^ 2) / 2 - ∑ j, a i j ^ 2 / x j

private theorem together {n : ℕ} (hn : 2 ≤ n)
    (x : I → ℝ) (B C D : Matrix I I ℝ) (a : I → I → ℝ)
    (hd : Dᵀ = D) (hb : ∀ i j, B i j = (a i j + a j i) / 2)
    (he : ∀ i j, a i j - a j i = (x j - x i) * D i j)
    (hz : ∀ i j, x j = 0 → a i j = 0) (z : ℝ) :
    m x C n z + pairMean x B n z =
      ((∑ i, x i ^ (n - 1) * residue x C D a i) +
        ∑ i, ∑ j, kernel n (x i) (x j) * (a i j ^ 2 / x j)) / z := by
  let f := fun i j ↦ x i ^ (n - 1) * ((x i - x j) * D i j ^ 2 / 2) +
    pair n (x i) (x j) * B i j ^ 2
  let g := fun i j ↦ pair n (x i) (x j) * a i j ^ 2
  have h : ∀ i j, f i j + f j i = g i j + g j i := by
    intro i j
    have hji : D j i = D i j := congrArg (fun V : Matrix I I ℝ ↦ V i j) hd
    dsimp only [f,g]
    rw [hb,hb j i,hji]
    exact pairing_cancel hn _ _ _ _ _ (he i j)
  have hk (i j : I) : kernel n (x i) (x j) * (a i j ^ 2 / x j) =
      x i ^ (n - 1) * (a i j ^ 2 / x j) + g i j := by
    by_cases e : x j = 0
    · simp [g, hz i j e]
    unfold kernel g
    field_simp
  unfold m pairMean
  rw [← add_div]
  congr 1
  simp only [hk, residue, mul_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have ht := twins f g h
  simp only [f, sum_add_distrib, ← mul_sum, ← sum_div] at ht
  linarith only [ht]

end PairCancellation

section Centering

open Finset Matrix Aperanton.WilsonPairs Aperanton.WilsonConnected Aperanton.WilsonContrast

variable {I : Type*} [Fintype I]

/-- Both time circles act on the same nonnegative contact residuals and
the same oriented squares. Apply the function f to the signed numerator. -/
def charge (x : I → ℝ) (l : I → ℝ) (a : I → I → ℝ) (n : ℕ) (z w : ℝ) (f : ℝ → ℝ) :=
  ((∑ i, f (w - z * x i ^ n) * (x i ^ (n - 1) * l i)) +
    ∑ i, ∑ j, f (w - z * (x i ^ n + x j ^ n)) *
      (kernel n (x i) (x j) * (a i j ^ 2 / x j))) / (z * w)

private theorem both {n : ℕ} (hn : 2 ≤ n)
    (x : I → ℝ) (B C D : Matrix I I ℝ) (a : I → I → ℝ)
    (hd : Dᵀ = D) (hb : ∀ i j, B i j = (a i j + a j i) / 2)
    (he : ∀ i j, a i j - a j i = (x j - x i) * D i j)
    (hz : ∀ i j, x j = 0 → a i j = 0) {z w : ℝ} (hZ : 0 < z) (hW : 0 < w) :
    hessian x B C n z w =
      charge x (residue x C D a) a n z w id -
        (n : ℝ) * m x B n z ^ 2 + 2 * (n : ℝ) * m x B (2 * n) w ^ 2 := by
  have ej : (m x C n z + pairMean x B n z) -
      (m x C (2 * n) w + pairMean x B (2 * n) w) =
      charge x (residue x C D a) a n z w id := by
    rw [together hn x B C D a hd hb he hz,
      together (by omega : 2 ≤ 2 * n) x B C D a hd hb he hz, div_sub_div _ _ hZ.ne' hW.ne', charge]
    congr 1
    rw [add_mul, mul_add, add_sub_add_comm]
    congr 1
    · rw [sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * n - 1 = n + (n - 1) by omega, pow_add, id_eq]
      ring
    · rw [sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [twice hn, id_eq]
      ring
  rw [← ej, hessian]
  ring

variable [DecidableEq I]

/-- Centering by a scalar changes only the diagonal amplitudes. -/
def center (x : I → ℝ) (a : I → I → ℝ) (t : ℝ) (i j : I) :=
  a i j + t * (diagonal x) i j

private theorem shifted (x : I → ℝ) (B C D : Matrix I I ℝ) (a : I → I → ℝ)
    (hb : ∀ i j, B i j = (a i j + a j i) / 2)
    (he : ∀ i j, a i j - a j i = (x j - x i) * D i j)
    (hz : ∀ i j, x j = 0 → a i j = 0) (t : ℝ) :
    let b := center x a t
    let J := B + t • diagonal x
    let H := C + (2 * t) • B + t ^ 2 • diagonal x
    (∀ i j, J i j = (b i j + b j i) / 2) ∧
    (∀ i j, b i j - b j i = (x j - x i) * D i j) ∧
    (∀ i j, x j = 0 → b i j = 0) ∧
    residue x H D b = residue x C D a := by
  intro b J H
  have hs (i j : I) : (diagonal x) j i = (diagonal x) i j := by
    exact congrArg (fun V : Matrix I I ℝ ↦ V i j) (Matrix.diagonal_transpose x)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    simp only [J, b, center, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hb i j, hs i j]
    ring
  · intro i j
    unfold b center
    rw [hs i j, add_sub_add_right_eq_sub, he]
  · intro i j h
    by_cases e : i = j <;> simp [b, center, e, h, hz _ _ h]
  · funext i
    have hsum : (∑ j, b i j ^ 2 / x j) =
        (∑ j, a i j ^ 2 / x j) + (2 * t * B i i + t ^ 2 * x i) := by
      rw [← sum_add_sum_compl ({i} : Finset I) (fun j ↦ b i j ^ 2 / x j),
        ← sum_add_sum_compl ({i} : Finset I) (fun j ↦ a i j ^ 2 / x j)]
      have eq : (∑ j ∈ ({i} : Finset I)ᶜ, b i j ^ 2 / x j) =
          ∑ j ∈ ({i} : Finset I)ᶜ, a i j ^ 2 / x j := by
        refine sum_congr rfl fun j hj ↦ ?_
        have e : j ≠ i := by simpa using hj
        simp [b, center, e.symm]
      rw [eq, sum_singleton, sum_singleton, hb i i]
      unfold b center
      rw [diagonal_apply_eq]
      by_cases h : x i = 0
      · rw [hz i i h, h]; ring
      field_simp
      ring
    rw [residue,residue,hsum]
    simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
    ring

private theorem tilt (x : I → ℝ) (B : Matrix I I ℝ) (t : ℝ)
    {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) (hZ : z = ∑ i, x i ^ n) :
    m x (B + t • diagonal x) n z = m x B n z + t := by
  have h (i : I) : x i ^ (n - 1) * (B i i + t * x i) =
      x i ^ (n - 1) * B i i + t * x i ^ n := by
    rw [mul_add, mul_left_comm _ t, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  simp only [m, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, h,
    sum_add_distrib, ← mul_sum, ← hZ]
  field_simp

end Centering

section Signs

open Finset Matrix Aperanton.WilsonPairs Aperanton.WilsonConnected Aperanton.WilsonContrast

variable {I : Type*} [Fintype I]

private theorem nonnegative {n : ℕ} {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {l : I → ℝ} (hl : ∀ i, 0 ≤ l i) (a : I → I → ℝ)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ charge x l a n z w f := by
  refine div_nonneg (add_nonneg (sum_nonneg fun i _ ↦
    mul_nonneg (hf _) (mul_nonneg (pow_nonneg (hx i) _) (hl i))) ?_) (mul_pos hz hw).le
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hf _)
    (mul_nonneg ?_ (div_nonneg (sq_nonneg _) (hx j)))
  exact add_nonneg (pow_nonneg (hx i) _) (mul_nonneg (hx j) (pair_nonneg n (hx i) (hx j)))

private theorem split_sign (x l : I → ℝ) (a : I → I → ℝ) (n : ℕ) (z w : ℝ) :
    charge x l a n z w id =
    charge x l a n z w (fun r ↦ max r 0) - charge x l a n z w (fun r ↦ max (-r) 0) := by
  have eq (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total 0 r with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  unfold charge
  rw [← sub_div, add_sub_add_comm]
  simp only [← sum_sub_distrib, ← sub_mul, eq, id_eq]

variable [DecidableEq I]

/-- Center at twice the long-circle mean minus the short-circle mean.
The contact and the pair then have the same sign test, including ties.
All principal pairs enter the subtracted sum. -/
theorem signed_contact {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (B C D : Matrix I I ℝ) (a : I → I → ℝ)
    (hd : Dᵀ = D) (hb : ∀ i j, B i j = (a i j + a j i) / 2)
    (he : ∀ i j, a i j - a j i = (x j - x i) * D i j)
    (hz : ∀ i j, x j = 0 → a i j = 0) (hl : ∀ i, 0 ≤ residue x C D a i)
    {z w : ℝ} (hz' : 0 < z) (hw : 0 < w) (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n)) :
    let s := m x B n z
    let t := m x B (2 * n) w
    let b := center x a (s - 2 * t)
    let q := charge x (residue x C D a) b n z w
    0 ≤ q (fun r ↦ max r 0) ∧ 0 ≤ q (fun r ↦ max (-r) 0) ∧
      hessian x B C n z w = q (fun r ↦ max r 0) - q (fun r ↦ max (-r) 0) -
        2 * (n : ℝ) * (s - t) ^ 2 := by
  intro s t b q
  refine ⟨nonnegative hx hl b hz' hw (fun r ↦ le_max_right _ _),
    nonnegative hx hl b hz' hw (fun r ↦ le_max_right _ _), ?_⟩
  obtain ⟨hb',he',hz'',hl'⟩ := shifted x B C D a hb he hz (s - 2 * t)
  have h := both hn x (B + (s - 2 * t) • diagonal x)
    (C + (2*(s - 2 * t)) • B + (s - 2 * t) ^ 2 • diagonal x) D b hd hb' he' hz'' hz' hw
  dsimp only [b] at h
  rw [hessian_shift hn hz' hw hZ hW, hl', tilt x B _ hn hz' hZ,
    tilt x B _ (by omega : 2 ≤ 2 * n) hw hW, split_sign] at h
  rw [h]
  unfold q b s t
  ring

end Signs

section RowResponse

open Finset
variable {I : Type*} [Fintype I]

/-- Allocate an oriented square to the two endpoints in proportion to
their occupation weights. A pair of zero modes carries zero. -/
def share (x : I → ℝ) (a : I → I → ℝ) (n : ℕ) (i j : I) :=
  kernel n (x i) (x j) * (a i j ^ 2 / x j) / (x i ^ n + x j ^ n)

/-- Spatial residual plus both orientations, per occupied mode. -/
def response (x l : I → ℝ) (a : I → I → ℝ) (n : ℕ) (i : I) :=
  l i / x i + ∑ j, (share x a n i j + share x a n j i)

/-- The full-circle average subtracted from every short-circle row. -/
def contrast (x r : I → ℝ) (n : ℕ) (z w : ℝ) :=
  (∑ i, (z - x i ^ n) * x i ^ n * (r i - (∑ j, x j ^ (2 * n) * r j) / w)) / z ^ 2

/-- The product of occupations is subtracted once for each endpoint. -/
def overlap (x : I → ℝ) (a : I → I → ℝ) (n : ℕ) (w : ℝ) :=
  (∑ i, ∑ j, 2 * x i ^ n * x j ^ n * share x a n i j) / w

private theorem centered_sums (p r : I → ℝ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, p i) (hW : w = ∑ i, p i ^ 2) :
    (∑ i, (w - z * p i) * p i * r i) / (z * w) =
    (∑ i, (z - p i) * p i * (r i - (∑ j, p j ^ 2 * r j) / w)) / z ^ 2 := by
  have h (i : I) (v : ℝ) : (v - p i) * p i = v * p i - p i ^ 2 := by ring
  have h' (i : I) : (w - z * p i) * p i * r i =
      w * (p i * r i) - z * (p i ^ 2 * r i) := by ring
  have h'' (i : I) : (z - p i) * p i * r i = z * (p i * r i) - p i ^ 2 * r i := by ring
  simp only [mul_sub, h', h'', sum_sub_distrib, ← sum_mul, ← mul_sum]
  simp only [h, sum_sub_distrib, ← mul_sum, ← hZ, ← hW]
  field_simp
  ring

private theorem sharing (x l : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n) (z w : ℝ) :
    (∑ i, (w - z * x i ^ n) * x i ^ n * response x l a n i) =
    (∑ i, (w - z * x i ^ n) * (x i ^ (n - 1) * l i)) +
    (∑ i, ∑ j, (w - z * (x i ^ n + x j ^ n)) *
      (kernel n (x i) (x j) * (a i j ^ 2 / x j))) +
    z * (∑ i, ∑ j, 2 * x i ^ n * x j ^ n * share x a n i j) := by
  let d (i : I) := (w - z * x i ^ n) * x i ^ n
  have hr (i : I) : d i * (l i / x i) = (w - z * x i ^ n) * (x i ^ (n - 1) * l i) := by
    by_cases e : x i = 0
    · simp [d,e,zero_pow (by omega : n - 1 ≠ 0)]
    unfold d
    rw [mul_assoc, show x i ^ n * (l i / x i) = x i ^ (n - 1) * l i by
      rw [show x i ^ n = x i ^ (n - 1) * x i by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp]
  have hp (i j : I) : (x i ^ n + x j ^ n) * share x a n i j =
      kernel n (x i) (x j) * (a i j ^ 2 / x j) := by
    by_cases e : x j = 0
    · simp [share,e]
    have hj := (hx j).lt_of_ne (Ne.symm e)
    exact mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (pow_nonneg (hx i) _) (pow_pos hj n)).ne'
  have he (i j : I) : d i * share x a n i j + d j * share x a n i j =
      (w - z * (x i ^ n + x j ^ n)) * (kernel n (x i) (x j) * (a i j ^ 2 / x j)) +
        z * (2 * x i ^ n * x j ^ n * share x a n i j) := by
    rw [← hp]
    unfold d
    ring
  have hflip : (∑ i, ∑ j, d i * share x a n j i) = ∑ i, ∑ j, d j * share x a n i j := sum_comm
  change (∑ i, d i * response x l a n i) = _
  conv_lhs => simp only [response, mul_add, mul_sum, sum_add_distrib, hr, hflip]
  simp only [mul_sum]
  have ht := sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) fun i _ ↦
    sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) fun j _ ↦ he i j
  simp only [sum_add_distrib] at ht
  linarith only [ht]

/-- The entire common row response cancels, including all pair insertions.
The overlap retained on the left is nonnegative. -/
theorem centered_charge {n : ℕ} (hn : 2 ≤ n) (x l : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : I → I → ℝ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n)) :
    0 ≤ overlap x a n w ∧
    charge x l a n z w (fun r ↦ max r 0) - charge x l a n z w (fun r ↦ max (-r) 0) +
      overlap x a n w = contrast x (response x l a n) n z w := by
  constructor
  · refine div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hx i) _))
        (pow_nonneg (hx j) _)) ?_) hw.le
    refine div_nonneg (mul_nonneg ?_ (div_nonneg (sq_nonneg _) (hx j)))
      (add_nonneg (pow_nonneg (hx i) _) (pow_nonneg (hx j) _))
    exact add_nonneg (pow_nonneg (hx i) _) (mul_nonneg (hx j)
      (WilsonPairs.pair_nonneg n (hx i) (hx j)))
  · have hW' : w = ∑ i, (x i ^ n) ^ 2 := by
      simpa only [Nat.mul_comm 2 n, pow_mul] using hW
    have hc := centered_sums (fun i ↦ x i ^ n) (response x l a n) hz hw hZ hW'
    rw [sharing x l hx a hn, add_div, mul_div_mul_left _ _ hz.ne'] at hc
    rw [← split_sign]
    simpa only [charge, contrast, overlap, id_eq, Nat.mul_comm 2 n, pow_mul] using hc

end RowResponse

section WilsonMeasure

open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D (sliceModeDeg)
open Filter Topology Matrix MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonRows
open Aperanton.WilsonConnected (m)
open Aperanton.WilsonContrast (hessian)
open Aperanton.WilsonSlabCluster4D (polyPartition4D_eq_trace_pow')

variable {I : Type*} [Fintype I]

/-- Conditions on the oriented matrix of first derivatives. The second
derivative fixes the residual of each row including the null space. -/
def data (x : I → ℝ) (B C D : Matrix I I ℝ) (a : I → I → ℝ) : Prop :=
  Dᵀ = D ∧ (∀ i j, B i j = (a i j + a j i) / 2) ∧
    (∀ i j, a i j - a j i = (x j - x i) * D i j) ∧
    (∀ i j, x j = 0 → a i j = 0) ∧ (∀ i, 0 ≤ residue x C D a i)

/-- Signed comparison of the two centered charges. -/
def balance [DecidableEq I] (x : I → ℝ) (B C D : Matrix I I ℝ)
    (a : I → I → ℝ) (n : ℕ) (z w : ℝ) (f : ℝ → ℝ) :=
  let b := center x a (m x B n z - 2 * m x B (2 * n) w)
  2 * (n : ℝ) * charge x (residue x C D a) b n z w f

section
variable [DecidableEq I]
open Finset

/-- The two charges over all modes agree with one centered row
difference minus a nonnegative overlap. -/
theorem balance_rows {n : ℕ} (hn : 2 ≤ n) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (B C D : Matrix I I ℝ) (a : I → I → ℝ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n)) :
    let b := center x a (m x B n z - 2 * m x B (2 * n) w)
    let r := response x (residue x C D a) b n
    let q := balance x B C D a n z w
    0 ≤ overlap x b n w ∧
      q (fun t ↦ max t 0) - q (fun t ↦ max (-t) 0) =
        2 * (n : ℝ) * (contrast x r n z w - overlap x b n w) := by
  intro b r q
  obtain ⟨ho,he⟩ := centered_charge hn x (residue x C D a) hx b hz hw hZ hW
  refine ⟨ho, ?_⟩
  unfold q balance
  rw [← mul_sub]
  exact congrArg (fun t : ℝ ↦ 2 * (n : ℝ) * t) (eq_sub_of_add_eq he)

end

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (M : Fin 3 → ℕ) [∀ i, NeZero (M i)] {d : ℕ} (R : ContUnitaryRep G d)
  (k : ℕ) [DecidableEq (SliceMode M d k)] {β : ℝ}

local notation "𝓘" => SliceMode M d k
local notation "T" => gramSlice G M R β (K := k)
local notation "J" => insertion G M R β k
local notation "P" => polyPartition4D G R β k

set_option maxHeartbeats 1200000 in
-- Identify both moments on the same gauge-projected slice for every spectral frame.
theorem wilson_data (hβ : 0 < β) (U C : Matrix 𝓘 𝓘 ℝ) (x : 𝓘 → ℝ)
    (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1) (ht : T = U * diagonal x * Uᵀ) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) k i j) (C i j) 0) :
    ∃ (D : Matrix 𝓘 𝓘 ℝ) (a : 𝓘 → 𝓘 → ℝ),
      D = Uᵀ * diagonal (fun i : 𝓘 ↦ (sliceModeDeg i : ℝ)) * U ∧
      data x (Uᵀ * J * U) (Uᵀ * C * U) D a := by
  obtain ⟨s,h,cs,ch,hs,hj⟩ := both_jet G M R k hβ
  have ht' : Uᵀ * T * U = diagonal x := by
    rw [ht]
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  let f := fun i : 𝓘 ↦ avgSliceFeat G R β i
  have cf (i : 𝓘) : Continuous (f i) := continuous_avgSliceFeat G R β i
  obtain ⟨u,v,D,cu,cv,ho,eqD,hd,hq⟩ := rotate_wave (sliceHaar3D G M) f cf
    (fun i ↦ (sliceModeDeg i : ℝ)) s h cs ch (fun y ↦ (hs y).2.2.1)
    T J C U x hv ht' (fun _ _ ↦ rfl) (fun i j ↦ (hj i j).1)
    (fun i j ↦ (hc i j).unique (hj i j).2)
  let a := fun i j ↦ ∫ y, v i y * u j y ∂(sliceHaar3D G M)
  have hB (i : 𝓘) := wave_bound (sliceHaar3D G M) u cu x hx ho (v i) (cv i)
  exact ⟨D, a, eqD, hd, hq.1, hq.2.1, fun i ↦ (hB i).1,
    fun i ↦ sub_nonneg.mpr ((hB i).2.trans (hq.2.2 i))⟩

variable [T2Space G]

set_option maxHeartbeats 1200000 in
-- Pass the signed contact identity through the spectral representation of both derivatives.
/-- At every Wilson cutoff the sum of the logarithmic curvature and
the squared logarithmic slope equals the difference of two nonnegative
charges. The positive charge excludes every pair touching a principal mode. -/
theorem at_cutoff (hβ : 0 < β) {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let f := fun t ↦ polyAxis0Defect G R (β * Real.exp t) k n M
    let z := P (cons4 n M)
    let w := P (cons4 (2 * n) M)
    ∃ (U C D : Matrix 𝓘 𝓘 ℝ) (x : 𝓘 → ℝ) (a : 𝓘 → 𝓘 → ℝ),
      (∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) k i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ T = U * diagonal x * Uᵀ ∧ (∀ i, 0 ≤ x i) ∧
      D = Uᵀ * diagonal (fun i : 𝓘 ↦ (sliceModeDeg i : ℝ)) * U ∧
      let B := Uᵀ * J * U
      let H := Uᵀ * C * U
      let b := center x a (m x B n z - 2 * m x B (2 * n) w)
      let r := response x (residue x H D a) b n
      let q := balance x B H D a n z w
      data x B H D a ∧ 0 ≤ q (fun r ↦ max r 0) ∧ 0 ≤ q (fun r ↦ max (-r) 0) ∧
        0 ≤ overlap x b n w ∧
        q (fun t ↦ max t 0) - q (fun t ↦ max (-t) 0) =
          2 * (n : ℝ) * (contrast x r n z w - overlap x b n w) ∧
        deriv (deriv f) 0 + deriv f 0 ^ 2 = q (fun r ↦ max r 0) - q (fun r ↦ max (-r) 0) := by
  intro f z w
  obtain ⟨v,q,U,C,x,hv,hq,hc,hu,hr,ht,hx,hz,hw,hZ,hW,_,ev,eq⟩ :=
    WilsonContrast.polynomial G M R k hβ hn
  have ez : z = ((T) ^ n).trace := polyPartition4D_eq_trace_pow' G R hβ.le n M
  have ew : w = ((T) ^ (2 * n)).trace := polyPartition4D_eq_trace_pow' G R hβ.le (2 * n) M
  have hq0 := eq 0
  rw [zero_smul,sub_zero,zero_mul,sub_zero] at hq0
  rw [← ez] at hz hZ ev hq0
  rw [← ew] at hw hW ev hq0
  obtain ⟨D,a,eqD,hs⟩ := wilson_data G M R k hβ U C x hu hr ht hx hc
  obtain ⟨hd,hb,he,hnul,hl⟩ := hs
  have hc' := signed_contact hn hx _ _ D a hd hb he hnul hl hz hw hZ hW
  have hrw := balance_rows hn x hx (Uᵀ * J * U) (Uᵀ * C * U) D a hz hw hZ hW
  dsimp only at hc' hrw
  refine ⟨U,C,D,x,a,hc,hu,hr,ht,hx,eqD,⟨hd,hb,he,hnul,hl⟩,mul_nonneg (by positivity) hc'.1,
    mul_nonneg (by positivity) hc'.2.1,hrw.1,hrw.2,?_⟩
  have e₁ : deriv f 0 = v := hv.deriv
  have e₂ : deriv (deriv f) 0 = q := hq.deriv
  rw [e₁,e₂,hq0,ev,hc'.2.2]
  unfold balance
  ring

end WilsonMeasure

section PhysicalLimit

open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D (sliceModeDeg)

open Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.WilsonLimit (polyLog)
open Aperanton.WilsonEnergyLimit (slopeCoeff coefficient_interval)
open Aperanton.TraceRung (slice4)
open Aperanton.WilsonRows (insertion)
open Aperanton.WilsonConnected (m)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

/-- A one-sided estimate sharper than the absolute coefficient error.
The half remaining after subtracting 1 / a controls the linear slope. -/
theorem half_credit {a c : ℝ} (ha : 0 < a)
    (hc : Real.exp (-a) ≤ (1 - Real.exp (-a)) * c) :
    1 / a + 1 / 2 ≤ 1 + c := by
  let g := fun t : ℝ ↦ t * (1 + Real.exp (-t)) - 2 * (1 - Real.exp (-t))
  have hd (t : ℝ) : HasDerivAt g (1 - (1 + t) * Real.exp (-t)) t := by
    have h := (hasDerivAt_id' t).neg.exp
    apply (((hasDerivAt_id' t).mul (h.const_add 1)).sub ((h.const_sub 1).const_mul 2)).congr_deriv
    ring!
  have hm : Monotone g := by
    apply monotone_of_deriv_nonneg fun t ↦ (hd t).differentiableAt
    intro t
    rw [(hd t).deriv, sub_nonneg, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos t)).mpr (by linarith only [Real.add_one_le_exp t])
  have h0 : g 0 = 0 := by simp [g]
  have h := hm ha.le
  rw [h0] at h
  unfold g at h
  have hp : 0 < 1 - Real.exp (-a) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  apply le_of_mul_le_mul_left _ hp
  apply le_of_mul_le_mul_left _ ha
  rw [mul_left_comm a (1 - Real.exp (-a))]
  rw [show a * (1 / a + 1 / 2) = 1 + a / 2 by
    rw [mul_add, mul_one_div, div_self ha.ne', mul_one_div]]
  linarith only [h, mul_le_mul_of_nonneg_left hc ha.le]

private theorem ordinary_cost {a c s q β : ℝ} (ha : 0 < a)
    (hc : Real.exp (-a) ≤ (1 - Real.exp (-a)) * c) (hb : 0 < β) :
    let J := q + s / β + s ^ 2
    factor a * q ≤ factor a * (J + 1 / (4 * β ^ 2)) ∧
    (Real.log a * s) ^ 2 + factor a * (q - c * s ^ 2) ≤ factor a * (J + 1 / (2 * β ^ 2)) := by
  intro J
  have hp : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hp
    unfold J
    have hv : 0 ≤ s ^ 2 + s / β + 1 / (4 * β ^ 2) := by
      field_simp
      nlinarith only [sq_nonneg (2 * β*s + 1)]
    linarith only [hv]
  · rw [show (Real.log a * s) ^ 2 = factor a * (1 / a * s ^ 2) by
      unfold factor; field_simp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have he := mul_le_mul_of_nonneg_right (half_credit ha hc) (sq_nonneg s)
    have hv : 0 ≤ s ^ 2 / 2 + s / β + 1 / (2 * β ^ 2) := by
      field_simp
      nlinarith only [sq_nonneg (β*s + 1)]
    unfold J
    linarith only [he,hv]

variable (N : ℕ) [NeZero N]
local notation "n" => (2 * N)
local notation "M" => slice4 N
local notation "P" => polyPartition4D G R
local notation "S" => slope N
local notation "Q" => weightedShift N
local notation "𝓘" => SliceMode M 2

set_option maxHeartbeats 1200000 in
-- Use the same spectral frame for the charge and both physical estimates.
open scoped Classical in
/-- At each positive coupling and side the signed pair sum converges to
the physical covariance with the linear and quadratic slope terms restored.
Both upper estimates have errors independent of the side and the slope. -/
theorem signed_limit {β : ℝ} (hb : 0 < β) (ha : 0 < A β n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ (U C D : Matrix (𝓘 k) (𝓘 k) ℝ) (x : 𝓘 k → ℝ)
      (a : 𝓘 k → 𝓘 k → ℝ),
      (∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) k i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ gramSlice G M R β (K := k) = U * diagonal x * Uᵀ ∧
      (∀ i, 0 ≤ x i) ∧ D = Uᵀ * diagonal (fun i : 𝓘 k ↦ (sliceModeDeg i : ℝ)) * U ∧
      let B := Uᵀ * insertion G M R β k * U
      let H := Uᵀ * C * U
      let z := P β k (cons4 n M)
      let w := P β k (cons4 (2 * n) M)
      let b := center x a (m x B n z - 2 * m x B (2 * n) w)
      let r := response x (residue x H D a) b n
      let q := balance x B H D a n z w
      let J := (q (fun r ↦ max r 0) - q (fun r ↦ max (-r) 0)) / β ^ 2
      let f := factor (A β n)
      data x B H D a ∧ 0 ≤ q (fun r ↦ max r 0) ∧ 0 ≤ q (fun r ↦ max (-r) 0) ∧
        0 ≤ overlap x b n w ∧
        q (fun t ↦ max t 0) - q (fun t ↦ max (-t) 0) =
          2 * (↑(2 * N : ℕ) : ℝ) * (contrast x r n z w - overlap x b n w) ∧
        |J - (Q β + S β / β + S β ^ 2)| < ε ∧
        f * Q β ≤ f * (J + 1 / (4 * β ^ 2) + ε) ∧
        (Real.log (A β n) * S β) ^ 2 + f * (Q β - slopeCoeff N β * S β ^ 2) ≤
          f * (J + 1 / (2 * β ^ 2) + ε) := by
  obtain ⟨hv,hq⟩ := WilsonJet.su2 N hb
  have hl := (hq.add (hv.pow 2)).div_const (β ^ 2)
  rw [show (β ^ 2 * Q β + β * S β + (β * S β) ^ 2) / β ^ 2 =
    Q β + S β / β + S β ^ 2 by field_simp] at hl
  have hN := NeZero.pos N
  have he := ordinary_cost (s := S β) (q := Q β) ha (coefficient_interval N hb ha).1 hb
  have hf : 0 ≤ factor (A β n) := mul_nonneg ha.le (sq_nonneg _)
  filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with k hk
  obtain ⟨U,C,D,x,a,hc,hu,hr,ht,hx,eqD,hd,hp,hm,ho,hrw,e⟩ :=
    at_cutoff G M R k hb («n» := n) (by omega)
  change dist ((deriv (deriv (polyLog N β k)) 0 + (deriv (polyLog N β k) 0) ^ 2) / β ^ 2)
    (Q β + S β / β + S β ^ 2) < ε at hk
  rw [Real.dist_eq] at hk
  unfold polyLog at hk
  rw [e] at hk
  refine ⟨U,C,D,x,a,hc,hu,hr,ht,hx,eqD,hd,hp,hm,ho,hrw,hk,?_,?_⟩
  · exact he.1.trans (mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.mp hk).1]) hf)
  · exact he.2.trans (mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.mp hk).1]) hf)

end PhysicalLimit

end
end Aperanton.WilsonJointContact
