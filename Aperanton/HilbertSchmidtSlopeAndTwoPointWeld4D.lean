/-
  Aperanton/HilbertSchmidtSlopeAndTwoPointWeld4D.lean -- THE SQUARED SLOPE OF THE SWAP DEFECT AT AN
  EVEN SIDE IS AT MOST (4N)^2 (exp(defect) - 1) TIMES THE REFLECTED COVARIANCE OF ONE LAYER OF
  PLAQUETTES; THE WALK FROM ONE BOUND OF THAT COVARIANCE (HSS0 TO HSS5).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DK (staked before this module, commit 40ba03f07b).  2026-12-05.

  `s = charPlaq G R`; the side is `2N`, the slice `slice4 N`.  THE LAYER: one slab of width one
  for every plaquette with a time side over a link of the slice and for every plaquette of the
  slice (`layerSlab`), all coefficients `1`.  `meanE(n)` is the Wilson expectation, on the circle
  `n`, of the sum of the variables `β · shiftedChar` of the plaquettes of one layer; `pairE` the
  expectation of that sum times its mirror image.

    HSS0 `wilson_reflected_cov_nonneg`: `meanE(L)^2 ≤ pairE(L; 2b, 2c)` for every combination of
         slabs of one width, `L = 2 (b + (w + 1) + c)`, `β ≥ 0`.
    HSS1 `trace_pow_six_le`: for a symmetric real matrix, `tr(T^(6h)) ≤ tr(T^(2h)) tr(T^(4h))`.
    HSS2 `wilsonPartition4D_three_le`: `Z(3L) ≤ Z(L) Z(2L)` for `L = 2h`, `β ≥ 0`;
         `purity_factor_le_exp`: `Z(L) Z(3L) / Z(2L)^2 - 1 ≤ exp(2 log Z(L) - log Z(2L)) - 1`.
    HSS3 `mul_expect_plaqSum_eq_layer`: `β E_n[plaqSum s] = n · meanE(n) - β (d + 1) |plaquettes|`
         for `n = m + 2`, `β ≥ 0`.  The time translation is read from the trace of a word with one
         step (`expect_stepAt_time`); no translation lemma of the measure is used.
    HSS4 `sq_mul_defectSlope_le`: for `β > 0` and `b + 2 + c = N`,
         `(β · defectSlope s β (2N))^2 ≤ (4N)^2 (exp(swapDefect4D G s β (2N)) - 1)
            (pairE(2N; 2b, 2c) - meanE(2N)^2)`.
    HSS5 `unboundedCold_of_layer_reflected_covariance`: a sufficient form.  If on every sublevel
         `pairE - meanE^2 ≤ (37/8) (β C(β) (k+1) / (2^k M))^2`, then `UnboundedCold`.

  WHAT THIS IS NOT.  HSS4 bounds the slope by a covariance; it does not bound the covariance.
  HSS5 is conditional on one inequality of the lattice measure that nothing here proves.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.HilbertSchmidtThermalShift4D
import Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.WordVarianceCluster4D
open Aperanton.TransferPositiveCoupling4D (frobenius_trace_cs)
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

noncomputable section

/-! ## Part 0. Facts about real numbers -/

/-- A square of a quotient against a quotient. -/
lemma sq_div_le_div {x z c : ℝ} (hz : 0 < z) (h : x ^ 2 ≤ z * c) : (x / z) ^ 2 ≤ c / z := by
  have e1 : (x / z) ^ 2 * z ^ 2 = x ^ 2 := by rw [← mul_pow, div_mul_self_of_ne hz.ne']
  have e2 : c / z * z ^ 2 = z * c := by
    rw [sq, ← mul_assoc, div_mul_self_of_ne hz.ne', mul_comm]
  have h3 : (x / z) ^ 2 * z ^ 2 ≤ c / z * z ^ 2 := by
    rw [e1, e2]
    exact h
  exact le_of_mul_le_mul_right h3 (pow_pos hz 2)

/-- The purity factor against the exponential of the defect, for three positive reals. -/
lemma purity_factor_real {W1 W2 W3 : ℝ} (hW1 : 0 < W1) (hW2 : 0 < W2) (h3 : W3 ≤ W1 * W2) :
    W1 * W3 / W2 ^ 2 - 1 ≤ Real.exp (2 * Real.log W1 - Real.log W2) - 1 := by
  have hexp : Real.exp (2 * Real.log W1 - Real.log W2) = W1 * W1 / W2 := by
    rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hW1, Real.exp_log hW2]
  have hstep : W1 * W3 ≤ W1 * (W1 * W2) := mul_le_mul_of_nonneg_left h3 hW1.le
  have hinv : 0 ≤ (W2 ^ 2)⁻¹ := inv_nonneg.mpr (pow_pos hW2 2).le
  have h4 : W1 * W3 / W2 ^ 2 ≤ W1 * (W1 * W2) / W2 ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hstep hinv
  have h5 : W1 * (W1 * W2) / W2 ^ 2 = W1 * W1 / W2 := by
    rw [div_eq_div_iff (pow_pos hW2 2).ne' hW2.ne']
    ring
  rw [hexp]
  linarith

/-- `exp(1/75) - 1 ≤ 1/74`. -/
lemma exp_one_div_seventyFive_sub_one_le : Real.exp (1 / 75) - 1 ≤ 1 / 74 := by
  have h := Real.add_one_le_exp (-(1 / 75) : ℝ)
  rw [Real.exp_neg] at h
  have he : 0 < Real.exp (1 / 75) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h he.le
  rw [inv_mul_cancel₀ he.ne'] at h2
  linarith

/-- The algebra of HSS4. -/
lemma slope_sq_real {β s E1 E2 m1 m2 p c1 c2 n pref eD dd : ℝ}
    (hs : s = 2 * E1 - E2) (h1 : β * E1 = 2 * n * m1 - β * dd * c1)
    (h2 : β * E2 = 2 * (2 * n) * m2 - β * dd * c2) (hc : c2 = 2 * c1)
    (hHS : (m2 - m1) ^ 2 ≤ pref * (p - m1 ^ 2)) (hcov : m1 ^ 2 ≤ p) (hp : pref ≤ eD) :
    (β * s) ^ 2 ≤ (4 * n) ^ 2 * eD * (p - m1 ^ 2) := by
  have hbs : β * s = -(4 * n) * (m2 - m1) := by
    rw [hs]
    have e : β * (2 * E1 - E2) = 2 * (β * E1) - β * E2 := by ring
    rw [e, h1, h2, hc]
    ring
  rw [hbs]
  have hcov' : 0 ≤ p - m1 ^ 2 := sub_nonneg.mpr hcov
  calc (-(4 * n) * (m2 - m1)) ^ 2 = (4 * n) ^ 2 * (m2 - m1) ^ 2 := by ring
    _ ≤ (4 * n) ^ 2 * (pref * (p - m1 ^ 2)) := mul_le_mul_of_nonneg_left hHS (sq_nonneg _)
    _ ≤ (4 * n) ^ 2 * (eD * (p - m1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hcov') (sq_nonneg _)
    _ = (4 * n) ^ 2 * eD * (p - m1 ^ 2) := by ring

/-- The algebra of HSS5. -/
lemma slope_le_of_cov_real {β s n eD cov cB k1 : ℝ} (hβ : 0 < β) (hn : 0 < n) (hcB : 0 ≤ cB)
    (hk : 0 ≤ k1) (hS : (β * s) ^ 2 ≤ (4 * n) ^ 2 * eD * cov) (hcov : 0 ≤ cov)
    (heD : eD ≤ 1 / 74) (hb : cov ≤ 37 / 8 * (β * cB * k1 / n) ^ 2) : s ≤ cB * k1 := by
  have hR : 0 ≤ β * cB * k1 := mul_nonneg (mul_nonneg hβ.le hcB) hk
  have e : (β * cB * k1 / n) ^ 2 * n ^ 2 = (β * cB * k1) ^ 2 := by
    rw [← mul_pow, div_mul_self_of_ne hn.ne']
  have h1 : (β * s) ^ 2 ≤ (β * cB * k1) ^ 2 := by
    calc (β * s) ^ 2 ≤ (4 * n) ^ 2 * eD * cov := hS
      _ ≤ (4 * n) ^ 2 * (1 / 74) * cov :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heD (sq_nonneg _)) hcov
      _ ≤ (4 * n) ^ 2 * (1 / 74) * (37 / 8 * (β * cB * k1 / n) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg _) (by norm_num))
      _ = (β * cB * k1 / n) ^ 2 * n ^ 2 := by ring
      _ = (β * cB * k1) ^ 2 := e
  have h2 : β * s ≤ β * cB * k1 :=
    (le_abs_self _).trans ((sq_le_sq.mp h1).trans_eq (abs_of_nonneg hR))
  rw [mul_assoc] at h2
  exact le_of_mul_le_mul_left h2 hβ

/-! ## Part 1. Finite matrices (HSS1) -/

section Matrices

variable {I : Type*} [Fintype I]

/-- The squared Frobenius norm of a product is at most the product of the squared norms. -/
lemma frobenius_mul_le (A B : Matrix I I ℝ) :
    ((A * B)ᵀ * (A * B)).trace ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
  have htr : ∀ X : Matrix I I ℝ, (Xᵀ * X).trace = ∑ i, ∑ j, X i j ^ 2 := by
    intro X
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, htr, htr]
  calc ∑ i, ∑ j, (A * B) i j ^ 2
      ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * (∑ k, B k j ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = (∑ i, ∑ k, A i k ^ 2) * (∑ j, ∑ k, B k j ^ 2) :=
        (Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ ∑ k, A i k ^ 2)
          (fun j ↦ ∑ k, B k j ^ 2)).symm
    _ = (∑ i, ∑ j, A i j ^ 2) * (∑ i, ∑ j, B i j ^ 2) := by
        congr 1
        exact Finset.sum_comm

/-- **HSS1.** For a symmetric `T`: `tr(T^(6h)) ≤ tr(T^(2h)) tr(T^(4h))`. -/
theorem trace_pow_six_le [DecidableEq I] (T : Matrix I I ℝ) (hT : Tᵀ = T) (h : ℕ) :
    (T ^ (6 * h)).trace ≤ (T ^ (2 * h)).trace * (T ^ (4 * h)).trace := by
  have hpowT : ∀ k : ℕ, (T ^ k)ᵀ = T ^ k := fun k ↦ by rw [Matrix.transpose_pow, hT]
  have e1 : (T ^ h * T ^ (2 * h))ᵀ * (T ^ h * T ^ (2 * h)) = T ^ (6 * h) := by
    rw [← pow_add, hpowT, ← pow_add]
    congr 1
    ring
  have e2 : (T ^ h)ᵀ * T ^ h = T ^ (2 * h) := by
    rw [hpowT, ← pow_add]
    congr 1
    ring
  have e3 : (T ^ (2 * h))ᵀ * T ^ (2 * h) = T ^ (4 * h) := by
    rw [hpowT, ← pow_add]
    congr 1
    ring
  have key := frobenius_mul_le (T ^ h) (T ^ (2 * h))
  rw [e1, e2, e3] at key
  exact key

end Matrices

/-! ## Part 2. The truncations: the mean and the reflected pair as traces of a block -/

/-- The mean at a truncation as a sum of traces. -/
lemma meanK_eq_block (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (s K : ℕ) [DecidableEq (SliceMode Ms d K)] :
    meanK G R β L Ms sl a s K =
      (∑ i, a i * (slabProd G Ms R β K (sl i) * (gramSlice G Ms R β (K := K)) ^ s).trace) /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  unfold meanK
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [meanWord_prod, mul_div_assoc]

/-- The reflected pair at a truncation as a sum of traces. -/
lemma pairK_eq_block (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (x y K : ℕ) [DecidableEq (SliceMode Ms d K)] :
    pairK G R β L Ms sl a x y K =
      (∑ i, ∑ j, a i * a j * ((slabProd G Ms R β K (sl i))ᵀ *
        (gramSlice G Ms R β (K := K)) ^ x * slabProd G Ms R β K (sl j) *
        (gramSlice G Ms R β (K := K)) ^ y).trace) /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  unfold pairK
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairWord_prod, mul_div_assoc]

/-- The reflected covariance is nonnegative at every truncation. -/
lemma poly_reflected_cov_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w b c L : ℕ) (hL : 2 * (b + (w + 1) + c) = L) :
    meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K ^ 2 ≤
      pairK G R β L Ms sl a (2 * b) (2 * c) K := by
  subst hL
  have hN1 : NeZero (2 * (b + (w + 1) + c)) := ⟨by omega⟩
  have hZ1 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (b + (w + 1) + c)) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have hGT := gramSlice_transpose G Ms R β (K := K)
  have hpow : ((gramSlice G Ms R β (K := K)) ^ (b + (w + 1) + c))ᵀ =
      (gramSlice G Ms R β (K := K)) ^ (b + (w + 1) + c) := by
    rw [Matrix.transpose_pow, hGT]
  have e1 : ((gramSlice G Ms R β (K := K)) ^ (b + (w + 1) + c) *
      (∑ i, a i • ((gramSlice G Ms R β (K := K)) ^ b * slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ c))).trace =
      ∑ i, a i * (slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ ((w + 1) + 2 * b + 2 * c)).trace := by
    rw [Matrix.trace_mul_comm]
    have h := comb_block_mul_pow_trace (gramSlice G Ms R β (K := K)) a
      (fun i ↦ slabProd G Ms R β K (sl i)) b c (b + (w + 1) + c)
    rw [show c + (b + (w + 1) + c) + b = (w + 1) + 2 * b + 2 * c by ring] at h
    exact h
  have e2 : ((∑ i, a i • ((gramSlice G Ms R β (K := K)) ^ b * slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ c))ᵀ *
      (∑ i, a i • ((gramSlice G Ms R β (K := K)) ^ b * slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ c))).trace =
      ∑ i, ∑ j, a i * a j * ((slabProd G Ms R β K (sl i))ᵀ *
        (gramSlice G Ms R β (K := K)) ^ (2 * b) * slabProd G Ms R β K (sl j) *
        (gramSlice G Ms R β (K := K)) ^ (2 * c)).trace :=
    comb_block_transpose_mul_trace (gramSlice G Ms R β (K := K)) hGT a
      (fun i ↦ slabProd G Ms R β K (sl i)) b c
  have e3 : ((gramSlice G Ms R β (K := K)) ^ (b + (w + 1) + c) *
      (gramSlice G Ms R β (K := K)) ^ (b + (w + 1) + c)).trace =
      ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    rw [← pow_add, show b + (w + 1) + c + (b + (w + 1) + c) = 2 * (b + (w + 1) + c) by ring]
  have cs := frobenius_trace_cs ((gramSlice G Ms R β (K := K)) ^ (b + (w + 1) + c))
    (∑ i, a i • ((gramSlice G Ms R β (K := K)) ^ b * slabProd G Ms R β K (sl i) *
      (gramSlice G Ms R β (K := K)) ^ c))
  rw [hpow, e1, e2, e3] at cs
  rw [meanK_eq_block, pairK_eq_block]
  exact sq_div_le_div hZ1 cs

/-! ## Part 3. The Wilson measure: HSS0 and HSS2 -/

/-- **HSS0.** The reflected covariance of a combination of slabs of one width is nonnegative. -/
theorem wilson_reflected_cov_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c L : ℕ) [NeZero L]
    (hL : 2 * (b + (w + 1) + c) = L) :
    meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) ^ 2 ≤
      pairE G R β L Ms sl a (2 * b) (2 * c) := by
  classical
  have tM1 : Tendsto (fun K : ℕ ↦ meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K) atTop
      (𝓝 (meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c))) := by
    unfold meanK meanE
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms
      (word := meanWord sl i ((w + 1) + 2 * b + 2 * c))
      ((meanWord_length sl hw i _).trans (by omega))).const_mul (a i)
  have tP : Tendsto (fun K : ℕ ↦ pairK G R β L Ms sl a (2 * b) (2 * c) K) atTop
      (𝓝 (pairE G R β L Ms sl a (2 * b) (2 * c))) := by
    unfold pairK pairE
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms (word := pairWord sl i j (2 * b) (2 * c))
      ((pairWord_length sl hw i j _ _).trans (by omega))).const_mul (a i * a j)
  refine le_of_tendsto_of_tendsto (tM1.pow 2) tP (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_reflected_cov_nonneg G R hβ Ms sl a w b c L hL

/-- **HSS2.** `Z(3L) ≤ Z(L) Z(2L)` at the Wilson measure, for an even `L`. -/
theorem wilsonPartition4D_three_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] (hL : 2 * h = L) :
    wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) := by
  classical
  have t1 := tendsto_gram_pow_trace G R hβ L Ms
  have t2 := tendsto_gram_pow_trace G R hβ (2 * L) Ms
  have t3 := tendsto_gram_pow_trace G R hβ (3 * L) Ms
  rw [exp_card_time_mul 2 L Ms] at t2
  rw [exp_card_time_mul 3 L Ms] at t3
  have hK : ∀ K : ℕ, ((gramSlice G Ms R β (K := K)) ^ (3 * L)).trace ≤
      ((gramSlice G Ms R β (K := K)) ^ L).trace *
        ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace := by
    intro K
    have key := trace_pow_six_le (gramSlice G Ms R β (K := K)) (gramSlice_transpose G Ms R β) h
    rw [show 6 * h = 3 * (2 * h) by ring, show 4 * h = 2 * (2 * h) by ring, hL] at key
    exact key
  have hle := le_of_tendsto_of_tendsto t3 (t1.mul t2) (Filter.Eventually.of_forall hK)
  have hE : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) := Real.exp_pos _
  refine le_of_mul_le_mul_left ?_ (pow_pos hE 3)
  calc Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) ^ 3 *
        wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms)
      ≤ Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
          wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) ^ 2 *
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms)) := hle
    _ = Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) ^ 3 *
        (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms)) := by ring

/-- **HSS2, second half.** The purity factor is at most the exponential of the axis-0 defect
minus one. -/
theorem purity_factor_le_exp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] (hL : 2 * h = L) :
    wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1 ≤
      Real.exp (exactAxis0Defect G R β L Ms) - 1 :=
  purity_factor_real (wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L Ms))
    (wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (2 * L) Ms))
    (wilsonPartition4D_three_le G R hβ Ms h L hL)

/-! ## Part 4. Words with one step: the variable of one plaquette, and the time translation -/

/-- The word of length `n` whose one step `st` stands at the time `t`. -/
def stepAt {Ms : Fin 3 → ℕ} (n t : ℕ) (st : Step Ms) : List (Step Ms) :=
  List.replicate t 0 ++ st :: List.replicate (n - 1 - t) 0

lemma stepAt_length {Ms : Fin 3 → ℕ} (n t : ℕ) (ht : t < n) (st : Step Ms) :
    (stepAt n t st).length = n := by
  unfold stepAt
  rw [List.length_append, List.length_replicate, List.length_cons, List.length_replicate]
  omega

lemma getD_replicate_zero {α : Type*} [Zero α] (m k : ℕ) :
    (List.replicate m (0 : α)).getD k 0 = 0 := by
  rcases lt_or_ge k m with h | h
  · exact List.getD_replicate _ h
  · exact List.getD_eq_default _ _ (by rw [List.length_replicate]; exact h)

lemma getD_stepAt_self {Ms : Fin 3 → ℕ} (n t : ℕ) (st : Step Ms) :
    (stepAt n t st).getD t 0 = st := by
  unfold stepAt
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]), List.length_replicate,
    Nat.sub_self]
  rfl

lemma getD_stepAt_of_ne {Ms : Fin 3 → ℕ} (n t : ℕ) (st : Step Ms) {j : ℕ} (hj : j ≠ t) :
    (stepAt n t st).getD j 0 = 0 := by
  unfold stepAt
  rcases lt_or_gt_of_ne hj with h | h
  · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact h)]
    exact getD_replicate_zero _ _
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; exact h.le),
      List.length_replicate]
    obtain ⟨k, hk⟩ : ∃ k, j - t = k + 1 := ⟨j - t - 1, by omega⟩
    rw [hk, List.getD_cons_succ]
    exact getD_replicate_zero _ _

/-- The step with the exponent `1` on one plaquette of the layer: the plaquette with a time side
over a link (`Sum.inl`) or a plaquette of the slice (`Sum.inr`). -/
def oneStep {Ms : Fin 3 → ℕ} : Link3D Ms ⊕ Plaquette3D Ms → Step Ms
  | Sum.inl e => (0, Pi.single e 1)
  | Sum.inr q => (Pi.single q 1, 0)

/-- The plaquette of the torus `cons4 n Ms` over an index of the layer, at the time `τ`. -/
def layerPlaq {Ms : Fin 3 → ℕ} (n : ℕ) (τ : ZMod n) (x : Link3D Ms ⊕ Plaquette3D Ms) :
    Plaquette4D (cons4 n Ms) :=
  plaqSplitEquiv n Ms (Sum.map (Prod.mk τ) (Prod.mk τ) x)

/-- The slab of width one of an index of the layer. -/
def layerSlab {Ms : Fin 3 → ℕ} :
    Link3D Ms ⊕ Plaquette3D Ms → SlabTail Ms × (Plaquette3D Ms → ℕ)
  | Sum.inl e => ([(Pi.single e 1, 0)], 0)
  | Sum.inr q => ([(0, 0)], Pi.single q 1)

lemma layerSlab_length {Ms : Fin 3 → ℕ} (x : Link3D Ms ⊕ Plaquette3D Ms) :
    (layerSlab x).1.length = 1 := by
  rcases x with e | q <;> rfl

lemma meanWord_layerSlab {Ms : Fin 3 → ℕ} (x : Link3D Ms ⊕ Plaquette3D Ms) (s : ℕ) :
    meanWord layerSlab x s = stepAt (s + 2) 0 (oneStep x) := by
  rcases x with e | q <;> rfl

lemma wordIdx_stepAt_self {Ms : Fin 3 → ℕ} (n t : ℕ) [NeZero n] (ht : t < n)
    (x : Link3D Ms ⊕ Plaquette3D Ms) :
    wordIdx (L := n) (stepAt n t (oneStep x)) (layerPlaq n (t : ZMod n) x) = 1 := by
  have hv : ZMod.val (t : ZMod n) = t := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  rcases x with e | q
  · change wordIdx (L := n) (stepAt n t (oneStep (Sum.inl e)))
      (plaqSplitEquiv n Ms (Sum.inl ((t : ZMod n), e))) = 1
    rw [wordIdx_inl]
    change ((stepAt n t (oneStep (Sum.inl e))).getD (ZMod.val (t : ZMod n)) 0).2 e = 1
    rw [hv, getD_stepAt_self]
    exact Pi.single_eq_same e 1
  · change wordIdx (L := n) (stepAt n t (oneStep (Sum.inr q)))
      (plaqSplitEquiv n Ms (Sum.inr ((t : ZMod n), q))) = 1
    rw [wordIdx_inr]
    change ((stepAt n t (oneStep (Sum.inr q))).getD (ZMod.val (t : ZMod n)) 0).1 q = 1
    rw [hv, getD_stepAt_self]
    exact Pi.single_eq_same q 1

lemma wordIdx_stepAt_of_ne {Ms : Fin 3 → ℕ} (n t : ℕ) [NeZero n]
    (x : Link3D Ms ⊕ Plaquette3D Ms) (p : Plaquette4D (cons4 n Ms))
    (hp : p ≠ layerPlaq n (t : ZMod n) x) :
    wordIdx (L := n) (stepAt n t (oneStep x)) p = 0 := by
  obtain ⟨y, rfl⟩ := (plaqSplitEquiv n Ms).surjective p
  rcases y with ⟨τ, e'⟩ | ⟨τ, q'⟩
  · rw [wordIdx_inl]
    change ((stepAt n t (oneStep x)).getD (ZMod.val τ) 0).2 e' = 0
    by_cases hτ : ZMod.val τ = t
    · rw [hτ, getD_stepAt_self]
      rcases x with e | q
      · change (Pi.single e 1 : Link3D Ms → ℕ) e' = 0
        refine Pi.single_eq_of_ne ?_ 1
        intro hee
        refine hp ?_
        have hτ' : τ = (t : ZMod n) := by rw [← hτ, ZMod.natCast_zmod_val]
        rw [hee, hτ']
        rfl
      · rfl
    · rw [getD_stepAt_of_ne n t _ hτ]
      rfl
  · rw [wordIdx_inr]
    change ((stepAt n t (oneStep x)).getD (ZMod.val τ) 0).1 q' = 0
    by_cases hτ : ZMod.val τ = t
    · rw [hτ, getD_stepAt_self]
      rcases x with e | q
      · rfl
      · change (Pi.single q 1 : Plaquette3D Ms → ℕ) q' = 0
        refine Pi.single_eq_of_ne ?_ 1
        intro hqq
        refine hp ?_
        have hτ' : τ = (t : ZMod n) := by rw [← hτ, ZMod.natCast_zmod_val]
        rw [hqq, hτ']
        rfl
    · rw [getD_stepAt_of_ne n t _ hτ]
      rfl

/-- The monomial of a word with one step of one plaquette is the variable of that plaquette. -/
lemma plaqMono_stepAt (G : Type*) [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ}
    [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (n t : ℕ) [NeZero n]
    (ht : t < n) (x : Link3D Ms ⊕ Plaquette3D Ms) (U : Link4D (cons4 n Ms) → G) :
    plaqMono G R β (wordIdx (L := n) (stepAt n t (oneStep x))) U =
      β * shiftedChar G R (plaquetteHolonomy4D U (layerPlaq n (t : ZMod n) x)) := by
  unfold plaqMono
  rw [Finset.prod_eq_single (layerPlaq n (t : ZMod n) x)]
  · rw [wordIdx_stepAt_self n t ht x, pow_one]
  · intro p _ hp
    rw [wordIdx_stepAt_of_ne n t x p hp, pow_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The product of the step matrices of a word with one step. -/
lemma stepAt_prod (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    [DecidableEq (SliceMode Ms d K)] (n t : ℕ) (st : Step Ms) :
    ((stepAt n t st).map (stepMat G Ms R β K)).prod =
      (gramSlice G Ms R β (K := K)) ^ t * (stepMat G Ms R β K st *
        (gramSlice G Ms R β (K := K)) ^ (n - 1 - t)) := by
  unfold stepAt
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    List.map_replicate, List.prod_replicate, stepMat_zero]

/-- The trace of a word with one step does not depend on the time of the step. -/
lemma stepAt_trace (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    [DecidableEq (SliceMode Ms d K)] (n t : ℕ) (ht : t < n) (st : Step Ms) :
    (((stepAt n t st).map (stepMat G Ms R β K)).prod).trace =
      (((stepAt n 0 st).map (stepMat G Ms R β K)).prod).trace := by
  have e : n - 1 - t + t = n - 1 - 0 := by omega
  rw [stepAt_prod, stepAt_prod, Matrix.trace_mul_comm, pow_zero, Matrix.one_mul,
    Matrix.mul_assoc, ← pow_add, e]

/-- The Wilson expectation of the monomial of a word with one step does not depend on the time
of the step. -/
lemma expect_stepAt_time (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (n t : ℕ) [NeZero n] (ht : t < n) (st : Step Ms) :
    ymExpect4D G (charPlaq G R) β (cons4 n Ms)
        (plaqMono G R β (wordIdx (L := n) (stepAt n t st))) =
      ymExpect4D G (charPlaq G R) β (cons4 n Ms)
        (plaqMono G R β (wordIdx (L := n) (stepAt n 0 st))) := by
  classical
  have h1 := tendsto_word_expect G R hβ n Ms (word := stepAt n t st) (stepAt_length n t ht st)
  have h0 := tendsto_word_expect G R hβ n Ms (word := stepAt n 0 st)
    (stepAt_length n 0 (NeZero.pos n) st)
  have h1' : Tendsto (fun K : ℕ ↦ (((stepAt n 0 st).map (stepMat G Ms R β K)).prod).trace /
      ((gramSlice G Ms R β (K := K)) ^ n).trace) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 n Ms)
        (plaqMono G R β (wordIdx (L := n) (stepAt n t st))))) :=
    h1.congr fun K ↦ by rw [stepAt_trace G Ms R β K n t ht st]
  exact tendsto_nhds_unique h1' h0

/-! ## Part 5. The mean action is the number of layers times the mean of one layer (HSS3) -/

/-- The variable of one plaquette is a continuous function of the configuration. -/
lemma continuous_plaqVar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (p : Plaquette4D N) :
    Continuous (fun U : Link4D N → G ↦ β * shiftedChar G R (plaquetteHolonomy4D U p)) := by
  unfold shiftedChar
  exact continuous_const.mul ((continuous_const.add (continuous_charPlaq G R)).comp
    (continuous_plaquetteHolonomy4D G p))

/-- A sum over the plaquettes of the torus, layer by layer. -/
lemma sum_plaquette_eq_sum_layer {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (n : ℕ) [NeZero n]
    (F : Plaquette4D (cons4 n Ms) → ℝ) :
    ∑ p, F p = ∑ τ : ZMod n, ∑ x : Link3D Ms ⊕ Plaquette3D Ms, F (layerPlaq n τ x) := by
  rw [← (plaqSplitEquiv n Ms).sum_comp F, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_sum_type]
  rfl

/-- **HSS3.** `β` times the mean action on the torus of time extent `n = m + 2` is `n` times the
mean of the layer minus a constant. -/
theorem mul_expect_plaqSum_eq_layer (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m n : ℕ) [NeZero n] (hn : m + 2 = n) :
    β * ymExpect4D G (charPlaq G R) β (cons4 n Ms) (plaqSum (charPlaq G R)) =
      (n : ℝ) * meanE G R β n Ms layerSlab (fun _ ↦ 1) m -
        β * ((d : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 n Ms)) : ℝ) := by
  subst hn
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hterm : ∀ (p : Plaquette4D (cons4 (m + 2) Ms)) (U : Link4D (cons4 (m + 2) Ms) → G),
      β * charPlaq G R (plaquetteHolonomy4D U p) =
        β * shiftedChar G R (plaquetteHolonomy4D U p) - β * ((d : ℝ) + 1) := by
    intro p U
    unfold shiftedChar
    ring
  have h1 : β * ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms) (plaqSum (charPlaq G R)) =
      ∑ p : Plaquette4D (cons4 (m + 2) Ms),
        (ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
          (fun U ↦ β * shiftedChar G R (plaquetteHolonomy4D U p)) - β * ((d : ℝ) + 1)) := by
    rw [← ymExpect4D_const_mul G (charPlaq G R) β (cons4 (m + 2) Ms) β
      (plaqSum (charPlaq G R))]
    have hfun : (fun U : Link4D (cons4 (m + 2) Ms) → G ↦ β * plaqSum (charPlaq G R) U) =
        fun U ↦ ∑ p : Plaquette4D (cons4 (m + 2) Ms),
          (β * shiftedChar G R (plaquetteHolonomy4D U p) - β * ((d : ℝ) + 1)) := by
      funext U
      unfold plaqSum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ hterm p U
    rw [hfun]
    refine (Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β Finset.univ
      (fun p U ↦ β * shiftedChar G R (plaquetteHolonomy4D U p) - β * ((d : ℝ) + 1))
      (fun p _ ↦ (continuous_plaqVar G R β p).sub continuous_const)).trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (ymExpect4D_sub G hs β (cons4 (m + 2) Ms) (continuous_plaqVar G R β p)
      continuous_const).trans (by rw [ymExpect4D_const G hs β (cons4 (m + 2) Ms)])
  have hx : ∀ (τ : ZMod (m + 2)) (x : Link3D Ms ⊕ Plaquette3D Ms),
      ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
          (fun U ↦ β * shiftedChar G R (plaquetteHolonomy4D U (layerPlaq (m + 2) τ x))) =
        ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
          (plaqMono G R β (wordIdx (L := m + 2) (meanWord layerSlab x m))) := by
    intro τ x
    have hτ : ((ZMod.val τ : ℕ) : ZMod (m + 2)) = τ := ZMod.natCast_zmod_val τ
    have hlt : ZMod.val τ < m + 2 := ZMod.val_lt τ
    have hfun : (fun U : Link4D (cons4 (m + 2) Ms) → G ↦
        β * shiftedChar G R (plaquetteHolonomy4D U (layerPlaq (m + 2) τ x))) =
        plaqMono G R β (wordIdx (L := m + 2) (stepAt (m + 2) (ZMod.val τ) (oneStep x))) := by
      funext U
      rw [plaqMono_stepAt G R β (m + 2) (ZMod.val τ) hlt x U, hτ]
    rw [hfun, expect_stepAt_time G R hβ Ms (m + 2) (ZMod.val τ) hlt (oneStep x),
      meanWord_layerSlab x m]
  have h2 : ∑ p : Plaquette4D (cons4 (m + 2) Ms),
      ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
        (fun U ↦ β * shiftedChar G R (plaquetteHolonomy4D U p)) =
      ((m + 2 : ℕ) : ℝ) * meanE G R β (m + 2) Ms layerSlab (fun _ ↦ 1) m := by
    rw [sum_plaquette_eq_sum_layer (m + 2)
      (fun p ↦ ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
        (fun U ↦ β * shiftedChar G R (plaquetteHolonomy4D U p)))]
    calc (∑ τ : ZMod (m + 2), ∑ x : Link3D Ms ⊕ Plaquette3D Ms,
            ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
              (fun U ↦ β * shiftedChar G R
                (plaquetteHolonomy4D U (layerPlaq (m + 2) τ x))))
        = ∑ _τ : ZMod (m + 2), ∑ x : Link3D Ms ⊕ Plaquette3D Ms,
            ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms)
              (plaqMono G R β (wordIdx (L := m + 2) (meanWord layerSlab x m))) :=
          Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun x _ ↦ hx τ x
      _ = ((m + 2 : ℕ) : ℝ) * meanE G R β (m + 2) Ms layerSlab (fun _ ↦ 1) m := by
          unfold meanE
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ (one_mul _).symm
  rw [h1, Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ## Part 6. The slope of the swap defect (HSS4) and the walk (HSS5) -/

/-- **HSS4.** For `β > 0`, a side `2N` and gaps `b + 2 + c = N`: the square of `β` times the
slope of the swap defect is at most `(4N)^2 (exp(defect) - 1)` times the reflected covariance
of one layer of plaquettes on the circle `2N`. -/
theorem sq_mul_defectSlope_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))]
    (b c : ℕ) (hN : b + 2 + c = N) :
    (β * defectSlope (charPlaq G R) β (2 * N)) ^ 2 ≤
      (4 * (N : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) *
        (pairE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) (2 * b) (2 * c) -
          meanE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2) := by
  have hL : 2 * (b + (1 + 1) + c) = 2 * N := by omega
  have hslope : defectSlope (charPlaq G R) β (2 * N) =
      2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (plaqSum (charPlaq G R)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (plaqSum (charPlaq G R)) := by
    have h1 := hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G R) hβ
      (NeZero.pos (2 * N))
    have h2 := (hasDerivAt_exactAxis0Defect_and_meanPlaq_diff G R β (2 * N) (slice4 N)).1
    have hev : (fun x : ℝ ↦ swapDefect4D G (charPlaq G R) x (2 * N)) =ᶠ[𝓝 β]
        fun x : ℝ ↦ exactAxis0Defect G R x (2 * N) (slice4 N) := by
      filter_upwards [Ioi_mem_nhds hβ] with x hx
      exact (kernel_box_facts G R (le_of_lt hx) N).1
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hHS := wilson_hilbertSchmidt_shift G R hβ.le (slice4 N) layerSlab (fun _ ↦ 1) 1
    layerSlab_length b c (2 * N) hL
  have hcov := wilson_reflected_cov_nonneg G R hβ.le (slice4 N) layerSlab (fun _ ↦ 1) 1
    layerSlab_length b c (2 * N) hL
  have hpref := purity_factor_le_exp G R hβ.le (slice4 N) N (2 * N) rfl
  rw [← (kernel_box_facts G R hβ.le N).1] at hpref
  have hE1 := mul_expect_plaqSum_eq_layer G R hβ.le (slice4 N) ((1 + 1) + 2 * b + 2 * c)
    (2 * N) (by omega)
  have hE2 := mul_expect_plaqSum_eq_layer G R hβ.le (slice4 N)
    (3 * (1 + 1) + 4 * b + 4 * c) (2 * (2 * N)) (by omega)
  have hcard := card_plaquette_time_mul 2 (2 * N) (slice4 N)
  refine slope_sq_real (dd := (d : ℝ) + 1)
    (c1 := (Fintype.card (Plaquette4D (cons4 (2 * N) (slice4 N))) : ℝ))
    (c2 := (Fintype.card (Plaquette4D (cons4 (2 * (2 * N)) (slice4 N))) : ℝ))
    hslope ?_ ?_ ?_ hHS hcov hpref
  · rw [hE1, Nat.cast_mul, Nat.cast_ofNat]
  · rw [hE2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  · rw [hcard, Nat.cast_ofNat]

/-- **HSS5.** A sufficient form: the walk from one bound of the reflected covariance of one
layer on every sublevel. -/
theorem unboundedCold_of_layer_reflected_covariance (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {C : ℝ → ℝ} (hC_cont : Continuous C) (hC_nonneg : ∀ β, 0 ≤ C β)
    (hcov : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf G L₀ (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ b c : ℕ, b + 2 + c = 2 ^ k * M ∧
        pairE G L₀.carrier.rep β (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) layerSlab
            (fun _ ↦ 1) (2 * b) (2 * c) -
          meanE G L₀.carrier.rep β (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) layerSlab
            (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2 ≤
          37 / 8 * (β * C β * ((k : ℝ) + 1) / ((2 ^ k * M : ℕ) : ℝ)) ^ 2) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  refine unboundedCold_of_continuous_linear_slopes G L₀ (Nat.mul_pos two_pos hM) hC_cont ?_
  intro k β hlast h75
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have h2Nk : 0 < 2 ^ k * (2 * M) :=
    Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos hM)
  have hβ : 0 < β := lt_of_lt_of_le (lastColdOf_pos G L₀ h2Nk) hlast
  have i1 : NeZero (2 ^ k * M) := ⟨hNk.ne'⟩
  have i2 : NeZero (2 * (2 ^ k * M)) := ⟨mul_ne_zero two_ne_zero hNk.ne'⟩
  have i3 : NeZero (2 * (2 * (2 ^ k * M))) :=
    ⟨mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hNk.ne')⟩
  have i4 : NeZero (3 * (2 * (2 ^ k * M))) :=
    ⟨mul_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hNk.ne')⟩
  obtain ⟨b, c, hbc, hbound⟩ := hcov k β hlast h75
  have hside : 2 ^ k * (2 * M) = 2 * (2 ^ k * M) := by ring
  have hplaq : L₀.carrier.wilsonPlaq = charPlaq G L₀.carrier.rep := rfl
  rw [hside, hplaq] at h75 ⊢
  have hS := sq_mul_defectSlope_le G L₀.carrier.rep hβ (2 ^ k * M) b c hbc
  have hc0 := wilson_reflected_cov_nonneg G L₀.carrier.rep hβ.le (slice4 (2 ^ k * M))
    layerSlab (fun _ ↦ 1) 1 layerSlab_length b c (2 * (2 ^ k * M)) (by omega)
  have heD : Real.exp (swapDefect4D G (charPlaq G L₀.carrier.rep) β (2 * (2 ^ k * M))) - 1 ≤
      1 / 74 :=
    (sub_le_sub_right (Real.exp_le_exp.mpr h75) 1).trans exp_one_div_seventyFive_sub_one_le
  exact slope_le_of_cov_real hβ (Nat.cast_pos.mpr hNk) (hC_nonneg β) (by positivity) hS
    (sub_nonneg.mpr hc0) heD hbound

end

end Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
