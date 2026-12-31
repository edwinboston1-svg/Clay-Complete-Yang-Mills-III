/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactWilsonTemporalTraceBetweenDyadicBoxes4D
import Aperanton.WordVarianceCluster4D

/-!
# A common vacuum for all time periods of a Wilson slab

Use the actual Gram eigenvalue ratios at one cutoff for all words and
periods. Controlling the remainder against one common vacuum matrix element
gives a Cauchy estimate across different physical time periods. This is
stronger than a comparison of correlations on one periodic box.

The change of basis and word expansion below follow WeightedGramBlocks and
WordVarianceCluster4D. Here the vacuum is selected before the lengths and
the error is measured by the excited trace at the return distance plus one.
-/

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.TraceRung Aperanton.SwapDefectEnlargement Aperanton.WilsonBetweenBoxes4D

namespace Aperanton.CommonWilsonVacuum4D

noncomputable section

/-- A nonnegative function of the forward gap, with uniform decay for every increment. -/
def Profile (N : ℕ) (q : ℝ) (V : ℕ → ℝ) : Prop :=
  (∀ g, 0 ≤ V g) ∧ ∀ g h : ℕ, V (g + h) ≤ q ^ ((h : ℝ) / N) * V g

section Frame

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Remove the denominator in the vacuum term, paying one extra excited trace. -/
theorem vacuum_error {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I)
    (hi₀ : x i₀ = 1) {P : Matrix I I ℝ} {C : ℝ} (hP : WB x P C) (g b s n : ℕ)
    (hs : b ≤ s) (hn : b + 1 ≤ n) (hr : rsum x i₀ (b + 1) ≤ 1) :
    |cv x P g b s n - vacPart x P i₀ g| ≤ 7 * C ^ 2 * rsum x i₀ (b + 1) := by
  have hv : vacPart x P i₀ g ≤ C ^ 2 := by
    have hc := WB_colsum hx0 hx1 hP i₀
    rw [hi₀, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hc
    refine le_trans (b := ∑ i ∈ Finset.univ.erase i₀, P i i₀ ^ 2) ?_
      (by linarith only [hc, sq_nonneg (P i₀ i₀)])
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (hx0 i) (hx1 i))
  have hv0 := vacPart_nonneg hx0 P i₀ g
  have hn' := rsum_anti hx0 hx1 i₀ hn
  have hs' := rsum_anti hx0 hx1 i₀ (Nat.succ_le_succ hs)
  have hn0 := rsum_nonneg hx0 i₀ n
  have hs0 := rsum_nonneg hx0 i₀ (s + 1)
  have hz := sum_pow_eq_one_add_rsum i₀ hi₀ n
  have hvd : |vacPart x P i₀ g / (∑ i, x i ^ n) - vacPart x P i₀ g| ≤
      C ^ 2 * rsum x i₀ (b + 1) := by
    rw [hz, abs_sub_comm,
      show vacPart x P i₀ g - vacPart x P i₀ g / (1 + rsum x i₀ n) =
        (vacPart x P i₀ g * rsum x i₀ n) / (1 + rsum x i₀ n) by field_simp; ring,
      abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_mul hv hn' hn0 (sq_nonneg _))
  have ha := cv_sub_vac hx0 hx1 i₀ hi₀ hP g b s n
  have hb : rsum x i₀ n + 2 * rsum x i₀ (b + 1) + 2 * rsum x i₀ (s + 1) +
      rsum x i₀ (s + 1) ^ 2 ≤ 6 * rsum x i₀ (b + 1) := by
    linarith only [hn', hs', mul_le_mul_of_nonneg_left (hs'.trans hr) hs0]
  refine (abs_sub_le _ (vacPart x P i₀ g / (∑ i, x i ^ n)) _).trans ?_
  linarith only [ha, hvd, mul_le_mul_of_nonneg_left hb (sq_nonneg C)]

/-- A single vacuum term valid for all forward and return lengths. -/
private theorem vacuum_frame {G U : Matrix I I ℝ} {lam : I → ℝ}
    (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hlam : ∀ i, 0 ≤ lam i) (i₀ : I) (hmax : ∀ i, lam i ≤ lam i₀) (hpos : 0 < lam i₀)
    (B : Matrix I I ℝ) {C : ℝ} (w : ℕ)
    (hB : ∀ l : ℝ, 0 ≤ l → (∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ l * (p ⬝ᵥ p)) → GBound G B (C * l ^ w))
    {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 0 < q)
    (he : ∀ i, i ≠ i₀ → (lam i / lam i₀) ^ N < q) :
    ∃ V, Profile N q V ∧ ∀ g b : ℕ, ∀ r : ℝ,
      (∑ i, (lam i / lam i₀) ^ (b + 1)) - 1 ≤ r → r ≤ 1 →
      |((Bᵀ * G ^ g * B * G ^ b).trace / (G ^ (2 * (w + 1) + g + b)).trace -
        ((B * G ^ (w + 1 + g + b)).trace / (G ^ (2 * (w + 1) + g + b)).trace) ^ 2) - V g| ≤
        7 * C ^ 2 * r := by
  set lam0 := lam i₀ with hlam0def
  have hlam0ne : lam0 ≠ 0 := hpos.ne'
  set x : I → ℝ := fun i ↦ lam i / lam0 with hxdef
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ div_nonneg (hlam i) hpos.le
  have hx1 : ∀ i, x i ≤ 1 := fun i ↦ (div_le_one hpos).mpr (hmax i)
  have hxi₀ : x i₀ = 1 := div_self hlam0ne
  set D : Matrix I I ℝ := Matrix.diagonal x with hDdef
  have hD : hatn U lam0 G = D := hatn_gram hspec hUtU lam0
  have hDpow : ∀ k : ℕ, D ^ k = Matrix.diagonal (fun i ↦ x i ^ k) := by
    intro k
    rw [hDdef, Matrix.diagonal_pow]
    rfl
  -- the Rayleigh bound at the top eigenvalue
  have hRay : ∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ lam0 * (p ⬝ᵥ p) := by
    intro p
    set q : I → ℝ := Uᵀ *ᵥ p with hq
    have hUq : U *ᵥ q = p := by
      rw [hq, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have h1 := dot_gram hspec hUtU q
    rw [hUq] at h1
    have h2 : q ⬝ᵥ q = p ⬝ᵥ p := by
      have e : p ᵥ* U = q := by
        rw [hq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      calc q ⬝ᵥ q = p ᵥ* U ⬝ᵥ Uᵀ *ᵥ p := by rw [e]
        _ = p ⬝ᵥ U *ᵥ (Uᵀ *ᵥ p) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = p ⬝ᵥ p := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    rw [h1, ← h2]
    change ∑ i, lam i * q i ^ 2 ≤ lam0 * ∑ i, q i * q i
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (q i))
    calc lam i * q i ^ 2 ≤ lam i₀ * q i ^ 2 := this
      _ = lam0 * (q i * q i) := by rw [hlam0def]; ring
  -- the hatted block
  set H : Matrix I I ℝ := hatn U lam0 B with hH
  have hWH : WB x H (C * lam0 ^ w) := WB_hatn hspec hUtU hpos (hB lam0 hpos.le hRay)
  have hHT : hatn U lam0 Bᵀ = Hᵀ := by
    rw [hH]
    unfold hatn
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  -- traces of powers of `G`
  have hGpow : ∀ k : ℕ, (G ^ k).trace = lam0 ^ k * ∑ i, x i ^ k := by
    intro k
    have h := trace_listProd hUUt hUtU hlam0ne (List.replicate k G)
    rw [List.prod_replicate, List.length_replicate, List.map_replicate, List.prod_replicate,
      hD, hDpow, Matrix.trace_diagonal] at h
    exact h
  let V : ℕ → ℝ := fun g ↦ (lam0 ^ (2 * w))⁻¹ * vacPart x H i₀ g
  have ht : 0 < (lam0 ^ (2 * w))⁻¹ := inv_pos.mpr (pow_pos hpos _)
  refine ⟨V, ⟨fun g ↦ mul_nonneg ht.le (vacPart_nonneg hx0 H i₀ g), ?_⟩, ?_⟩
  · intro g h
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hxb : ∀ i, i ≠ i₀ → x i ≤ q ^ (1 / (N : ℝ)) := by
      intro i hi
      apply le_of_lt
      apply lt_of_pow_lt_pow_left₀ N (by positivity)
      rw [← Real.rpow_mul_natCast hq.le, one_div, inv_mul_cancel₀ hN'.ne', Real.rpow_one]
      exact he i hi
    have hv := vacPart_add_le (i₀ := i₀) hx0 hxb H g h
    rw [← Real.rpow_mul_natCast hq.le, show 1 / (N : ℝ) * h = (h : ℝ) / N by ring] at hv
    unfold V
    rw [mul_left_comm (q ^ ((h : ℝ) / N))]
    exact mul_le_mul_of_nonneg_left hv ht.le
  intro g g' r hr hr1
  set n := 2 * (w + 1) + g + g' with hn
  set s := w + 1 + g + g' with hs
  have hZ := hGpow n
  have hZsum := sum_pow_eq_one_add_rsum i₀ hxi₀ n
  have hZpos : 0 < ∑ i, x i ^ n := by
    rw [hZsum]
    linarith [rsum_nonneg hx0 i₀ n]
  -- the two-block trace and the one-block trace, in the frame
  have key : ∀ a b : ℕ, a + b = g + g' →
      (Bᵀ * G ^ a * B * G ^ b).trace / (G ^ n).trace -
          ((B * G ^ s).trace / (G ^ n).trace) ^ 2 =
        (lam0 ^ (2 * w))⁻¹ * cv x H a b s n := by
    intro a b hab
    have hT12 : (Bᵀ * G ^ a * B * G ^ b).trace =
        lam0 ^ (a + b + 2) * ∑ j, ∑ i, H i j * x i ^ a * (H i j * x j ^ b) := by
      have h1 := trace_listProd hUUt hUtU hlam0ne
        ([Bᵀ] ++ List.replicate a G ++ [B] ++ List.replicate b G)
      simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
        List.length_append, List.length_replicate, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.length_cons, List.length_nil, hD, hDpow, hHT] at h1
      rw [h1, trace_two_diag]
      have hexp : 0 + 1 + a + (0 + 1) + b = a + b + 2 := by omega
      rw [hexp]
      rfl
    have hT1 : (B * G ^ s).trace = lam0 ^ (s + 1) * ∑ i, H i i * x i ^ s := by
      have h1 := trace_listProd hUUt hUtU hlam0ne ([B] ++ List.replicate s G)
      simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
        List.length_append, List.length_replicate, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.length_cons, List.length_nil, hD, hDpow] at h1
      rw [h1, trace_one_diag]
      have hexp : 0 + 1 + s = s + 1 := by omega
      rw [hexp]
    have hw2 : lam0 ^ (2 * w) = lam0 ^ w * lam0 ^ w := by rw [two_mul, pow_add]
    have hpn : lam0 ^ n = lam0 ^ w * lam0 ^ w * lam0 ^ (a + b + 2) := by
      have hn2 : n = w + w + (a + b + 2) := by omega
      rw [hn2, pow_add, pow_add]
    have hps : lam0 ^ (s + 1) = lam0 ^ w * lam0 ^ (a + b + 2) := by
      have hs2 : s + 1 = w + (a + b + 2) := by omega
      rw [hs2, pow_add]
    have hlw' : lam0 ^ w ≠ 0 := pow_ne_zero w hlam0ne
    have hle : lam0 ^ (a + b + 2) ≠ 0 := pow_ne_zero _ hlam0ne
    have hZne : (∑ i, x i ^ n) ≠ 0 := hZpos.ne'
    rw [hT12, hT1, hZ, hpn, hps, hw2]
    exact frame_arith _ _ _ _ _ hlw' hle hZne
  have hr' : rsum x i₀ (g' + 1) ≤ r := by
    change (∑ i, x i ^ (g' + 1)) - 1 ≤ r at hr
    rw [sum_pow_eq_one_add_rsum i₀ hxi₀] at hr
    linarith only [hr]
  have hv := vacuum_error hx0 hx1 i₀ hxi₀ hWH g g' s n (by omega) (by omega) (hr'.trans hr1)
  rw [key g g' rfl]
  unfold V
  rw [← mul_sub, abs_mul, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left hv ht.le).trans ?_
  have e : (C * lam0 ^ w) ^ 2 = C ^ 2 * lam0 ^ (2 * w) := by
    rw [mul_pow, ← pow_mul, mul_comm w 2]
  rw [e]
  have hnz := pow_ne_zero (2 * w) hlam0ne
  calc
    _ = 7 * C ^ 2 * rsum x i₀ (g' + 1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)

end Frame

section Words

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
  {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (w : ℕ)

/-- Two reflected words have w+1 steps each. -/
def period (w g b : ℕ) := 2 * (w + 1) + g + b

local instance periodNZ (w g b : ℕ) : NeZero (period w g b) :=
  ⟨by unfold period; omega⟩

/-- Connected expectation of a finite linear combination of equal-width slab words
on the actual Wilson torus, with forward gap g and return gap b. -/
def covariance (β : ℝ) (Ms : Fin 3 → ℕ) [∀ u, NeZero (Ms u)]
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (w g b : ℕ) : ℝ :=
  pairE G R β (period w g b) Ms sl a g b -
    meanE G R β (period w g b) Ms sl a (w + 1 + g + b) ^ 2

def approx (β : ℝ) (Ms : Fin 3 → ℕ) [∀ u, NeZero (Ms u)]
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (w g b K : ℕ) : ℝ :=
  letI : DecidableEq (SliceMode Ms d K) := Classical.decEq _
  pairK G R β (period w g b) Ms sl a g b K -
    meanK G R β (period w g b) Ms sl a (w + 1 + g + b) K ^ 2

theorem approx_tendsto (hβ : 0 ≤ β) (hw : ∀ i, (sl i).1.length = w) (g b : ℕ) :
    Tendsto (approx G R β Ms sl a w g b) atTop (𝓝 (covariance G R β Ms sl a w g b)) := by
  let _inst : ∀ K, DecidableEq (SliceMode Ms d K) := fun _ ↦ Classical.decEq _
  unfold approx covariance
  apply Tendsto.sub
  · unfold pairK pairE
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (tendsto_word_expect G R hβ (period w g b) Ms (word := pairWord sl i j g b)
      ((pairWord_length sl hw i j g b).trans (by unfold period; omega))).const_mul (a i * a j)
  · apply Tendsto.pow
    unfold meanK meanE
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (tendsto_word_expect G R hβ (period w g b) Ms (word := meanWord sl i (w + 1 + g + b))
      ((meanWord_length sl hw i _).trans (by unfold period; omega))).const_mul (a i)

/-- One Gram cutoff and one spectrum, shared across every pair of time gaps.
This keeps the centering at the actual finite period. -/
theorem approx_vacuum (hβ : 0 ≤ β) (hw : ∀ i, (sl i).1.length = w) (K : ℕ)
    {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 0 < q)
    (i₀ : SliceMode Ms d K) (hi₀ : gramEig G Ms R β K i₀ = gramTopEig G Ms R β K)
    (he : ∀ i, i ≠ i₀ → (gramEig G Ms R β K i / gramTopEig G Ms R β K) ^ N < q) :
    ∃ V, Profile N q V ∧ ∀ g b : ℕ, ∀ r : ℝ, normTrace G Ms R β K (b + 1) - 1 ≤ r → r ≤ 1 →
      |approx G R β Ms sl a w g b K - V g| ≤
        7 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * r := by
  let _inst : DecidableEq (SliceMode Ms d K) := Classical.decEq _
  let Gm : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ := gramSlice G Ms R β (K := K)
  have hG : Gm.IsHermitian := gramSlice_isHermitian G Ms R β
  set U : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ := hG.eigenvectorUnitary.1 with hUdef
  have hspecH : Gm = U * Matrix.diagonal hG.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hG.spectral_theorem
  have hUUH : Uᴴ * U = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).1
  have hUUH' : U * Uᴴ = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).2
  have htr : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  rw [htr] at hspecH hUUH hUUH'
  set Bm : ι → Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
    fun i ↦ ((slabWord (sl i).1 (sl i).2).map (stepMat G Ms R β K)).prod with hBm
  set Rm : ι → Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
    fun i ↦ ((slabWord (reflSlab (sl i).1 (sl i).2).2 (reflSlab (sl i).1 (sl i).2).1).map
      (stepMat G Ms R β K)).prod with hRm
  have hRB : ∀ i, Rm i = (Bm i)ᵀ := fun i ↦
    slabWord_prod_reflSlab G Ms R β K (sl i).1 (sl i).2
  set B : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ := ∑ i, a i • Bm i with hBdef
  have hBT : Bᵀ = ∑ i, a i • Rm i := by
    rw [hBdef, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, hRB i]
  have hB : ∀ lam : ℝ, 0 ≤ lam →
      (∀ p : SliceMode Ms d K → ℝ, p ⬝ᵥ Gm *ᵥ p ≤ lam * (p ⬝ᵥ p)) →
      GBound Gm B ((∑ i, |a i| * slabC β d (sl i).1 (sl i).2) * lam ^ w) := by
    intro lam hlam0 hlam
    have hs := GBound_sum (Finset.univ : Finset ι) (G := Gm) a Bm
      (fun i ↦ slabC β d (sl i).1 (sl i).2 * lam ^ w) (fun i _ ↦ by
        have hi := slab_GBound G Ms R hβ K (sl i).1 (sl i).2 hlam0 hlam
        rwa [hw i] at hi)
    have e : (∑ i, |a i| * (slabC β d (sl i).1 (sl i).2 * lam ^ w)) =
        (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) * lam ^ w := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e] at hs
    exact hs
  have hmax : ∀ i, gramEig G Ms R β K i ≤ gramEig G Ms R β K i₀ := by
    rw [hi₀]
    exact gramEig_le_top G Ms R β K
  have hpos : 0 < gramEig G Ms R β K i₀ := by
    rw [hi₀]
    exact gramTopEig_pos G R hβ Ms K
  rw [← hi₀] at he
  obtain ⟨V, hv, herr⟩ := vacuum_frame (lam := gramEig G Ms R β K) hspecH hUUH hUUH'
    (gramEig_nonneg G Ms R β K) i₀ hmax hpos B w hB hN hq he
  refine ⟨V, hv, fun g b r hr hr1 ↦ ?_⟩
  let L := period w g b
  have hT : ∀ x y : ℕ, (Bᵀ * Gm ^ x * B * Gm ^ y).trace =
      ∑ i, ∑ j, a i * a j * (((pairWord sl i j x y).map (stepMat G Ms R β K)).prod).trace := by
    intro x y
    rw [hBT, hBdef, trace_comb_mul_comb a Rm Bm (Gm ^ x) (Gm ^ y)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    unfold pairWord
    rw [word_prod_split G Ms R β K]
  have hM : ∀ s : ℕ, (B * Gm ^ s).trace =
      ∑ i, a i * (((meanWord sl i s).map (stepMat G Ms R β K)).prod).trace := by
    intro s
    rw [hBdef, trace_comb_mul a Bm (Gm ^ s)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold meanWord
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, stepMat_zero]
  have hPdiv : ∀ x y : ℕ, pairK G R β L Ms sl a x y K =
      (Bᵀ * Gm ^ x * B * Gm ^ y).trace / (Gm ^ L).trace := by
    intro x y
    rw [hT x y, Finset.sum_div]
    unfold pairK
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
  have hMdiv : ∀ s : ℕ, meanK G R β L Ms sl a s K = (B * Gm ^ s).trace / (Gm ^ L).trace := by
    intro s
    rw [hM s, Finset.sum_div]
    unfold meanK
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
  unfold approx
  rw [hPdiv, hMdiv]
  rw [normTrace_eq_sum, ← hi₀] at hr
  exact herr g b r hr hr1

end Words

end

end Aperanton.CommonWilsonVacuum4D
