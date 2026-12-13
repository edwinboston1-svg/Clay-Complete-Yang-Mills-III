/-
  Aperanton/WeightedSliceTrace4D.lean -- THE TRACE FORMULA OF THE TRUNCATED MODEL WITH A WEIGHT ON THE
  DEGREE OF EVERY PLAQUETTE WITH A TIME SIDE: A POWER OF SUCH A PLAQUETTE VARIABLE IS A DIAGONAL
  MATRIX BETWEEN TWO SLICE MATRICES, ITS KERNEL IS BOUNDED AT EVERY TRUNCATION, AND THE TRUNCATION
  PASSES TO ITS LIMIT.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 38 (staked before this module, commit a5512468a2).  Seat iii-6f, 2026-11-17.

  `wPolyW ω g = Σ_{n ≤ K} ω n · (β sc g)^n / n!`, `sc = shiftedChar`.
    WT0 `gram_avg`, `insG_avg`: the abstract `gram`, `insG` of `WeightedGramBlocks` at the slice
        measure and the gauge-averaged features are the kernel's `gramSlice`, `insGram`.
    WT1 `wPolyW_mul_inv_eq_sum`: `wPolyW ω (w u⁻¹) = Σ_γ ω(deg γ) · (φ_γ w · φ_γ u)`.
    WT2 `wPolyW_descFactorial`: at `ω n = n.descFactorial m`, `m ≤ K`, it is
        `(β sc)^m · wPoly_{K − m}`; `wPolyW_descFactorial_of_lt`: `0` for `K < m`.
    WT3 `polyBoltzmannW`, `polyBoltzmannW_one`: the truncated weight with `wPolyW (ω t e)` on the
        plaquette with a time side over the link `e` in the layer `t`; at `ω = 1` the kernel's.
    WT4 `polyW_insertion_cycleSum`: with a gauge-invariant function on every slice,
        `∫ polyBoltzmannW ω · Π o_t = Σ_Γ Π_t ( insGram (o t) (Γ (t−1)) (Γ t) · layerW (ω t) (Γ t) )`.
    WT5 `polyW_insertion_trace`: the trace of the ordered product of
        `insGram (o t) · diagonal (layerW (ω t))`, read from any slice.
    WT6 `kerD_avg_dom`: `|wPolyW (ω e)| ≤ c e · wPoly` on every link gives
        `|kerD avg (layerW ω)| ≤ (Π c e) · kerD avg 1`: the hypothesis `hdom` of `SlabBound.cons`.
    WT7 `abs_wPolyW_descFactorial_le`: `|wPolyW (descFactorial · m)| ≤ (β (2d+1))^m · wPoly_K`.
    WT8 `tendsto_integral_polyBoltzmannW`: as `K → ∞` the weighted integral against a continuous
        function tends to `exp (card · β (d+1))` times Wilson's integral with the powers
        `(β sc)^m` of the plaquettes with a time side.

  WHAT THIS IS NOT.  It holds no reflection, no cluster bound and no cube field.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WeightedGramBlocks

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.WeightedSliceTrace4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks

noncomputable section

/-! ## Part 1. A weight on the degree, on one plaquette -/

section OnePlaquette

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The truncated weight with the weight `ω n` on its term of degree `n`. -/
def wPolyW {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (ω : ℕ → ℝ) (g : G) : ℝ :=
  ∑ n ∈ Finset.range (K + 1), ω n * ((β * shiftedChar G R g) ^ n / (n.factorial : ℝ))

lemma wPolyW_one_apply {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) :
    wPolyW G R β K (fun _ ↦ 1) g = wPoly G R β K g := by
  unfold wPolyW wPoly
  exact Finset.sum_congr rfl fun n _ ↦ one_mul _

lemma wPolyW_one {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    wPolyW G R β K (fun _ ↦ 1) = wPoly G R β K :=
  funext fun g ↦ wPolyW_one_apply G R β K g

lemma continuous_wPolyW {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (ω : ℕ → ℝ) :
    Continuous (wPolyW G R β K ω) := by
  unfold wPolyW shiftedChar
  exact continuous_finsetSum (Finset.range (K + 1)) fun n _ ↦
    continuous_const.mul
      (((continuous_const.mul (continuous_const.add (continuous_charPlaq G R))).pow n).div_const _)

lemma wPolyW_conj {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (ω : ℕ → ℝ) (h u : G) :
    wPolyW G R β K ω (h * u * h⁻¹) = wPolyW G R β K ω u := by
  unfold wPolyW shiftedChar
  rw [charPlaq_conj G R h u]

/-- The modes of one degree reproduce the term of that degree (the kernel's `hterm`, a statement
of its own). -/
lemma sum_polyModeFn_deg {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (w u : G)
    (n : Fin (K + 1)) :
    (∑ f : Fin n.1 → BaseMode d,
      polyModeFn G R β (⟨n, f⟩ : PolyMode d K) w * polyModeFn G R β (⟨n, f⟩ : PolyMode d K) u) =
      (β * shiftedChar G R (w * u⁻¹)) ^ n.1 / (n.1.factorial : ℝ) := by
  have hcoef_nn : 0 ≤ β ^ n.1 / (n.1.factorial : ℝ) :=
    div_nonneg (pow_nonneg hβ n.1) (Nat.cast_nonneg _)
  have hsq : Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) *
      Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) =
      β ^ n.1 / (n.1.factorial : ℝ) := Real.mul_self_sqrt hcoef_nn
  have hprod_rw : ∀ f : Fin n.1 → BaseMode d,
      polyModeFn G R β (⟨n, f⟩ : PolyMode d K) w * polyModeFn G R β (⟨n, f⟩ : PolyMode d K) u =
      (β ^ n.1 / (n.1.factorial : ℝ)) *
        ∏ r : Fin n.1, (baseModeFn G R (f r) w * baseModeFn G R (f r) u) := by
    intro f
    unfold polyModeFn
    dsimp only
    calc (Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) * ∏ r : Fin n.1, baseModeFn G R (f r) w) *
          (Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) * ∏ r : Fin n.1, baseModeFn G R (f r) u)
        = (Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) *
            Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ))) *
          ((∏ r : Fin n.1, baseModeFn G R (f r) w) *
            (∏ r : Fin n.1, baseModeFn G R (f r) u)) := by ring
      _ = (β ^ n.1 / (n.1.factorial : ℝ)) *
          ∏ r : Fin n.1, (baseModeFn G R (f r) w * baseModeFn G R (f r) u) := by
          rw [hsq, Finset.prod_mul_distrib]
  simp_rw [hprod_rw, ← Finset.mul_sum]
  have hfub : (∑ f : Fin n.1 → BaseMode d,
      ∏ r : Fin n.1, (baseModeFn G R (f r) w * baseModeFn G R (f r) u)) =
      (shiftedChar G R (w * u⁻¹)) ^ n.1 := by
    rw [← Fintype.prod_sum (f := fun (_ : Fin n.1) (α : BaseMode d) ↦
      baseModeFn G R α w * baseModeFn G R α u)]
    simp_rw [← shiftedChar_mul_inv_eq_sum G R w u]
    simp
  rw [hfub, mul_pow]
  ring

/-- **WT1.** A weight on the degree of a mode is the same weight on the terms of the truncated
weight. -/
theorem wPolyW_mul_inv_eq_sum {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (ω : ℕ → ℝ) (w u : G) :
    wPolyW G R β K ω (w * u⁻¹) =
      ∑ γ : PolyMode d K, ω γ.deg.1 * (polyModeFn G R β γ w * polyModeFn G R β γ u) := by
  calc wPolyW G R β K ω (w * u⁻¹)
      = ∑ n : Fin (K + 1),
          ω n.1 * ((β * shiftedChar G R (w * u⁻¹)) ^ n.1 / (n.1.factorial : ℝ)) := by
        unfold wPolyW
        exact (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          ω k * ((β * shiftedChar G R (w * u⁻¹)) ^ k / (k.factorial : ℝ))) (K + 1)).symm
    _ = ∑ n : Fin (K + 1), ∑ f : Fin n.1 → BaseMode d,
          ω n.1 * (polyModeFn G R β (⟨n, f⟩ : PolyMode d K) w *
            polyModeFn G R β (⟨n, f⟩ : PolyMode d K) u) :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [← Finset.mul_sum, sum_polyModeFn_deg G R hβ w u n]
    _ = ∑ γ : PolyMode d K, ω γ.deg.1 * (polyModeFn G R β γ w * polyModeFn G R β γ u) := by
        rw [← (polyModeEquivSigma d K).symm.sum_comp, Fintype.sum_sigma]
        rfl

/-- **WT2.** The descending factorial of the degree is a power of the plaquette variable against
the truncated weight of lower degree. -/
theorem wPolyW_descFactorial {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {K m : ℕ} (hm : m ≤ K)
    (g : G) :
    wPolyW G R β K (fun n ↦ (n.descFactorial m : ℝ)) g =
      (β * shiftedChar G R g) ^ m * wPoly G R β (K - m) g := by
  unfold wPolyW wPoly
  set x : ℝ := β * shiftedChar G R g with hx
  show (∑ n ∈ Finset.range (K + 1), (n.descFactorial m : ℝ) * (x ^ n / (n.factorial : ℝ))) =
    x ^ m * ∑ n ∈ Finset.range (K - m + 1), x ^ n / (n.factorial : ℝ)
  have hK : K + 1 = m + (K - m + 1) := by omega
  have h0 : (∑ n ∈ Finset.range m, (n.descFactorial m : ℝ) * (x ^ n / (n.factorial : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul]
  rw [hK, Finset.sum_range_add, h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hD : ((m + j).descFactorial m : ℝ) * (j.factorial : ℝ) = ((m + j).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right m j)
    rw [Nat.add_sub_cancel_left] at h
    rw [mul_comm]
    exact_mod_cast h
  have hmj : ((m + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hDne : ((m + j).descFactorial m : ℝ) ≠ 0 := by
    intro h0'
    rw [h0', zero_mul] at hD
    exact hmj hD.symm
  rw [← hD, pow_add, mul_div_assoc', mul_div_mul_left _ _ hDne, mul_div_assoc]

/-- A power above the truncation gives the zero weight. -/
theorem wPolyW_descFactorial_of_lt {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {K m : ℕ}
    (hm : K < m) (g : G) :
    wPolyW G R β K (fun n ↦ (n.descFactorial m : ℝ)) g = 0 := by
  unfold wPolyW
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn' : n < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hm
  show (n.descFactorial m : ℝ) * _ = 0
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hn', Nat.cast_zero, zero_mul]

/-- **WT7.** The weight of a descending factorial is bounded by the plain truncated weight, with
a constant that does not depend on the truncation. -/
theorem abs_wPolyW_descFactorial_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (K m : ℕ) (g : G) :
    |wPolyW G R β K (fun n ↦ (n.descFactorial m : ℝ)) g| ≤
      (β * (2 * (d : ℝ) + 1)) ^ m * wPoly G R β K g := by
  obtain ⟨hlow, hhigh⟩ := shiftedChar_bounds G R g
  have hx0 : 0 ≤ β * shiftedChar G R g := mul_nonneg hβ (by linarith)
  have hxh : β * shiftedChar G R g ≤ β * (2 * (d : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hhigh hβ
  have hw1 : 1 ≤ wPoly G R β K g := (wPoly_bounds G R hβ K g).1
  have hpow0 : 0 ≤ (β * (2 * (d : ℝ) + 1)) ^ m := pow_nonneg (le_trans hx0 hxh) m
  rcases le_or_gt m K with hm | hm
  · rw [wPolyW_descFactorial G R β hm g]
    have hsub : wPoly G R β (K - m) g ≤ wPoly G R β K g := by
      unfold wPoly
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
        div_nonneg (pow_nonneg hx0 n) (Nat.cast_nonneg _)
      intro n hn
      rw [Finset.mem_range] at hn ⊢
      omega
    have hw0 : 0 ≤ wPoly G R β (K - m) g :=
      le_trans zero_le_one (wPoly_bounds G R hβ (K - m) g).1
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx0 m) hw0)]
    exact mul_le_mul (pow_le_pow_left₀ hx0 hxh m) hsub hw0 hpow0
  · rw [wPolyW_descFactorial_of_lt G R β hm g, abs_zero]
    exact mul_nonneg hpow0 (le_trans zero_le_one hw1)

/-- The product of the exact weights over the plaquettes is Wilson's weight times a constant. -/
lemma prod_exp_shiftedChar {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (U : Link4D N → G) :
    (∏ p : Plaquette4D N, Real.exp (β * shiftedChar G R (plaquetteHolonomy4D U p))) =
      Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
        wilsonBoltzmann4D (charPlaq G R) β U := by
  rw [← Real.exp_sum]
  unfold wilsonBoltzmann4D wilsonAction4D shiftedChar
  rw [← Real.exp_add]
  congr 1
  have hlin : (∑ p : Plaquette4D N, β * ((d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy4D U p))) =
      (∑ _p : Plaquette4D N, β * ((d : ℝ) + 1)) +
        β * ∑ p : Plaquette4D N, charPlaq G R (plaquetteHolonomy4D U p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hlin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end OnePlaquette

/-- The weight of a layer on a slice mode: the product over the links of the weights of the
degrees. -/
def layerW {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (ω : Link3D Ms → ℕ → ℝ)
    (Γ : SliceMode Ms d K) : ℝ :=
  ∏ e : Link3D Ms, ω e (Γ e).deg.1

lemma layerW_one {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (Γ : SliceMode Ms d K) :
    layerW (fun _ _ ↦ (1 : ℝ)) Γ = 1 := by
  unfold layerW
  exact Finset.prod_const_one

/-! ## Part 2. The weighted model on the lattice -/

section Lattice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **WT0.** The abstract Gram matrix at the slice measure and the gauge-averaged features is the
kernel's. -/
theorem gram_avg (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) :
    gram (sliceHaar3D G Ms) (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) =
      gramSlice G Ms R β := rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- **WT0.** The abstract insertion matrix is the kernel's. -/
theorem insG_avg (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (o : (Link3D Ms → G) → ℝ) :
    insG (sliceHaar3D G Ms) (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) o =
      insGram G Ms R β o := rfl

/-- **WT3.** The truncated weight with a weight on the degree of every plaquette with a time
side. -/
def polyBoltzmannW {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (ω : ZMod L → Link3D Ms → ℕ → ℝ)
    (U : Link4D (cons4 L Ms) → G) : ℝ :=
  (∏ te : ZMod L × Link3D Ms,
      wPolyW G R β K (ω te.1 te.2)
        (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) *
    ∏ tq : ZMod L × Plaquette3D Ms,
      wPoly G R β K (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inr tq)))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **WT3 / K-1.** With the weight `1` on every degree, the kernel's truncated weight. -/
theorem polyBoltzmannW_one {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (U : Link4D (cons4 L Ms) → G) :
    polyBoltzmannW G R β K (fun _ _ _ ↦ (1 : ℝ)) U = polyBoltzmann4D G R β K U := by
  unfold polyBoltzmannW polyBoltzmann4D
  rw [← (plaqSplitEquiv L Ms).prod_comp, Fintype.prod_sum_type]
  simp only [wPolyW_one_apply]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_polyBoltzmannW {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (ω : ZMod L → Link3D Ms → ℕ → ℝ) :
    Continuous (polyBoltzmannW G R β K ω) := by
  have hhol : ∀ p : Plaquette4D (cons4 L Ms),
      Continuous (fun U : Link4D (cons4 L Ms) → G ↦ plaquetteHolonomy4D U p) := fun p ↦
    (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  unfold polyBoltzmannW
  exact (continuous_finsetProd _ fun te _ ↦ (continuous_wPolyW G R β K _).comp (hhol _)).mul
    (continuous_finsetProd _ fun tq _ ↦ (continuous_wPoly G R β K).comp (hhol _))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The sum over the modes of a layer with a weight: the two half weights of space and the
weighted truncated weights of the links. -/
lemma sum_layerW_raw {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (ω : Link3D Ms → ℕ → ℝ) (V V' : Link3D Ms → G) :
    (∑ Γ : SliceMode Ms d K,
      layerW ω Γ * (rawSliceFeat G R β Γ V * rawSliceFeat G R β Γ V')) =
      (halfSpat3D G R β K V * halfSpat3D G R β K V') *
        ∏ e : Link3D Ms, wPolyW G R β K (ω e) (V e * (V' e)⁻¹) := by
  classical
  simp_rw [wPolyW_mul_inv_eq_sum G R hβ]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  unfold rawSliceFeat layerW
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- The weighted truncated weight in the slice variables. -/
lemma polyBoltzmannW_sliceSplit {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (ω : ZMod L → Link3D Ms → ℕ → ℝ)
    (T : ZMod L → Site3D Ms → G) (S : ZMod L → Link3D Ms → G) :
    polyBoltzmannW G R β K ω (sliceSplit G L Ms (T, S)) =
      ∏ t : ZMod L,
        (∑ Γ : SliceMode Ms d K,
          layerW (ω t) Γ * (rawSliceFeat G R β Γ (S (t + 1)) *
            rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t)))) := by
  have htemp : ∀ t : ZMod L,
      (∏ e : Link3D Ms,
        wPolyW G R β K (ω t e) (plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
          (plaqSplitEquiv L Ms (Sum.inl (t, e))))) =
      ∏ e : Link3D Ms,
        wPolyW G R β K (ω t e) (S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
    intro t
    refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inl]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
      sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
    have hgrp : T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ =
        (T t x) * (S (t + 1) (x, a) * (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
      dsimp [gauge3D]
      group
    rw [hgrp, wPolyW_conj]
  have hspat : ∀ t : ZMod L,
      (∏ p3 : Plaquette3D Ms,
        wPoly G R β K (plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
          (plaqSplitEquiv L Ms (Sum.inr (t, p3))))) =
      halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t) := by
    intro t
    rw [halfSpat3D_sq G R hβ K (S t)]
    unfold spatWeight3D
    refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inr]
    dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
  have hhalf : (∏ t : ZMod L, (halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t))) =
      ∏ t : ZMod L, (halfSpat3D G R β K (S (t + 1)) *
        halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · exact (Equiv.prod_comp (Equiv.addRight (1 : ZMod L))
        (fun t ↦ halfSpat3D G R β K (S t))).symm
    · exact Finset.prod_congr rfl fun t _ ↦ (halfSpat3D_gauge3D G R β K (T t)⁻¹ (S t)).symm
  calc polyBoltzmannW G R β K ω (sliceSplit G L Ms (T, S))
      = (∏ t : ZMod L, ∏ e : Link3D Ms,
          wPolyW G R β K (ω t e) (S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹)) *
        ∏ t : ZMod L, (halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t)) := by
        unfold polyBoltzmannW
        rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
        congr 1
        · exact Finset.prod_congr rfl fun t _ ↦ htemp t
        · exact Finset.prod_congr rfl fun t _ ↦ hspat t
    _ = ∏ t : ZMod L,
          ((halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t))) *
            ∏ e : Link3D Ms,
              wPolyW G R β K (ω t e) (S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹)) := by
        rw [hhalf, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ mul_comm _ _
    _ = ∏ t : ZMod L,
          (∑ Γ : SliceMode Ms d K,
            layerW (ω t) Γ * (rawSliceFeat G R β Γ (S (t + 1)) *
              rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t)))) :=
        Finset.prod_congr rfl fun t _ ↦
          (sum_layerW_raw G R hβ (ω t) (S (t + 1)) (gauge3D (T t)⁻¹ (S t))).symm

/-- The integral of the weighted truncated weight over the links of time. -/
lemma integral_timelike_polyBoltzmannW {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (ω : ZMod L → Link3D Ms → ℕ → ℝ) (S : ZMod L → Link3D Ms → G) :
    (∫ T : ZMod L → Site3D Ms → G, polyBoltzmannW G R β K ω (sliceSplit G L Ms (T, S))
      ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms)) =
    ∑ Γ : ZMod L → SliceMode Ms d K,
      ∏ t : ZMod L, (layerW (ω t) (Γ t) *
        (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t))) := by
  classical
  simp_rw [polyBoltzmannW_sliceSplit G R hβ L Ms ω _ S]
  have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D Ms → G ↦
      ∑ Γ : SliceMode Ms d K, layerW (ω t) Γ *
        (rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))) :=
    fun t ↦ continuous_finsetSum _ fun Γ _ ↦
      continuous_const.mul (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const))))
  rw [integral_fintype_pi_prod (siteHaar3D G Ms) _ hcont_fac]
  have hslice_int : ∀ t : ZMod L,
      (∫ g : Site3D Ms → G,
        (∑ Γ : SliceMode Ms d K, layerW (ω t) Γ *
          (rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))))
        ∂(siteHaar3D G Ms)) =
      ∑ Γ : SliceMode Ms d K, layerW (ω t) Γ *
        (rawSliceFeat G R β Γ (S (t + 1)) * avgSliceFeat G R β Γ (S t)) := by
    intro t
    have hint_g : ∀ Γ : SliceMode Ms d K,
        Integrable (fun g : Site3D Ms → G ↦ layerW (ω t) Γ *
          (rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))))
          (siteHaar3D G Ms) := fun Γ ↦
      (continuous_const.mul (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp
          (continuous_inv.prodMk continuous_const))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    congr 2
    let meInv : (Site3D Ms → G) ≃ᵐ (Site3D Ms → G) :=
      (Homeomorph.inv (Site3D Ms → G)).toMeasurableEquiv
    have hmpInv := measurePreserving_siteHaar3D_inv G (M := Ms)
    have hmap_eq : Measure.map meInv (siteHaar3D G Ms) = siteHaar3D G Ms := hmpInv.map_eq
    unfold avgSliceFeat
    conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
    rfl
  simp_rw [hslice_int]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  have hreidx : (∏ t : ZMod L, rawSliceFeat G R β (Γ t) (S (t + 1))) =
      ∏ t : ZMod L, rawSliceFeat G R β (Γ (t - 1)) (S t) := by
    rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
  simp only [Finset.prod_mul_distrib]
  rw [hreidx]

/-- **WT4. THE TRACE FORMULA WITH A WEIGHT ON THE DEGREE OF EVERY PLAQUETTE WITH A TIME SIDE,
CYCLE-SUM FORM.** -/
theorem polyW_insertion_cycleSum {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (ω : ZMod L → Link3D Ms → ℕ → ℝ)
    (o : ZMod L → (Link3D Ms → G) → ℝ) (ho : ∀ t, Continuous (o t))
    (hog : ∀ (t : ZMod L) (g : Site3D Ms → G) (V : Link3D Ms → G), o t (gauge3D g V) = o t V) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmannW G R β K ω U * ∏ t : ZMod L, o t (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      ∑ Γ : ZMod L → SliceMode Ms d K,
        ∏ t : ZMod L, (insGram G Ms R β (o t) (Γ (t - 1)) (Γ t) * layerW (ω t) (Γ t)) := by
  classical
  let μT : Measure (ZMod L → Site3D Ms → G) := Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms
  let μS : Measure (ZMod L → Link3D Ms → G) := Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms
  have : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  have : IsProbabilityMeasure μS := by dsimp [μS]; infer_instance
  let F : (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G) → ℝ := fun p ↦
    polyBoltzmannW G R β K ω (sliceSplit G L Ms p) * ∏ t : ZMod L, o t (p.2 t)
  have hmp := measurePreserving_sliceSplit G L Ms
  have e0 : (∫ U : Link4D (cons4 L Ms) → G,
      polyBoltzmannW G R β K ω U * ∏ t : ZMod L, o t (sliceAt t U)
      ∂(linkHaar4D G (cons4 L Ms))) = ∫ p, F p ∂(μT.prod μS) := by
    rw [← hmp.map_eq, (sliceSplit G L Ms).measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    show polyBoltzmannW G R β K ω (sliceSplit G L Ms p) *
        ∏ t : ZMod L, o t (sliceAt t (sliceSplit G L Ms p)) =
      polyBoltzmannW G R β K ω (sliceSplit G L Ms p) * ∏ t : ZMod L, o t (p.2 t)
    simp only [sliceAt_sliceSplit]
  have hFcont : Continuous F :=
    ((continuous_polyBoltzmannW G R β K ω).comp (continuous_sliceSplit G L Ms)).mul
      (continuous_finsetProd _ fun t _ ↦
        (ho t).comp ((continuous_apply t).comp continuous_snd))
  have hFint : Integrable F (μT.prod μS) :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ p, F p ∂(μT.prod μS) = ∫ S, ∫ T, F (T, S) ∂μT ∂μS :=
    MeasureTheory.integral_prod_symm F hFint
  have e2 : (fun S : ZMod L → Link3D Ms → G ↦ ∫ T, F (T, S) ∂μT) =
      fun S ↦ ∑ Γ : ZMod L → SliceMode Ms d K,
        ∏ t : ZMod L, (layerW (ω t) (Γ t) *
          (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)) *
          o t (S t)) := by
    funext S
    show (∫ T : ZMod L → Site3D Ms → G,
        polyBoltzmannW G R β K ω (sliceSplit G L Ms (T, S)) * ∏ t : ZMod L, o t (S t) ∂μT) = _
    rw [MeasureTheory.integral_mul_const, integral_timelike_polyBoltzmannW G R hβ L Ms ω S,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [e0, e1, e2]
  have hint_S : ∀ Γ : ZMod L → SliceMode Ms d K,
      Integrable (fun S : ZMod L → Link3D Ms → G ↦
        ∏ t : ZMod L, (layerW (ω t) (Γ t) *
          (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)) *
          o t (S t))) μS := fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦
      ((continuous_const.mul
        (((continuous_rawSliceFeat G R β (Γ (t - 1))).comp (continuous_apply t)).mul
          ((continuous_avgSliceFeat G R β (Γ t)).comp (continuous_apply t)))).mul
        ((ho t).comp (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S Γ)]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [integral_fintype_pi_prod (sliceHaar3D G Ms)
    (fun t V ↦ layerW (ω t) (Γ t) *
      (rawSliceFeat G R β (Γ (t - 1)) V * avgSliceFeat G R β (Γ t) V) * o t V)
    (fun t ↦ (continuous_const.mul ((continuous_rawSliceFeat G R β (Γ (t - 1))).mul
      (continuous_avgSliceFeat G R β (Γ t)))).mul (ho t))]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hfun : (fun V : Link3D Ms → G ↦ layerW (ω t) (Γ t) *
      (rawSliceFeat G R β (Γ (t - 1)) V * avgSliceFeat G R β (Γ t) V) * o t V) =
      fun V ↦ layerW (ω t) (Γ t) *
        (rawSliceFeat G R β (Γ (t - 1)) V * avgSliceFeat G R β (Γ t) V * o t V) := by
    funext V
    ring
  rw [hfun, integral_const_mul,
    integral_raw_mul_avg_mul_ins G Ms R β (Γ (t - 1)) (Γ t) (ho t) (hog t), mul_comm]

/-- **WT5. THE TRACE FORMULA WITH DEGREE WEIGHTS**: the trace of the ordered product of the
matrices `insGram (o t) · diagonal (layerW (ω t))`, read along the time circle from any slice. -/
theorem polyW_insertion_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (ω : ZMod L → Link3D Ms → ℕ → ℝ)
    (o : ZMod L → (Link3D Ms → G) → ℝ) (ho : ∀ t, Continuous (o t))
    (hog : ∀ (t : ZMod L) (g : Site3D Ms → G) (V : Link3D Ms → G),
      o t (gauge3D g V) = o t V) (p : ZMod L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmannW G R β K ω U * ∏ t : ZMod L, o t (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      (chainProd (fun k : ℕ ↦ insGram G Ms R β (K := K) (o (p + (k : ZMod L))) *
        Matrix.diagonal (layerW (ω (p + (k : ZMod L))))) L).trace := by
  rw [polyW_insertion_cycleSum G R hβ L Ms ω o ho hog]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have h1 := cycleSum_eq_trace_chainProd
    (fun t : ZMod (m + 1) ↦ insGram G Ms R β (K := K) (o (p + t)) *
      Matrix.diagonal (layerW (ω (p + t))))
  have h2 := cycleSum_shift (fun t : ZMod (m + 1) ↦ insGram G Ms R β (K := K) (o t) *
    Matrix.diagonal (layerW (ω t))) p
  refine Eq.trans ?_ h1
  refine Eq.trans ?_ h2
  let e : (ZMod (m + 1) → SliceMode Ms d K) ≃ (ZMod (m + 1) → SliceMode Ms d K) :=
    { toFun := fun Γ t ↦ Γ (t - 1)
      invFun := fun f t ↦ f (t + 1)
      left_inv := fun Γ ↦ by funext t; simp
      right_inv := fun f ↦ by funext t; simp }
  refine Fintype.sum_equiv e _ _ fun Γ ↦ ?_
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  show insGram G Ms R β (o t) (Γ (t - 1)) (Γ t) * layerW (ω t) (Γ t) =
    (insGram G Ms R β (K := K) (o t) * Matrix.diagonal (layerW (ω t)) :
      Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ) (Γ (t - 1)) (Γ (t + 1 - 1))
  rw [add_sub_cancel_right, Matrix.mul_diagonal]

/-! ## Part 3. The kernel of a layer weight is dominated by the kernel of the weight one -/

omit [T2Space G] in
/-- The kernel of a diagonal weight on the gauge-averaged features, as an integral over two gauge
transformations. -/
lemma kerD_avg_eq_integral {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (D : SliceMode Ms d K → ℝ) (S S' : Link3D Ms → G) :
    kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) D S S' =
      ∫ p : (Site3D Ms → G) × (Site3D Ms → G),
        ∑ Λ : SliceMode Ms d K, D Λ *
          (rawSliceFeat G R β Λ (gauge3D p.1 S) * rawSliceFeat G R β Λ (gauge3D p.2 S'))
        ∂((siteHaar3D G Ms).prod (siteHaar3D G Ms)) := by
  have hcont : ∀ Λ : SliceMode Ms d K,
      Continuous (fun p : (Site3D Ms → G) × (Site3D Ms → G) ↦
        D Λ * (rawSliceFeat G R β Λ (gauge3D p.1 S) *
          rawSliceFeat G R β Λ (gauge3D p.2 S'))) := fun Λ ↦
    continuous_const.mul
      (((continuous_rawSliceFeat G R β Λ).comp
          ((continuous_gauge3D_pair G).comp (continuous_fst.prodMk continuous_const))).mul
        ((continuous_rawSliceFeat G R β Λ).comp
          ((continuous_gauge3D_pair G).comp (continuous_snd.prodMk continuous_const))))
  rw [MeasureTheory.integral_finsetSum Finset.univ fun Λ _ ↦
    (hcont Λ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  unfold kerD
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [integral_const_mul,
    MeasureTheory.integral_prod_mul
      (fun g : Site3D Ms → G ↦ rawSliceFeat G R β Λ (gauge3D g S))
      (fun g : Site3D Ms → G ↦ rawSliceFeat G R β Λ (gauge3D g S'))]
  show D Λ * avgSliceFeat G R β Λ S * avgSliceFeat G R β Λ S' = _
  unfold avgSliceFeat
  ring

omit [T2Space G] in
/-- **WT6. THE KERNEL OF A LAYER WEIGHT IS DOMINATED BY THE KERNEL OF THE WEIGHT ONE**, with the
product of the constants of the links: the hypothesis `hdom` of `SlabBound.cons`. -/
theorem kerD_avg_dom {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (ω : Link3D Ms → ℕ → ℝ) (c : Link3D Ms → ℝ)
    (hω : ∀ (e : Link3D Ms) (g : G), |wPolyW G R β K (ω e) g| ≤ c e * wPoly G R β K g)
    (S S' : Link3D Ms → G) :
    |kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (layerW ω) S S'| ≤
      (∏ e : Link3D Ms, c e) *
        kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (fun _ ↦ 1) S S' := by
  have hg1 : Continuous (fun p : (Site3D Ms → G) × (Site3D Ms → G) ↦ gauge3D p.1 S) :=
    (continuous_gauge3D_pair G).comp (continuous_fst.prodMk continuous_const)
  have hg2 : Continuous (fun p : (Site3D Ms → G) × (Site3D Ms → G) ↦ gauge3D p.2 S') :=
    (continuous_gauge3D_pair G).comp (continuous_snd.prodMk continuous_const)
  have hcontF : ∀ η : Link3D Ms → ℕ → ℝ,
      Continuous (fun p : (Site3D Ms → G) × (Site3D Ms → G) ↦
        (halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S')) *
          ∏ e : Link3D Ms,
            wPolyW G R β K (η e) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹)) := fun η ↦
    (((continuous_halfSpat3D G R β K).comp hg1).mul
        ((continuous_halfSpat3D G R β K).comp hg2)).mul
      (continuous_finsetProd _ fun e _ ↦ (continuous_wPolyW G R β K (η e)).comp
        (((continuous_apply e).comp hg1).mul ((continuous_apply e).comp hg2).inv))
  have hker : ∀ η : Link3D Ms → ℕ → ℝ,
      kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (layerW η) S S' =
        ∫ p : (Site3D Ms → G) × (Site3D Ms → G),
          (halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S')) *
            ∏ e : Link3D Ms, wPolyW G R β K (η e) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹)
          ∂((siteHaar3D G Ms).prod (siteHaar3D G Ms)) := by
    intro η
    rw [kerD_avg_eq_integral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      sum_layerW_raw G R hβ η (gauge3D p.1 S) (gauge3D p.2 S'))
  have hD1 : (fun _ : SliceMode Ms d K ↦ (1 : ℝ)) = layerW (fun _ _ ↦ (1 : ℝ)) :=
    funext fun Γ ↦ (layerW_one Γ).symm
  have h1 : kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (fun _ ↦ 1) S S' =
      kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (layerW (fun _ _ ↦ (1 : ℝ))) S S' :=
    congrArg (fun D ↦ kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) D S S') hD1
  rw [h1, hker ω, hker (fun _ _ ↦ (1 : ℝ)), ← integral_const_mul]
  refine le_trans abs_integral_le_integral_abs ?_
  refine integral_mono
    ((hcontF ω).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hcontF (fun _ _ ↦ (1 : ℝ))).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun p ↦ ?_
  have hh : 0 ≤ halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S') :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  show |halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S') *
      ∏ e : Link3D Ms, wPolyW G R β K (ω e) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹)| ≤
    (∏ e : Link3D Ms, c e) *
      (halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S') *
        ∏ e : Link3D Ms,
          wPolyW G R β K (fun _ ↦ 1) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹))
  rw [abs_mul, abs_of_nonneg hh, Finset.abs_prod]
  calc halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S') *
        ∏ e : Link3D Ms, |wPolyW G R β K (ω e) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹)|
      ≤ halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S') *
        ∏ e : Link3D Ms,
          (c e * wPolyW G R β K (fun _ ↦ 1) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (prod_le_prod_real Finset.univ _ _ (fun e _ ↦ abs_nonneg _) fun e _ ↦ by
            rw [wPolyW_one_apply]
            exact hω e _) hh
    _ = (∏ e : Link3D Ms, c e) *
        (halfSpat3D G R β K (gauge3D p.1 S) * halfSpat3D G R β K (gauge3D p.2 S') *
          ∏ e : Link3D Ms,
            wPolyW G R β K (fun _ ↦ 1) (gauge3D p.1 S e * (gauge3D p.2 S' e)⁻¹)) := by
        rw [Finset.prod_mul_distrib]
        ring

/-! ## Part 4. The truncation passes to its limit -/

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A bound of the weighted truncated weight of descending factorials that does not depend on the
truncation. -/
lemma abs_polyBoltzmannW_descFactorial_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ZMod L → Link3D Ms → ℕ)
    (K : ℕ) (U : Link4D (cons4 L Ms) → G) :
    |polyBoltzmannW G R β K (fun t e n ↦ (n.descFactorial (m t e) : ℝ)) U| ≤
      (∏ te : ZMod L × Link3D Ms,
          (β * (2 * (d : ℝ) + 1)) ^ (m te.1 te.2) * Real.exp (β * (2 * (d : ℝ) + 1))) *
        ∏ _tq : ZMod L × Plaquette3D Ms, Real.exp (β * (2 * (d : ℝ) + 1)) := by
  have hb0 : 0 ≤ β * (2 * (d : ℝ) + 1) := mul_nonneg hβ (by positivity)
  unfold polyBoltzmannW
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.prod_nonneg fun te _ ↦ mul_nonneg (pow_nonneg hb0 _) (Real.exp_pos _).le)
  · refine prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun te _ ↦ ?_
    refine le_trans (abs_wPolyW_descFactorial_le G R hβ K (m te.1 te.2) _) ?_
    exact mul_le_mul_of_nonneg_left (wPoly_bounds G R hβ K _).2 (pow_nonneg hb0 _)
  · refine prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun tq _ ↦ ?_
    rw [abs_of_nonneg (le_trans zero_le_one (wPoly_bounds G R hβ K _).1)]
    exact (wPoly_bounds G R hβ K _).2

omit [T2Space G] in
/-- **WT8. THE TRUNCATION PASSES TO ITS LIMIT**: the integral of the weighted truncated weight of
descending factorials against a continuous function tends to Wilson's integral with the powers of
the plaquettes with a time side, times the constant of the shift. -/
theorem tendsto_integral_polyBoltzmannW {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ZMod L → Link3D Ms → ℕ)
    {O : (Link4D (cons4 L Ms) → G) → ℝ} (hO : Continuous O) :
    Tendsto (fun K : ℕ ↦ ∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmannW G R β K (fun t e n ↦ (n.descFactorial (m t e) : ℝ)) U * O U
        ∂(linkHaar4D G (cons4 L Ms))) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
        ∫ U : Link4D (cons4 L Ms) → G,
          wilsonBoltzmann4D (charPlaq G R) β U *
            (∏ te : ZMod L × Link3D Ms,
              (β * shiftedChar G R
                (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) ^ (m te.1 te.2)) *
            O U ∂(linkHaar4D G (cons4 L Ms)))) := by
  classical
  obtain ⟨BO, hBO⟩ := isCompact_univ.exists_bound_of_continuousOn hO.continuousOn
  have hmeas : ∀ K : ℕ, AEStronglyMeasurable (fun U : Link4D (cons4 L Ms) → G ↦
      polyBoltzmannW G R β K (fun t e n ↦ (n.descFactorial (m t e) : ℝ)) U * O U)
      (linkHaar4D G (cons4 L Ms)) := fun K ↦
    ((continuous_polyBoltzmannW G R β K _).mul hO).aestronglyMeasurable
  have hbound : ∀ K : ℕ, ∀ᵐ U ∂(linkHaar4D G (cons4 L Ms)),
      ‖polyBoltzmannW G R β K (fun t e n ↦ (n.descFactorial (m t e) : ℝ)) U * O U‖ ≤
        ((∏ te : ZMod L × Link3D Ms,
          (β * (2 * (d : ℝ) + 1)) ^ (m te.1 te.2) * Real.exp (β * (2 * (d : ℝ) + 1))) *
        ∏ _tq : ZMod L × Plaquette3D Ms, Real.exp (β * (2 * (d : ℝ) + 1))) * BO := by
    intro K
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hP := abs_polyBoltzmannW_descFactorial_le G R hβ L Ms m K U
    have hO' : ‖O U‖ ≤ BO := hBO U (Set.mem_univ U)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hP hO' (norm_nonneg _) (le_trans (abs_nonneg _) hP)
  have hlim : ∀ᵐ U ∂(linkHaar4D G (cons4 L Ms)), Tendsto (fun K : ℕ ↦
      polyBoltzmannW G R β K (fun t e n ↦ (n.descFactorial (m t e) : ℝ)) U * O U) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
        (wilsonBoltzmann4D (charPlaq G R) β U *
          (∏ te : ZMod L × Link3D Ms,
            (β * shiftedChar G R
              (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) ^ (m te.1 te.2)) *
          O U))) := by
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hone : ∀ (j : ℕ) (g : G), Tendsto (fun K : ℕ ↦
        wPolyW G R β K (fun n ↦ (n.descFactorial j : ℝ)) g) atTop
        (𝓝 ((β * shiftedChar G R g) ^ j * Real.exp (β * shiftedChar G R g))) := by
      intro j g
      have h1 : Tendsto (fun K : ℕ ↦ (β * shiftedChar G R g) ^ j * wPoly G R β (K - j) g) atTop
          (𝓝 ((β * shiftedChar G R g) ^ j * Real.exp (β * shiftedChar G R g))) :=
        ((tendsto_wPoly G R β g).comp (tendsto_sub_atTop_nat j)).const_mul _
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop j] with K hK
      exact (wPolyW_descFactorial G R β hK g).symm
    have hA := tendsto_finsetProd (Finset.univ : Finset (ZMod L × Link3D Ms))
      (fun te _ ↦ hone (m te.1 te.2)
        (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te))))
    have hB := tendsto_finsetProd (Finset.univ : Finset (ZMod L × Plaquette3D Ms))
      (fun tq _ ↦ tendsto_wPoly G R β
        (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inr tq))))
    have hAB := (hA.mul hB).mul_const (O U)
    have hexp : (∏ te : ZMod L × Link3D Ms, Real.exp (β * shiftedChar G R
          (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te))))) *
        (∏ tq : ZMod L × Plaquette3D Ms, Real.exp (β * shiftedChar G R
          (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inr tq))))) =
        Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
          wilsonBoltzmann4D (charPlaq G R) β U := by
      rw [← prod_exp_shiftedChar G R β U, ← (plaqSplitEquiv L Ms).prod_comp,
        Fintype.prod_sum_type]
    have hval : (∏ te : ZMod L × Link3D Ms,
          ((β * shiftedChar G R
              (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) ^ (m te.1 te.2) *
            Real.exp (β * shiftedChar G R
              (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))))) *
        (∏ tq : ZMod L × Plaquette3D Ms, Real.exp (β * shiftedChar G R
          (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inr tq))))) * O U =
        Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
          (wilsonBoltzmann4D (charPlaq G R) β U *
            (∏ te : ZMod L × Link3D Ms,
              (β * shiftedChar G R
                (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) ^ (m te.1 te.2)) *
            O U) := by
      have key : ∀ A EA EB W c o : ℝ, EA * EB = c * W → A * EA * EB * o = c * (W * A * o) :=
        fun A EA EB W c o h ↦ by linear_combination (A * o) * h
      rw [Finset.prod_mul_distrib]
      exact key _ _ _ _ _ _ hexp
    rw [← hval]
    exact hAB
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ ((∏ te : ZMod L × Link3D Ms,
        (β * (2 * (d : ℝ) + 1)) ^ (m te.1 te.2) * Real.exp (β * (2 * (d : ℝ) + 1))) *
      ∏ _tq : ZMod L × Plaquette3D Ms, Real.exp (β * (2 * (d : ℝ) + 1))) * BO)
    hmeas (integrable_const _) hbound hlim
  rw [integral_const_mul] at hdom
  exact hdom

end Lattice

end

#print axioms Aperanton.WeightedSliceTrace4D.wPolyW_mul_inv_eq_sum
#print axioms Aperanton.WeightedSliceTrace4D.wPolyW_descFactorial
#print axioms Aperanton.WeightedSliceTrace4D.abs_wPolyW_descFactorial_le
#print axioms Aperanton.WeightedSliceTrace4D.polyBoltzmannW_one
#print axioms Aperanton.WeightedSliceTrace4D.polyW_insertion_cycleSum
#print axioms Aperanton.WeightedSliceTrace4D.polyW_insertion_trace
#print axioms Aperanton.WeightedSliceTrace4D.kerD_avg_dom
#print axioms Aperanton.WeightedSliceTrace4D.tendsto_integral_polyBoltzmannW

end Aperanton.WeightedSliceTrace4D
