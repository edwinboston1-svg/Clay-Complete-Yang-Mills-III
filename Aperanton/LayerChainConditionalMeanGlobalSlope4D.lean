/-
  Aperanton.LayerChainConditionalMeanGlobalSlope4D
  Through a chain of layers that are convex jointly, the conditional mean of a function of the
  outermost layer has the slope `(ℓ lam / κ) sqrt (q^N)`, `q = ℓ^2 / (ℓ^2 + κ^2)`, and its
  fluctuation under a convex density of the layer has the matching exponential bound.
-/
import Aperanton.LayerChainConditionalMeanVarianceDecay4D

/-!
# The slope of a conditional mean through a chain of layers

Layers `0, 1, 2, …` of dimensions `D 0, D 1, …`, the layer `0` outermost; `A k y x` couples the
layer `k + 1` (coordinates `y`) to the layer `k` (coordinates `x`); `B t` is the potential of
the exterior on the layer `0`; `condMeanV n` is the conditional mean, given the layer `n`, of a
function `h` of the layer `0`.

WHAT THE MODULE PROVES.

* `LCS0` (`le_of_forall_nat_le_add_div`, `abs_sub_le_of_local_quadratic`). On a box, a function
  whose increments are at most `L r + M r^2` in the distance `r` of the two points has
  increments at most `L r` (the segment between two points of a box is cut into `n` equal
  pieces, and `n` grows).
* `LCS1` (`chainConvex_continuous`, `chainConvex_midConvexOn`, `chainSlopeConst`,
  `chainSlopeConst_nonneg`, `sqrt_mul_le_chainSlopeConst`, `condMeanV_succ_lipschitz`).
  THE SLOPE. If for every value `y` of the layer `N + 1` in its box the chain of the layers
  `N, …, 0` with the inner potential `A N y ·` is convex with the modulus `κ`, the layers have
  the cross constant `ℓ`, and `h` is bounded and `lam`-Lipschitz, then for `y, y'` in the box
  of the layer `N + 1`
  `|condMeanV (N + 1) y - condMeanV (N + 1) y'| ≤ (ℓ lam / κ) sqrt (q^N) |y - y'|`,
  `q = ℓ^2 / (ℓ^2 + κ^2)`.
* `LCS2` (`condMeanV_succ_subgaussian_mgf`). THE FLUCTUATION. Under the same hypotheses, for
  every continuous inner potential `C` on the layer `N + 1` for which `C + layeredExteriorV
  (N + 1)` is midpoint convex with the modulus `κ`, and every real `s`: the mean of
  `exp (s (condMeanV (N + 1) - its mean))` under that density is at most
  `exp (chainSlopeConst^2 s^2 / κ)`.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; every number
of layers and every sequence of dimensions; a layer is coupled to the next layer only; one
modulus `κ > 0` for the chain and one cross constant `ℓ ≥ 0` for the layers.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D

namespace Aperanton.LayerChainConditionalMeanGlobalSlope4D

noncomputable section

/-! ## Section 0 (`LCS0`). From a local bound with a quadratic term to a Lipschitz bound -/

/-- If `A ≤ B + K / n` for every positive natural number `n`, then `A ≤ B`. -/
theorem le_of_forall_nat_le_add_div {A B K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n : ℕ, 0 < n → A ≤ B + K / n) : A ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn1⟩ := exists_nat_gt (K / ε)
  have hnr : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hK hε.le) hn1
  have hnpos : 0 < n := by exact_mod_cast hnr
  have h1 := h n hnpos
  have h2 : K / n ≤ ε := by
    rw [div_le_iff₀ hnr]
    rw [div_lt_iff₀ hε] at hn1
    linarith
  linarith

/-- **`LCS0` (`abs_sub_le_of_local_quadratic`).** On a box, increments at most `L r + M r^2`
    in the distance `r` are at most `L r`. -/
theorem abs_sub_le_of_local_quadratic {D : ℕ} {a b L M : ℝ} {F : (Fin D → ℝ) → ℝ}
    (hloc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |F x - F y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
        M * ∑ i : Fin D, (x i - y i) ^ 2)
    (x y : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) :
    |F x - F y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i : Fin D, (x i - y i) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [← hS]
  refine le_of_forall_nat_le_add_div (K := |M| * S) (mul_nonneg (abs_nonneg M) hS0) ?_
  intro n hnpos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = 1 / (n : ℝ) := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hνdef]
    exact div_nonneg zero_le_one hnr.le
  have hνn : ν * n = 1 := (eq_div_iff hnr.ne').mp hνdef
  -- the points of the subdivision of the segment from `x` to `y`
  obtain ⟨z, hz⟩ : ∃ z : ℕ → Fin D → ℝ, ∀ k i, z k i = x i + (k : ℝ) * ν * (y i - x i) :=
    ⟨fun k i ↦ x i + (k : ℝ) * ν * (y i - x i), fun _ _ ↦ rfl⟩
  have hz0 : z 0 = x := by
    funext i
    rw [hz]
    simp
  have hzn : z n = y := by
    funext i
    rw [hz]
    linear_combination (y i - x i) * hνn
  have hzbox : ∀ k ≤ n, ∀ i, z k i ∈ Set.Icc a b := by
    intro k hk i
    have hs0 : 0 ≤ (k : ℝ) * ν := mul_nonneg (Nat.cast_nonneg k) hν0
    have hs1 : (k : ℝ) * ν ≤ 1 := by
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
      have h1 := mul_le_mul_of_nonneg_right hkn hν0
      linarith
    rw [hz]
    constructor
    · nlinarith [mul_nonneg hs0 (sub_nonneg.mpr (hy i).1),
        mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (hx i).1)]
    · nlinarith [mul_nonneg hs0 (sub_nonneg.mpr (hy i).2),
        mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (hx i).2)]
  have hstep : ∀ k < n, |F (z k) - F (z (k + 1))| ≤
      L * (ν * Real.sqrt S) + M * (ν ^ 2 * S) := by
    intro k hk
    have h1 := hloc (z k) (z (k + 1)) (hzbox k hk.le) (hzbox (k + 1) hk)
    have e2 : ∑ i : Fin D, (z k i - z (k + 1) i) ^ 2 = ν ^ 2 * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hz, hz]
      push_cast
      ring
    rw [e2, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν0] at h1
    exact h1
  have htel : F (z 0) - F (z n) = ∑ k ∈ Finset.range n, (F (z k) - F (z (k + 1))) :=
    (Finset.sum_range_sub' (fun k ↦ F (z k)) n).symm
  have hsum : |F (z 0) - F (z n)| ≤
      ∑ _k ∈ Finset.range n, (L * (ν * Real.sqrt S) + M * (ν ^ 2 * S)) := by
    rw [htel]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hz0, hzn] at hsum
  have e4 : (n : ℝ) * (L * (ν * Real.sqrt S) + M * (ν ^ 2 * S)) =
      L * Real.sqrt S + M * S * ν := by
    linear_combination (L * Real.sqrt S + M * S * ν) * hνn
  rw [e4] at hsum
  have h5 : M * S * ν ≤ |M| * S * ν :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) hS0) hν0
  have e6 : |M| * S * ν = |M| * S / n := by
    rw [hνdef]
    ring
  linarith

/-! ## Section 1 (`LCS1`). The slope of the conditional mean -/

/-- The inner potential of a convex chain is continuous. -/
theorem chainConvex_continuous {D : ℕ → ℕ} {a b κ : ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} :
    ∀ (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ), ChainConvex D a b κ A B t K C → Continuous C
  | 0, _, h => by
      obtain ⟨hC, _⟩ := h
      exact hC
  | _ + 1, _, h => by
      obtain ⟨hC, _⟩ := h
      exact hC

/-- The potential of the innermost layer of a convex chain is midpoint convex. -/
theorem chainConvex_midConvexOn {D : ℕ → ℕ} {a b κ : ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} :
    ∀ (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ), ChainConvex D a b κ A B t K C →
      MidConvexOn (D K) a b (fun x ↦ C x + layeredExteriorV D a b A B K t x) κ
  | 0, _, h => by
      obtain ⟨_, hconv⟩ := h
      exact hconv
  | _ + 1, _, h => by
      obtain ⟨_, hν, _⟩ := h
      exact hν

/-- The constant of the slope of the conditional mean through `N` layers and one fibre. -/
def chainSlopeConst (κ ℓ lam : ℝ) (N : ℕ) : ℝ :=
  ℓ * lam / κ * Real.sqrt ((ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ N)

/-- The constant of the slope is nonnegative. -/
theorem chainSlopeConst_nonneg {κ ℓ lam : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (N : ℕ) : 0 ≤ chainSlopeConst κ ℓ lam N :=
  mul_nonneg (div_nonneg (mul_nonneg hℓ hlam) hκ.le) (Real.sqrt_nonneg _)

/-- A variance below `q^N lam^2 / κ` gives the slope constant. -/
theorem sqrt_mul_le_chainSlopeConst {κ ℓ lam V : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hlam : 0 ≤ lam) (N : ℕ)
    (hV : V ≤ (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ N * (lam ^ 2 / κ)) :
    Real.sqrt (ℓ ^ 2 / κ * V) ≤ chainSlopeConst κ ℓ lam N := by
  unfold chainSlopeConst
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ N := ⟨_, rfl⟩
  rw [← hQ] at hV ⊢
  have hc0 : 0 ≤ ℓ * lam / κ := div_nonneg (mul_nonneg hℓ hlam) hκ.le
  have hle : ℓ ^ 2 / κ * V ≤ (ℓ * lam / κ) ^ 2 * Q := by
    have h3 := mul_le_mul_of_nonneg_left hV (div_nonneg (sq_nonneg ℓ) hκ.le)
    have e : ℓ ^ 2 / κ * (Q * (lam ^ 2 / κ)) = (ℓ * lam / κ) ^ 2 * Q := by ring
    linarith
  calc Real.sqrt (ℓ ^ 2 / κ * V) ≤ Real.sqrt ((ℓ * lam / κ) ^ 2 * Q) := Real.sqrt_le_sqrt hle
    _ = ℓ * lam / κ * Real.sqrt Q := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]

/-- **`LCS1` (`condMeanV_succ_lipschitz`).** THE SLOPE OF THE CONDITIONAL MEAN THROUGH A CHAIN
    OF LAYERS THAT ARE CONVEX JOINTLY. -/
theorem condMeanV_succ_lipschitz {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A B t N (fun x ↦ A N y x))
    (y y' : Fin (D (N + 1)) → ℝ) (hy : ∀ j, y j ∈ Set.Icc a b)
    (hy' : ∀ j, y' j ∈ Set.Icc a b) :
    |condMeanV D a b A B t h (N + 1) y - condMeanV D a b A B t h (N + 1) y'| ≤
      chainSlopeConst κ ℓ lam N * Real.sqrt (∑ j : Fin (D (N + 1)), (y j - y' j) ^ 2) := by
  have hAc' : ∀ k < N, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
  have hLE : Continuous (layeredExteriorV D a b A B N t) :=
    continuous_layeredExteriorV hlt hBc N hAc'
  have hU : Continuous (condMeanV D a b A B t h N) := continuous_condMeanV hlt hBc hh N hAc'
  have hUb := abs_condMeanV_le hlt hBc hh hhb N hAc'
  have hAN := hAc N (Nat.lt_succ_self N)
  have hc : ∀ z : Fin (D (N + 1)) → ℝ,
      Continuous fun x ↦ A N z x + layeredExteriorV D a b A B N t x :=
    fun z ↦ (hAN.comp ((continuous_const (y := z)).prodMk continuous_id)).add hLE
  have hsc : ∀ z : Fin (D (N + 1)) → ℝ, (∀ j, z j ∈ Set.Icc a b) →
      MidConvexOn (D N) a b (fun x ↦ A N z x + layeredExteriorV D a b A B N t x) κ :=
    fun z hz ↦ chainConvex_midConvexOn N (fun x ↦ A N z x) (hCC z hz)
  refine abs_sub_le_of_local_quadratic (M := condMeanSlopeConst (D (N + 1)) a b κ ℓ Bh)
    ?_ y y' hy hy'
  intro z z' hz hz'
  have h1 : |condMeanV D a b A B t h (N + 1) z - condMeanV D a b A B t h (N + 1) z'| ≤
      Real.sqrt (ℓ ^ 2 / κ *
          (boxProbExpect (D N) a b (fun x ↦ A N z x + layeredExteriorV D a b A B N t x)
              (fun x ↦ (condMeanV D a b A B t h N x) ^ 2) -
            (boxProbExpect (D N) a b (fun x ↦ A N z x + layeredExteriorV D a b A B N t x)
              (condMeanV D a b A B t h N)) ^ 2)) *
        Real.sqrt (∑ j : Fin (D (N + 1)), (z j - z' j) ^ 2) +
      condMeanSlopeConst (D (N + 1)) a b κ ℓ Bh *
        ∑ j : Fin (D (N + 1)), (z j - z' j) ^ 2 :=
    condMean_local_slope (Bu := Bh) hlt hκ hℓ hc hU hsc (hX N (Nat.lt_succ_self N)) hUb
      z z' hz hz'
  have hvar : boxProbExpect (D N) a b (fun x ↦ A N z x + layeredExteriorV D a b A B N t x)
        (fun x ↦ (condMeanV D a b A B t h N x) ^ 2) -
      (boxProbExpect (D N) a b (fun x ↦ A N z x + layeredExteriorV D a b A B N t x)
        (condMeanV D a b A B t h N)) ^ 2 ≤
      (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ N * (lam ^ 2 / κ) :=
    condMeanV_variance_decay hlt hκ hℓ hlam hBc hh hhb hh_lip N (fun x ↦ A N z x) hAc'
      (fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)) (hCC z hz)
  have hsq := sqrt_mul_le_chainSlopeConst hκ hℓ hlam N hvar
  have h2 := mul_le_mul_of_nonneg_right hsq
    (Real.sqrt_nonneg (∑ j : Fin (D (N + 1)), (z j - z' j) ^ 2))
  linarith

/-! ## Section 2 (`LCS2`). The fluctuation of the conditional mean -/

/-- **`LCS2` (`condMeanV_succ_subgaussian_mgf`).** THE FLUCTUATION OF THE CONDITIONAL MEAN
    UNDER A CONVEX DENSITY OF ITS LAYER. -/
theorem condMeanV_succ_subgaussian_mgf {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A B t N (fun x ↦ A N y x))
    {C : (Fin (D (N + 1)) → ℝ) → ℝ} (hC : Continuous C)
    (hCconv : MidConvexOn (D (N + 1)) a b
      (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y) κ)
    (s : ℝ) :
    boxProbExpect (D (N + 1)) a b (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
        (fun y ↦ Real.exp (s * (condMeanV D a b A B t h (N + 1) y -
          boxProbExpect (D (N + 1)) a b
            (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
            (condMeanV D a b A B t h (N + 1))))) ≤
      Real.exp ((chainSlopeConst κ ℓ lam N) ^ 2 * s ^ 2 / κ) := by
  have hW : Continuous fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y :=
    hC.add (continuous_layeredExteriorV hlt hBc (N + 1) hAc)
  have hf : Continuous (condMeanV D a b A B t h (N + 1)) :=
    continuous_condMeanV hlt hBc hh (N + 1) hAc
  have hM := maurey_box_strong_midpoint_convex_subgaussian_mgf (D (N + 1)) hlt hκ
    (chainSlopeConst_nonneg hκ hℓ hlam N) hW hf hCconv
    (fun y y' hy hy' ↦ condMeanV_succ_lipschitz hlt hκ hℓ hlam hBc hh hhb hh_lip N hAc hX
      hCC y y' hy hy') s
  exact hM.2

end

end Aperanton.LayerChainConditionalMeanGlobalSlope4D
