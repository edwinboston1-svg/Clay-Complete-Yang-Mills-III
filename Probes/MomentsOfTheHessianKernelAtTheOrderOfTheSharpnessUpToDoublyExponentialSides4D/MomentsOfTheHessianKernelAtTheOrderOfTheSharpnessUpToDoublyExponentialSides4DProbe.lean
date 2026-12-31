import Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D

/-!
Known answers for `MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D`.
Each example holds a value worked out by hand before the run, or reads a statement at a named
point.
-/

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D
open Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D

/-- The radius of no stride at `D₀ = 0` with one shell: `2 · 1 · 10 = 20`. -/
example : strideRadius 0 1 0 = 20 := by decide

/-- The radius of two strides at `D₀ = 1` with three shells: `3 · 7 · 12 = 252`. -/
example : strideRadius 1 3 2 = 252 := by decide

/-- The bound of the radius at `D₀ = 0`, `C_n = 1`, `β = 1`, `J = 0`: the radius is `20`
    (`⌈1⌉₊ = 1`) and the bound is `4 · 2 · 11 · 1 · 1 = 88`. -/
example : ((strideRadius 0 ⌈(1 : ℝ) * 1⌉₊ 0 : ℕ) : ℝ) ≤ 88 :=
  (strideRadius_cast_le 0 (one_pos : (0 : ℝ) < 1) (le_refl (1 : ℝ)) 0).trans (by norm_num)

/-- The weight of the ball of radius one at `p = 0` is its count, `3⁴ = 81`. -/
example : ballMomentWeight 0 1 = 81 := by
  unfold ballMomentWeight
  norm_num

/-- The bound of the weight is attained at `p = 0`, `R = 1`, `x = 1`: `81 ≤ 81`. -/
example : ballMomentWeight 0 1 ≤ 81 * 4 ^ 0 * (1 : ℝ) ^ (0 + 4) :=
  ballMomentWeight_le_of_le 0 le_rfl (by norm_num)

/-- The moment of a torus at `p = 0` is its number of sites: at most `B⁴`. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {B : ℝ}
    (hB : ∀ ν : Fin 4, (N ν : ℝ) ≤ B) :
    (Fintype.card (Site4D N) : ℝ) ≤ B ^ 4 := by
  have h := sum_centredNorm_pow_le_of_sides_le hB 0
  simpa using h

/-- The exponential of an exponential at the rate `γ = 0`: a threshold exists. -/
example : ∃ β₂ : ℝ, 1 ≤ β₂ ∧ ∀ β : ℝ, β₂ ≤ β →
    Real.exp (0 * β) ≤ Real.exp (Real.exp (1 * β)) :=
  exp_mul_le_exp_exp one_pos 0

/-- The arithmetic of the bound of the moments at `D₀ = D = 1`, `p = 2` and all constants
    one (`θ = 1/2`): the threshold is at least one and the constant is positive. -/
example : ∃ β_T C_T : ℝ, 1 ≤ β_T ∧ 0 < C_T := by
  obtain ⟨β_T, C_T, h1, h2, _⟩ :=
    hessMomentBoundUniform_le_orderOfSharpness 1 1 2 (a_ker := 1) (C := 1) (θ := 1 / 2)
      (c_f := 1) (C_n := 1) (c_gain := 1) one_pos one_pos (by norm_num) one_pos one_pos one_pos
  exact ⟨β_T, C_T, h1, h2⟩

/-- The arithmetic at vanishing `F₁`, `E₁`, `E₂` and `S = 0`: for `β ≥ β_T` there are
    strides under the cap at which the bound of the moments is at most zero. -/
example : ∃ β_T : ℝ, ∀ β : ℝ, β_T ≤ β → ∃ J₁ m : ℕ,
    ((2 * strideRadius 1 ⌈(1 : ℝ) * β⌉₊ (J₁ + m) + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-(1 * β / 4)) ≤ 1 / 16 ∧
    hessMomentBoundUniform 0 0 0 (1 * β) 1 (1 / 2) 1 β 1 2
        (strideRadius 1 ⌈(1 : ℝ) * β⌉₊) J₁ m 0 ≤ 0 := by
  obtain ⟨β_T, C_T, _, _, h⟩ :=
    hessMomentBoundUniform_le_orderOfSharpness 1 1 2 (a_ker := 1) (C := 1) (θ := 1 / 2)
      (c_f := 1) (C_n := 1) (c_gain := 1) one_pos one_pos (by norm_num) one_pos one_pos one_pos
  refine ⟨β_T, fun β hβ ↦ ?_⟩
  obtain ⟨J₁, m, hcap, hb⟩ := h β hβ
  refine ⟨J₁, m, hcap, ?_⟩
  have h0 := hb 0 0 0 0 le_rfl le_rfl le_rfl (by positivity)
  simpa using h0

/-- The fourth moment on tori of sides at most `exp(3 β)`: the statement is usable at a rate
    above `1/c₁` of `SU(2)`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ β_T C_T : ℝ, 1 ≤ β_T ∧ 0 < C_T := by
  obtain ⟨β_T, C_T, h1, h2, _⟩ :=
    hessKernel_moment_le_orderOfSharpness_of_sides_le_exp L ha_pos ha_max 3 4 (by norm_num)
  exact ⟨β_T, C_T, h1, h2⟩

/-- The stiffness tensor on the tori of sides at most `exp(exp(c₄ β))`: the rate `c₄` of the
    side is positive. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ c₄ : ℝ, 0 < c₄ := by
  obtain ⟨c₄, _, _, hc₄, _⟩ :=
    abs_stiffTensor_hessKernel_le_of_sides_le_expExp L ha_pos ha_max
  exact ⟨c₄, hc₄⟩
