/-
  Aperanton.TreeLevelDimensionSixRemainderOfTheWilsonCellPerRung4D
  For a constant non-abelian potential the deficit of Wilson's cell field at the spacing a / 2^j,
  rescaled by 16^j, is the rotation-invariant curvature density up to a remainder that falls by
  four at every rung: the rate of the direction-dependent term on the part of Wilson's weight
  beyond the quadratic form, at tree level.
-/
import Aperanton.PlaquetteBCHSymanzikExpansion4D

set_option linter.style.header false

/-!
# The dimension-six remainder of the Wilson cell per rung, at tree level

`PlaquetteBCHSymanzikExpansion4D` proves, for a spatially uniform potential `X (y, ρ) = A ρ` with
`‖A ρ‖ ≤ M₀` and `|a| M₀ ≤ 1`, that the deficit `1 − plaqCubeCellField` of the unit cell at the
spacing `a` is `(a⁴ / (12 d)) ∑_{μ<ν} ‖[A μ, A ν]‖²` up to `(26 / d) M₀⁶ a⁶`. The leading term is
the continuum curvature density of the constant potential; it is quartic in the potential, so it
lies beyond the quadratic form of Wilson's action.

* `sixteen_pow_mul_spacing`: `16^j (a / 2^j)⁴ = a⁴` and `16^j (a / 2^j)⁶ = a⁶ (1/4)^j`.
* `cellDeficit_const_after_rungs`: `16^j` times the deficit at the spacing `a / 2^j` is
  `(a⁴ / (12 d)) ∑_{μ<ν} ‖[A μ, A ν]‖²` up to `(26 / d) M₀⁶ a⁶ (1/4)^j`.

Root 1110 gives the factor `1/4` per rung for the direction-dependent term of Wilson's quadratic
symbol. This is the same factor for the first term beyond the quadratic form, on a constant
background and with no fluctuation.
-/

namespace Aperanton.TreeLevelDimensionSixRemainderOfTheWilsonCellPerRung4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Nat Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatticeGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.GaugeCurvatureDualAndStress4D
open SignedPerm4
open Aperanton.PlaquetteBCHSymanzikExpansion4D

/-- the two rescalings of the spacing -/
theorem sixteen_pow_mul_spacing (a : ℝ) (j : ℕ) :
    (16 : ℝ) ^ j * (a / 2 ^ j) ^ 4 = a ^ 4 ∧
      (16 : ℝ) ^ j * (a / 2 ^ j) ^ 6 = a ^ 6 * (1 / 4) ^ j := by
  have h2 : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j two_ne_zero
  have h16 : (16 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4 : ((1 / 4 : ℝ)) ^ j = 1 / ((2 : ℝ) ^ j) ^ 2 := by
    rw [_root_.one_div_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  constructor
  · rw [h16, div_pow]
    field_simp
  · rw [h16, h4, div_pow]
    field_simp

/-- **The cell deficit of a constant potential after `j` rungs.** -/
theorem cellDeficit_const_after_rungs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    {A : Fin 4 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hA : ∀ μ, A μ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hA_bdd : ∀ μ, frobNorm (A μ) ≤ M₀)
    (x : Site4D N) (haM : |a| * M₀ ≤ 1) (j : ℕ) :
    |(16 : ℝ) ^ j * (1 - plaqCubeCellField (matrixPlaq L) x
          (expLinkCarrierRange L (a / 2 ^ j) (fun e ↦ A e.2) (fun e ↦ hA e.2))) -
        (a ^ 4 / (12 * (L.repDim : ℝ))) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2| ≤
      (26 / (L.repDim : ℝ)) * M₀ ^ 6 * a ^ 6 * (1 / 4) ^ j := by
  have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have haj : |a / 2 ^ j| * M₀ ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
    exact le_trans (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg a) h2j) hM₀) haM
  have h := (plaqCubeCellField_const_o4Scalar_bch_o6_bound L (a / 2 ^ j) hA hM₀ hA_bdd x haj).2
  obtain ⟨e4, e6⟩ := sixteen_pow_mul_spacing a j
  have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ j := by positivity
  have hmul := mul_le_mul_of_nonneg_left h h16
  rw [← abs_of_nonneg h16, ← abs_mul, abs_of_nonneg h16] at hmul
  have el : (16 : ℝ) ^ j * ((1 - plaqCubeCellField (matrixPlaq L) x
        (expLinkCarrierRange L (a / 2 ^ j) (fun e ↦ A e.2) (fun e ↦ hA e.2))) -
      (a / 2 ^ j) ^ 4 / (12 * (L.repDim : ℝ)) *
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2) =
      (16 : ℝ) ^ j * (1 - plaqCubeCellField (matrixPlaq L) x
        (expLinkCarrierRange L (a / 2 ^ j) (fun e ↦ A e.2) (fun e ↦ hA e.2))) -
      (a ^ 4 / (12 * (L.repDim : ℝ))) *
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2 := by
    rw [← e4]
    ring
  have er : (16 : ℝ) ^ j * ((26 / (L.repDim : ℝ)) * M₀ ^ 6 * (a / 2 ^ j) ^ 6) =
      (26 / (L.repDim : ℝ)) * M₀ ^ 6 * a ^ 6 * (1 / 4) ^ j := by
    have e : (16 : ℝ) ^ j * ((26 / (L.repDim : ℝ)) * M₀ ^ 6 * (a / 2 ^ j) ^ 6) =
        (26 / (L.repDim : ℝ)) * M₀ ^ 6 * ((16 : ℝ) ^ j * (a / 2 ^ j) ^ 6) := by ring
    rw [e, e6]
    ring
  rw [el, er] at hmul
  exact hmul

end Aperanton.TreeLevelDimensionSixRemainderOfTheWilsonCellPerRung4D
