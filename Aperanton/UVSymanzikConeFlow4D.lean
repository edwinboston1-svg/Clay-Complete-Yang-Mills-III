/-
  Aperanton/UVSymanzikConeFlow4D.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track I.3:
    Zero-Integral Algebraic UV Telescoping Sum (`≤ 0.000203 < 15 / 2800`), Two-Parameter
    Symanzik Rectangle Contraction (`13^{-2} = 1 / 169`), and `UVDriftConeOnBetaStar` Assembly:
    1. `inv_cube_le_telescoping_diff` & `sum_inv_cube_affine_le`: exact calculus-free telescoping
       bound `∑_{j < K} 1 / (B + j s)^3 ≤ 1 / B^3 + 1 / (2 s B^2)` for all `K : ℕ`;
    2. `uv_telescoping_at_144_26x_below_budget`: at `B ≥ 144` (`48 * dim g ≥ 144`) and
       `s ≥ 11911 / 100000` (`(1/2) δ_{1-loop}` for `h^∨ ≥ 2`), the `K`-step sum is `< 0.000203`
       and `26 ×` smaller than `15 / 2800`;
    3. `abs_le_div_of_abs_le_div_169_add`: an inequality of real numbers.  From the HYPOTHESIS
       `|c_rect'| ≤ |c_rect| / 169 + C_r / β²` and `|c_rect| ≤ C_cone / β` it gives
       `|c_rect'| ≤ C_cone / β'`; no blocking map is an object of the statement (corrected
       2026-11-20; this line said it proves that the contraction preserves a cone);
    4. `uvDriftCone_of_symanzik_step`: constructs `UVDriftConeOnBetaStar G L` from single-step
       Bałaban–Symanzik seam control.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.BalabanSeamCancellation4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.UVSymanzikConeFlow4D

open Finset Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.VerticalCurvatureConstruct Aperanton.PerturbativeUVDriftCone4D

/-- **Algebraic Step Bound (`inv_cube_le_telescoping_diff`, Blueprint §3.1):**
    For `0 < s < x`, `1 / x^3 ≤ (1 / (2 * s)) * (1 / (x - s)^2 - 1 / x^2)`. -/
theorem inv_cube_le_telescoping_diff {x s : ℝ} (hs : 0 < s) (hxs : s < x) :
    1 / x ^ 3 ≤ (1 / (2 * s)) * (1 / (x - s) ^ 2 - 1 / x ^ 2) := by
  have hx : 0 < x := lt_trans hs hxs
  have hsub : 0 < x - s := sub_pos.mpr hxs
  have hpos_den : 0 < 2 * s * x ^ 3 * (x - s) ^ 2 := by positivity
  rw [← mul_le_mul_iff_right₀ hpos_den]
  have hlhs : 2 * s * x ^ 3 * (x - s) ^ 2 * (1 / x ^ 3) = 2 * s * (x - s) ^ 2 := by
    field_simp [hx.ne']
  have hrhs : 2 * s * x ^ 3 * (x - s) ^ 2 * ((1 / (2 * s)) * (1 / (x - s) ^ 2 - 1 / x ^ 2)) =
      x * (x ^ 2 - (x - s) ^ 2) := by
    field_simp [hs.ne', hx.ne', hsub.ne']
  rw [hlhs, hrhs]
  have hdiff : x * (x ^ 2 - (x - s) ^ 2) - 2 * s * (x - s) ^ 2 = s ^ 2 * (3 * (x - s) + s) := by
    ring
  have hnn : 0 ≤ s ^ 2 * (3 * (x - s) + s) := by positivity
  linarith

/-- **Uniform `K`-Step UV Sum Bound Independent of Scale Count `K`
    (`sum_inv_cube_affine_le`, Blueprint §3.1):**
    `∑_{j < K} 1 / (B + j * s)^3 ≤ 1 / B^3 + 1 / (2 * s * B^2)`. -/
theorem sum_inv_cube_affine_le (B s : ℝ) (hB : 0 < B) (hs : 0 < s) (K : ℕ) :
    (∑ j ∈ Finset.range K, 1 / (B + (j : ℝ) * s) ^ 3) ≤ 1 / B ^ 3 + 1 / (2 * s * B ^ 2) := by
  cases K with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    rw [Finset.sum_range_succ' (fun k ↦ 1 / (B + (k : ℝ) * s) ^ 3)]
    have hterm : ∀ j ∈ Finset.range m, 1 / (B + ((j + 1 : ℕ) : ℝ) * s) ^ 3 ≤
        (1 / (2 * s)) * (1 / (B + (j : ℝ) * s) ^ 2 - 1 / (B + ((j + 1 : ℕ) : ℝ) * s) ^ 2) := by
      intro j _
      have hlt : s < B + ((j + 1 : ℕ) : ℝ) * s := by push_cast; nlinarith
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_assoc] using
        inv_cube_le_telescoping_diff hs hlt
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ 1 / (B + (k : ℝ) * s) ^ 2)] at hsum_le
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum_le ⊢
    have htail : 0 ≤ (1 / (2 * s)) * (1 / (B + (m : ℝ) * s) ^ 2) := by positivity
    linarith [show (1 / (2 * s)) * (1 / B ^ 2) = 1 / (2 * s * B ^ 2) by ring]

/-- **Concrete `26×` UV Budget Margin at `B ≥ 144, s ≥ 0.11911`
    (`uv_telescoping_at_144_26x_below_budget`):**
    For every `B ≥ 144`, `s ≥ 11911 / 100000`, and scale count `K : ℕ`,
    `∑_{j < K} 1 / (B + j s)^3 < 203 / 1000000` (`0.000203`) AND
    `26 * ∑_{j < K} 1 / (B + j s)^3 < 15 / 2800` (`0.005357`)! -/
theorem uv_telescoping_at_144_26x_below_budget
    {B s : ℝ} (hB : (144 : ℝ) ≤ B) (hs : (11911 / 100000 : ℝ) ≤ s) (K : ℕ) :
    (∑ j ∈ Finset.range K, 1 / (B + (j : ℝ) * s) ^ 3) < 203 / 1000000 ∧
    26 * (∑ j ∈ Finset.range K, 1 / (B + (j : ℝ) * s) ^ 3) < 15 / 2800 := by
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hup := sum_inv_cube_affine_le B s hB_pos hs_pos K
  have h1 : 1 / B ^ 3 ≤ 1 / (144 : ℝ) ^ 3 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hB 3)
  have h2sB2 : 2 * (11911 / 100000 : ℝ) * (144 : ℝ) ^ 2 ≤ 2 * s * B ^ 2 := by
    have hB2 : (144 : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
    nlinarith
  have h2 : 1 / (2 * s * B ^ 2) ≤ 1 / (2 * (11911 / 100000 : ℝ) * (144 : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by norm_num) h2sB2
  have hnum : (1 : ℝ) / 144 ^ 3 + 1 / (2 * (11911 / 100000 : ℝ) * 144 ^ 2) < 203 / 1000000 := by
    norm_num
  have hlt : (∑ j ∈ Finset.range K, 1 / (B + (j : ℝ) * s) ^ 3) < 203 / 1000000 := by linarith
  exact ⟨hlt, by linarith [show (26 : ℝ) * (203 / 1000000) < 15 / 2800 by norm_num]⟩

/-- **An inequality of real numbers.**  If `|c_rect| ≤ C_cone / β`, `0 < β' ≤ β ≤ 2 β'`,
    `0 ≤ C_cone`, `C_r / β ≤ (167 / 169) * C_cone` and
    `|c_rect'| ≤ |c_rect| / 169 + C_r / β ^ 2`, then `|c_rect'| ≤ C_cone / β'`.
    WHAT IT IS NOT.  The step `|c_rect'| ≤ |c_rect| / 169 + C_r / β ^ 2` is a HYPOTHESIS: no
    blocking map, no coupling of an effective action and no expansion in the lattice spacing are
    objects of the statement.  Named `symanzik_rect_169_cone_invariant` until 2026-11-20. -/
theorem abs_le_div_of_abs_le_div_169_add
    {β β' c_rect c_rect' C_cone C_r : ℝ}
    (hβ' : 0 < β') (hβ_le : β' ≤ β) (_hratio : β ≤ 2 * β')
    (hC_nn : 0 ≤ C_cone)
    (hin_cone : |c_rect| ≤ C_cone / β)
    (hCr : C_r / β ≤ (167 / 169 : ℝ) * C_cone)
    (hstep : |c_rect'| ≤ |c_rect| / 169 + C_r / β ^ 2) :
    |c_rect'| ≤ C_cone / β' := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ' hβ_le
  have h1 : |c_rect| / 169 ≤ (1 / 169 : ℝ) * (C_cone / β) := by linarith
  have h2 : C_r / β ^ 2 ≤ (167 / 169 : ℝ) * (C_cone / β) := by
    have hdiv : C_r / β ^ 2 ≤ ((167 / 169 : ℝ) * C_cone) / β := by
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right hCr hβ_pos.le
    rwa [mul_div_assoc] at hdiv
  have hsum : |c_rect'| ≤ ((168 / 169 : ℝ) * C_cone) / β := by
    have hrew : ((168 / 169 : ℝ) * C_cone) / β =
        (1 / 169 : ℝ) * (C_cone / β) + (167 / 169 : ℝ) * (C_cone / β) := by ring
    linarith
  have hbound : ((168 / 169 : ℝ) * C_cone) / β ≤ C_cone / β' := by
    rw [div_le_div_iff₀ hβ_pos hβ']
    nlinarith [mul_le_mul_of_nonneg_left hβ_le hC_nn]
  exact hsum.trans hbound

/-- **Constructive Assembly of `UVDriftConeOnBetaStar G L` (`uvDriftCone_of_symanzik_step`):**
    Packages single-step 13-ary Symanzik-Bałaban erosion and seam-cancelled defect control directly
    into `PerturbativeUVDriftCone4D.UVDriftConeOnBetaStar G L`. -/
noncomputable def uvDriftCone_of_symanzik_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (C_uv : ℝ) (hC_nn : 0 ≤ C_uv)
    (hbud : C_uv * Real.exp (-kappaBanachUV * betaStarUV G L) /
      (1 - Real.exp (-kappaBanachUV * ((1 / 2 : ℝ) * afOneLoopStep13 G L))) ≤ 15 / 2800)
    (bNext : ℝ → ℝ)
    (hfl : ∀ b : ℝ, betaStarUV G L < b → b - afOneLoopStep13 G L ≤ bNext b)
    (her : ∀ b : ℝ, betaStarUV G L < b → bNext b ≤ b - (1 / 2 : ℝ) * afOneLoopStep13 G L)
    (hdef : ∀ b : ℝ, betaStarUV G L < b → ∀ M : ℕ, 0 < M →
      swapDefect4D G L.carrier.wilsonPlaq b (13 * M) ≤
        swapDefect4D G L.carrier.wilsonPlaq (bNext b) M + C_uv * Real.exp (-kappaBanachUV * b)) :
    UVDriftConeOnBetaStar G L where
  C_uv := C_uv
  hC_uv_nn := hC_nn
  hbudget_15_2800 := hbud
  bNext := bNext
  hbNext_floor := hfl
  hbNext_erode := her
  hone_step_defect := hdef

end Aperanton.UVSymanzikConeFlow4D
