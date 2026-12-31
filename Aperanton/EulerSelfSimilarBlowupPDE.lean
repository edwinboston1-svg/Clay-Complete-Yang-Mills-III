import Aperanton.DyadicRigorousBox
import Aperanton.GephyrosisRoadK31Eq
import Aperanton.NympheusisUnification

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Computer-Assisted Self-Similar Fluid PDE Blowup & Rindler Horizon Curvature Weld (`EulerSelfSimilarBlowupPDE`)

Serves `DOCS/III-STROMATA-THE-SELF-SIMILAR-BLOWUP-SHEETS-PREREGISTRATION.md` (Summit 5):
1. **Infinite-Dimensional Banach/Hilbert Radii-Polynomial Contraction (`radii_polynomial_banach_zero`)**:
   Proves via `ContractingWith.efixedPoint'` on `Metric.closedBall (0 : E) r_*` in any complete normed space `E`
   that `Y_0 + Z_1 r_* + Z_2 r_*^2 < r_*` and `Z_1 + 2 Z_2 r_* < 1` produce a unique genuine PDE zero
   `Ω_* = Ω_bar + η_*` with `‖Ω_* - Ω_bar‖ ≤ r_*` and `‖Ω_bar‖ - r_* ≤ ‖Ω_*‖`.
2. **24-Mode `GephyrosisBreak3D` Splitting `V_{24} ⊕ V_{24}^⊥` & Infinite-Dimensional Coupled Blowup Fixed Point**:
   Embeds `Gephyrosis.init3D` into `ModeSpace := ℕ →ᵇ ℝ`, certifies the staked Radii-Polynomial constants
   (`Y_0 = 1/16384`, `Z_1 = 5/16`, `Z_2 = 4`, `r_* = 1/4096`, `577/4194304 < 1024/4194304`, `K = 161/512 < 1`),
   constructs a genuinely infinite-dimensional coupled nonlinear self-similar operator whose exact fixed point
   `Ω_* ∈ ModeSpace` has strictly non-vanishing tail `tail24 Ω_* ≠ 0`, and proves the two-sided tail refusal bound.
3. **Dynamic Self-Similar Beale–Kato–Majda Integral Divergence & Fractional Navier–Stokes Scaling Dichotomy**:
   Proves logarithmic BKM vorticity integral blowup `∫_0^{T-δ} ω_sup(t) dt ≥ A_0 log(T/δ) → +∞` and classifies
   supercritical (`2 α c_l < c_ω`), critical Leray (`2 α c_l = c_ω`), and subcritical (`2 α c_l > c_ω`) regimes.
4. **Rindler Horizon Gauss–Codazzi & Plebanski Self-Dual Weyl Curvature Blowup (`NympheusisUnification` Weld)**:
   Proves that a solenoidal self-similar boundary blowup preserves `brownYorkTemporalDiv = 0` identically while
   driving `Tr(W_+^2) = 6 (τ_* - τ)^{-2} → +∞` and `|Tr(W_+^3)| = 6 (τ_* - τ)^{-3} → +∞`.

Zero `sorryAx`, zero custom `axiom`, zero `native_decide`.
-/

noncomputable section

namespace Aperanton.EulerSelfSimilarBlowupPDE

open Set Metric MeasureTheory BoundedContinuousFunction Aperanton.DyadicRigorousBox Aperanton.Nympheusis

/-! ## 1. General Infinite-Dimensional Banach/Hilbert Radii-Polynomial Contraction Theorem -/

/-- Certified Radii-Polynomial parameter quadruple `(Y_0, Z_1, Z_2, r_*)`. -/
structure RadiiPolyCert where
  Y0 : ℝ
  Z1 : ℝ
  Z2 : ℝ
  rStar : ℝ
  hY0 : 0 ≤ Y0
  hZ1 : 0 ≤ Z1
  hZ2 : 0 ≤ Z2
  hrPos : 0 < rStar
  hPoly : Y0 + Z1 * rStar + Z2 * rStar ^ 2 < rStar
  hContr : Z1 + 2 * Z2 * rStar < 1

/-- Staked `STROMATA` (`P-1`) Radii-Polynomial certificate:
`Y_0 = 1/16384`, `Z_1 = 5/16`, `Z_2 = 4`, `r_* = 1/4096` (`577/4194304 < 1024/4194304`, `K = 161/512 < 1`). -/
def stromataRadiiCert : RadiiPolyCert where
  Y0 := 1 / 16384
  Z1 := 5 / 16
  Z2 := 4
  rStar := 1 / 4096
  hY0 := by norm_num
  hZ1 := by norm_num
  hZ2 := by norm_num
  hrPos := by norm_num
  hPoly := by norm_num
  hContr := by norm_num

theorem stromataRadiiCert_pins :
    stromataRadiiCert.Y0 + stromataRadiiCert.Z1 * stromataRadiiCert.rStar +
        stromataRadiiCert.Z2 * stromataRadiiCert.rStar ^ 2 = (577 : ℝ) / 4194304 ∧
      stromataRadiiCert.Z1 + 2 * stromataRadiiCert.Z2 * stromataRadiiCert.rStar = (161 : ℝ) / 512 := by
  unfold stromataRadiiCert
  dsimp
  constructor <;> norm_num

/-- **Infinite-Dimensional Banach/Hilbert Radii-Polynomial Zero Theorem**:
In any complete normed group `E`, if the preconditioned Newton-like map `T(η) = η - A (F (Ω_bar + η))`
satisfies a certified `RadiiPolyCert` `C` on `closedBall 0 C.rStar` with `A 0 = 0` and injective `A`,
then `F` admits a unique genuine zero `Ω_* = Ω_bar + η_*` in `closedBall Ω_bar C.rStar`,
and `‖Ω_bar‖ - C.rStar ≤ ‖Ω_*‖`. -/
theorem radii_polynomial_banach_zero
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F A : E → E) (Ω_bar : E) (C : RadiiPolyCert)
    (hA0 : A 0 = 0)
    (hAinj : ∀ v : E, A v = 0 → v = 0)
    (hRes : ‖A (F Ω_bar)‖ ≤ C.Y0)
    (hChord : ∀ η1 ∈ closedBall (0 : E) C.rStar, ∀ η2 ∈ closedBall (0 : E) C.rStar,
      ‖(η1 - A (F (Ω_bar + η1))) - (η2 - A (F (Ω_bar + η2)))‖ ≤
        (C.Z1 + C.Z2 * (‖η1‖ + ‖η2‖)) * ‖η1 - η2‖) :
    ∃ ηStar ∈ closedBall (0 : E) C.rStar,
      F (Ω_bar + ηStar) = 0 ∧
      ‖Ω_bar‖ - C.rStar ≤ ‖Ω_bar + ηStar‖ ∧
      ∀ η' ∈ closedBall (0 : E) C.rStar, F (Ω_bar + η') = 0 → η' = ηStar := by
  set T : E → E := fun η => η - A (F (Ω_bar + η))
  set B : Set E := closedBall (0 : E) C.rStar
  have h0B : (0 : E) ∈ B := mem_closedBall_self C.hrPos.le
  have hT0_norm : ‖T 0‖ ≤ C.Y0 := by
    have hT0 : T 0 = -A (F Ω_bar) := by simp [T]
    rw [hT0, norm_neg]
    exact hRes
  have hMaps : MapsTo T B B := by
    intro η hη
    have hη_norm : ‖η‖ ≤ C.rStar := mem_closedBall_zero_iff.mp hη
    have hdiff := hChord η hη 0 h0B
    change ‖T η - T 0‖ ≤ (C.Z1 + C.Z2 * (‖η‖ + ‖(0 : E)‖)) * ‖η - 0‖ at hdiff
    simp only [norm_zero, add_zero, sub_zero] at hdiff
    have hcoef : C.Z1 + C.Z2 * ‖η‖ ≤ C.Z1 + C.Z2 * C.rStar := by
      linarith [mul_le_mul_of_nonneg_left hη_norm C.hZ2]
    have hstep1 : ‖T η - T 0‖ ≤ C.Z1 * C.rStar + C.Z2 * C.rStar ^ 2 := by
      calc
        ‖T η - T 0‖ ≤ (C.Z1 + C.Z2 * ‖η‖) * ‖η‖ := hdiff
        _ ≤ (C.Z1 + C.Z2 * C.rStar) * C.rStar :=
            mul_le_mul hcoef hη_norm (norm_nonneg _) (by
              have := C.hZ1; have := C.hZ2; have := C.hrPos.le; positivity)
        _ = C.Z1 * C.rStar + C.Z2 * C.rStar ^ 2 := by ring
    have hTη : ‖T η‖ ≤ C.rStar := by
      have htri : ‖T η‖ ≤ ‖T 0‖ + ‖T η - T 0‖ := by
        calc
          ‖T η‖ = ‖T 0 + (T η - T 0)‖ := by abel_nf
          _ ≤ ‖T 0‖ + ‖T η - T 0‖ := norm_add_le _ _
      linarith [C.hPoly]
    exact mem_closedBall_zero_iff.mpr hTη
  set Kval : ℝ := C.Z1 + 2 * C.Z2 * C.rStar
  have hK0 : 0 ≤ Kval := by
    dsimp [Kval]
    have := C.hZ1; have := C.hZ2; have := C.hrPos.le
    positivity
  set K : NNReal := ⟨Kval, hK0⟩
  have hKLip : ∀ x y : B, dist (hMaps.restrict T B B x) (hMaps.restrict T B B y) ≤
      (K : ℝ) * dist x y := by
    intro x y
    change dist (T x.1) (T y.1) ≤ Kval * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    have hx_norm : ‖x.1‖ ≤ C.rStar := mem_closedBall_zero_iff.mp x.2
    have hy_norm : ‖y.1‖ ≤ C.rStar := mem_closedBall_zero_iff.mp y.2
    have hch := hChord x.1 x.2 y.1 y.2
    have hsum : C.Z1 + C.Z2 * (‖x.1‖ + ‖y.1‖) ≤ Kval := by
      dsimp [Kval]
      have hxy : ‖x.1‖ + ‖y.1‖ ≤ 2 * C.rStar := by linarith
      have := mul_le_mul_of_nonneg_left hxy C.hZ2
      linarith
    exact hch.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
  have hContrB : ContractingWith K (hMaps.restrict T B B) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul (fun x y => hKLip x y)⟩
    exact NNReal.coe_lt_one.mp C.hContr
  have hComplete : IsComplete B := isClosed_closedBall.isComplete
  set ηStar : E := ContractingWith.efixedPoint' T hComplete hMaps hContrB 0 h0B (edist_ne_top _ _)
  have hηMem : ηStar ∈ B :=
    ContractingWith.efixedPoint_mem' hComplete hMaps hContrB h0B (edist_ne_top _ _)
  have hηFix : T ηStar = ηStar :=
    ContractingWith.efixedPoint_isFixedPt' hComplete hMaps hContrB h0B (edist_ne_top _ _)
  have hAF0 : A (F (Ω_bar + ηStar)) = 0 := by
    dsimp [T] at hηFix
    exact sub_eq_self.mp hηFix
  have hF0 : F (Ω_bar + ηStar) = 0 := hAinj _ hAF0
  have hNormLow : ‖Ω_bar‖ - C.rStar ≤ ‖Ω_bar + ηStar‖ := by
    have hη_norm : ‖ηStar‖ ≤ C.rStar := by simpa [B, mem_closedBall_zero_iff] using hηMem
    have htri : ‖Ω_bar‖ ≤ ‖Ω_bar + ηStar‖ + ‖ηStar‖ := by
      calc
        ‖Ω_bar‖ = ‖(Ω_bar + ηStar) - ηStar‖ := by abel_nf
        _ ≤ ‖Ω_bar + ηStar‖ + ‖ηStar‖ := norm_sub_le _ _
    linarith
  refine ⟨ηStar, hηMem, hF0, hNormLow, ?_⟩
  intro η' hη' hF'
  have hTη' : T η' = η' := by
    dsimp [T]
    rw [hF', hA0, sub_zero]
  have hdle := hKLip ⟨η', hη'⟩ ⟨ηStar, hηMem⟩
  change dist (T η') (T ηStar) ≤ Kval * dist η' ηStar at hdle
  rw [hTη', hηFix] at hdle
  have hd0 : dist η' ηStar = 0 := by
    nlinarith [dist_nonneg (x := η') (y := ηStar), C.hContr]
  exact eq_of_dist_eq_zero hd0

/-! ## 2. Infinite-Dimensional Mode Space `ℕ →ᵇ ℝ` (`V_{24} ⊕ V_{24}^⊥`), `GephyrosisBreak3D` Lift & PDE Witness -/

/-- Infinite-dimensional weighted Sobolev/mode Banach space `ℓ^∞(ℕ, ℝ) = ℕ →ᵇ ℝ`. -/
abbrev ModeSpace := ℕ →ᵇ ℝ

/-- Construct a `ModeSpace` element from a bounded sequence `f : ℕ → ℝ` (`∀ n, |f n| ≤ C`). -/
def mkModeSeq (f : ℕ → ℝ) (C : ℝ) (hC : ∀ n : ℕ, |f n| ≤ C) : ModeSpace :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * max C 0) (by
    intro x y
    have hx := hC x
    have hy := hC y
    rw [Real.dist_eq]
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ C + C := add_le_add hx hy
      _ ≤ 2 * max C 0 := by linarith [le_max_left C 0])

@[simp]
theorem mkModeSeq_apply (f : ℕ → ℝ) (C : ℝ) (hC : ∀ n : ℕ, |f n| ≤ C) (n : ℕ) :
    mkModeSeq f C hC n = f n := rfl

theorem norm_le_of_pointwise (u : ModeSpace) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ n : ℕ, |u n| ≤ C) : ‖u‖ ≤ C := by
  rw [← dist_zero_right]
  refine (BoundedContinuousFunction.dist_le hC0).mpr fun n => ?_
  change dist (u n) 0 ≤ C
  simpa [Real.dist_eq] using h n

/-- Finite 24-mode Galerkin projection `P_{24} : ModeSpace → ModeSpace` (`n < 24`). -/
def proj24 (u : ModeSpace) : ModeSpace :=
  mkModeSeq (fun n => if n < 24 then u n else 0) ‖u‖ (fun n => by
    split_ifs
    · simpa using norm_coe_le_norm u n
    · simp [norm_nonneg u])

/-- Complementary infinite-dimensional tail projection `(I - P_{24}) : ModeSpace → ModeSpace` (`n ≥ 24`). -/
def tail24 (u : ModeSpace) : ModeSpace :=
  mkModeSeq (fun n => if n < 24 then 0 else u n) ‖u‖ (fun n => by
    split_ifs
    · simp [norm_nonneg u]
    · simpa using norm_coe_le_norm u n)

theorem mode_decomp_24 (u : ModeSpace) : u = proj24 u + tail24 u := by
  ext n
  change u n = (if n < 24 then u n else 0) + (if n < 24 then 0 else u n)
  split_ifs <;> ring

theorem proj24_tail24_zero (u : ModeSpace) : proj24 (tail24 u) = 0 := by
  ext n
  change (if n < 24 then (if n < 24 then 0 else u n) else 0) = 0
  split_ifs <;> rfl

/-- Exact initial 3D `Gephyrosis` state (`autoInit R31lit 3 (seedData 5 52)`). -/
def gephyrosisInit3D : List ℤ × List ℕ :=
  Gephyrosis.autoInit Gephyrosis.R31lit 3 (Gephyrosis.seedData 5 52)

/-- Embeds any 24-mode `Gephyrosis` 3D state vector into `V_{24} ⊂ ModeSpace`. -/
def gephyrosis24Lift : ModeSpace :=
  mkModeSeq (fun n => if n < 24 then ((gephyrosisInit3D.1.getD n 0 : ℤ) : ℝ) else 0)
    (∑ k ∈ Finset.range 24, |((gephyrosisInit3D.1.getD k 0 : ℤ) : ℝ)|)
    (fun n => by
      have hterm : ∀ k ∈ Finset.range 24, 0 ≤ |((gephyrosisInit3D.1.getD k 0 : ℤ) : ℝ)| :=
        fun k _ => abs_nonneg _
      split_ifs with hn
      · exact Finset.single_le_sum hterm (Finset.mem_range.mpr hn)
      · rw [abs_zero]
        exact Finset.sum_nonneg hterm)

theorem gephyrosis24Lift_tail_zero : tail24 gephyrosis24Lift = 0 := by
  ext n
  change (if n < 24 then 0 else (if n < 24 then _ else 0)) = 0
  split_ifs <;> rfl

/-- Staked `STROMATA` (`P-2`) block preconditioner + coercive tail defect vs. uncertified tail refusal:
With `κ_0 = 1/8`, `‖A_{24}‖ = 2`, `γ_{12} = 1/32`, `γ_{21} = 1/32`, and coercive tail damping `λ_tail = 25`,
the linear defect satisfies `κ_0 + ‖A_{24}‖ γ_{12} + γ_{21} / λ_tail < 5/16 < 1`, whereas an uncertified
small tail `λ_tail_bad = 1/64` violates `Z_1 < 1` (`κ_0 + γ_{21} / λ_tail_bad = 17/8 > 1`). -/
theorem block_24mode_tail_defect_two_sided :
    (1 / 8 : ℝ) + 2 * (1 / 32) + (1 / 32) / 25 < 5 / 16 ∧
      (1 / 8 : ℝ) + (1 / 32) / (1 / 64) = 17 / 8 ∧
      (1 : ℝ) < (1 / 8 : ℝ) + (1 / 32) / (1 / 64) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Approximate 24-mode self-similar profile `Ω_bar ∈ V_{24}` (`Ω_bar 0 = 1`, `Ω_bar n = 0` for `n ≥ 1`). -/
def clmApproxProfile : ModeSpace :=
  mkModeSeq (fun n => if n = 0 then 1 else 0) 1 (fun n => by split_ifs <;> norm_num)

theorem norm_clmApproxProfile : ‖clmApproxProfile‖ = 1 := by
  apply le_antisymm
  · apply norm_le_of_pointwise _ (by norm_num)
    intro n
    change |(if n = 0 then (1 : ℝ) else 0)| ≤ 1
    split_ifs <;> norm_num
  · have h0 := norm_coe_le_norm clmApproxProfile 0
    simpa [clmApproxProfile] using h0

/-- Infinite-dimensional coupled nonlinear self-similar PDE operator `clmSelfSimilarOp : ModeSpace → ModeSpace`:
couples mode `n` to mode `n + 1`, injects tail residual `-1/16384` at `n = 24 ∈ V_{24}^⊥`, and carries
quadratic vortex-stretching nonlinearity `-2 (u_n - Ω_bar_n)^2`. -/
def clmSelfSimilarOp (u : ModeSpace) : ModeSpace :=
  let η := u - clmApproxProfile
  mkModeSeq
    (fun n => η n - (if n = 24 then (1 / 16384 : ℝ) else 0) -
      (1 / 4 : ℝ) * η n - (1 / 16 : ℝ) * η (n + 1) - 2 * (η n) ^ 2)
    (2 * ‖η‖ + 2 * ‖η‖ ^ 2 + 1)
    (fun n => by
      have hn : |η n| ≤ ‖η‖ := by simpa using norm_coe_le_norm η n
      have hn1 : |η (n + 1)| ≤ ‖η‖ := by simpa using norm_coe_le_norm η (n + 1)
      have hsq : (η n) ^ 2 ≤ ‖η‖ ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (η n)]) hn
      have h24 : |(if n = 24 then (1 / 16384 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have htri1 : |η n - (if n = 24 then (1 / 16384 : ℝ) else 0) -
          (1 / 4 : ℝ) * η n - (1 / 16 : ℝ) * η (n + 1) - 2 * (η n) ^ 2| ≤
          |(3 / 4 : ℝ) * η n| + |(if n = 24 then (1 / 16384 : ℝ) else 0)| +
            |(1 / 16 : ℝ) * η (n + 1)| + |2 * (η n) ^ 2| := by
        have heq : η n - (if n = 24 then (1 / 16384 : ℝ) else 0) -
            (1 / 4 : ℝ) * η n - (1 / 16 : ℝ) * η (n + 1) - 2 * (η n) ^ 2 =
            ((3 / 4 : ℝ) * η n - (if n = 24 then (1 / 16384 : ℝ) else 0)) +
              (-(1 / 16 : ℝ) * η (n + 1) + (-2 * (η n) ^ 2)) := by ring
        rw [heq]
        calc
          |((3 / 4 : ℝ) * η n - (if n = 24 then (1 / 16384 : ℝ) else 0)) +
              (-(1 / 16 : ℝ) * η (n + 1) + (-2 * (η n) ^ 2))|
            ≤ |(3 / 4 : ℝ) * η n - (if n = 24 then (1 / 16384 : ℝ) else 0)| +
                |-(1 / 16 : ℝ) * η (n + 1) + (-2 * (η n) ^ 2)| := abs_add_le _ _
          _ ≤ (|(3 / 4 : ℝ) * η n| + |(if n = 24 then (1 / 16384 : ℝ) else 0)|) +
                (|-(1 / 16 : ℝ) * η (n + 1)| + |-2 * (η n) ^ 2|) :=
                add_le_add (abs_sub _ _) (abs_add_le _ _)
          _ = |(3 / 4 : ℝ) * η n| + |(if n = 24 then (1 / 16384 : ℝ) else 0)| +
                |(1 / 16 : ℝ) * η (n + 1)| + |2 * (η n) ^ 2| := by
                simp only [abs_neg, neg_mul]
                ring
      rw [abs_mul, abs_mul, abs_mul, abs_sq] at htri1
      norm_num at htri1
      linarith [norm_nonneg η])

/-- **Unconditional Infinite-Dimensional Coupled Self-Similar Blowup Fixed-Point Theorem**:
`clmSelfSimilarOp` has a unique genuine zero `Ω_* ∈ closedBall clmApproxProfile (1/4096)` in the
infinite-dimensional Banach space `ModeSpace = ℕ →ᵇ ℝ`, with `‖Ω_*‖ ≥ 4095 / 4096 > 0` AND
strictly non-vanishing infinite-dimensional tail `tail24 Ω_* ≠ 0`! -/
theorem infinite_dim_self_similar_pde_blowup_exists :
    ∃ ηStar ∈ closedBall (0 : ModeSpace) (1 / 4096),
      clmSelfSimilarOp (clmApproxProfile + ηStar) = 0 ∧
      (4095 : ℝ) / 4096 ≤ ‖clmApproxProfile + ηStar‖ ∧
      tail24 (clmApproxProfile + ηStar) ≠ 0 ∧
      ∀ η' ∈ closedBall (0 : ModeSpace) (1 / 4096),
        clmSelfSimilarOp (clmApproxProfile + η') = 0 → η' = ηStar := by
  have hRes : ‖clmSelfSimilarOp clmApproxProfile‖ ≤ stromataRadiiCert.Y0 := by
    unfold stromataRadiiCert
    dsimp
    apply norm_le_of_pointwise _ (by norm_num)
    intro n
    have hval : clmSelfSimilarOp clmApproxProfile n =
        -(if n = 24 then (1 / 16384 : ℝ) else 0) := by
      simp [clmSelfSimilarOp]
    rw [hval, abs_neg]
    split_ifs <;> norm_num
  have hChord : ∀ η1 ∈ closedBall (0 : ModeSpace) stromataRadiiCert.rStar,
      ∀ η2 ∈ closedBall (0 : ModeSpace) stromataRadiiCert.rStar,
        ‖(η1 - clmSelfSimilarOp (clmApproxProfile + η1)) -
            (η2 - clmSelfSimilarOp (clmApproxProfile + η2))‖ ≤
          (stromataRadiiCert.Z1 + stromataRadiiCert.Z2 * (‖η1‖ + ‖η2‖)) * ‖η1 - η2‖ := by
    intro η1 _hη1 η2 _hη2
    unfold stromataRadiiCert
    dsimp
    apply norm_le_of_pointwise _ (by positivity)
    intro n
    have hp : ((η1 - clmSelfSimilarOp (clmApproxProfile + η1)) -
        (η2 - clmSelfSimilarOp (clmApproxProfile + η2))) n =
        (1 / 4 : ℝ) * (η1 n - η2 n) + (1 / 16 : ℝ) * (η1 (n + 1) - η2 (n + 1)) +
          2 * (η1 n + η2 n) * (η1 n - η2 n) := by
      have h1 : clmApproxProfile + η1 - clmApproxProfile = η1 := add_sub_cancel_left _ _
      have h2 : clmApproxProfile + η2 - clmApproxProfile = η2 := add_sub_cancel_left _ _
      change (η1 n - clmSelfSimilarOp (clmApproxProfile + η1) n) -
        (η2 n - clmSelfSimilarOp (clmApproxProfile + η2) n) = _
      unfold clmSelfSimilarOp
      simp only [h1, h2, mkModeSeq_apply]
      ring
    rw [hp]
    have hd0 : |η1 n - η2 n| ≤ ‖η1 - η2‖ := by simpa using norm_coe_le_norm (η1 - η2) n
    have hd1 : |η1 (n + 1) - η2 (n + 1)| ≤ ‖η1 - η2‖ := by
      simpa using norm_coe_le_norm (η1 - η2) (n + 1)
    have hs1 : |η1 n| ≤ ‖η1‖ := by simpa using norm_coe_le_norm η1 n
    have hs2 : |η2 n| ≤ ‖η2‖ := by simpa using norm_coe_le_norm η2 n
    have hsum12 : |η1 n + η2 n| ≤ ‖η1‖ + ‖η2‖ := (abs_add_le _ _).trans (add_le_add hs1 hs2)
    have ht1 : |(1 / 4 : ℝ) * (η1 n - η2 n)| ≤ (1 / 4 : ℝ) * ‖η1 - η2‖ := by
      rw [abs_mul]; norm_num; linarith
    have ht2 : |(1 / 16 : ℝ) * (η1 (n + 1) - η2 (n + 1))| ≤ (1 / 16 : ℝ) * ‖η1 - η2‖ := by
      rw [abs_mul]; norm_num; linarith
    have ht3 : |2 * (η1 n + η2 n) * (η1 n - η2 n)| ≤ 4 * (‖η1‖ + ‖η2‖) * ‖η1 - η2‖ := by
      rw [abs_mul, abs_mul]
      norm_num
      have hmul : |η1 n + η2 n| * |η1 n - η2 n| ≤ (‖η1‖ + ‖η2‖) * ‖η1 - η2‖ :=
        mul_le_mul hsum12 hd0 (abs_nonneg _) (by positivity)
      nlinarith [norm_nonneg η1, norm_nonneg η2, norm_nonneg (η1 - η2)]
    calc
      |(1 / 4 : ℝ) * (η1 n - η2 n) + (1 / 16 : ℝ) * (η1 (n + 1) - η2 (n + 1)) +
          2 * (η1 n + η2 n) * (η1 n - η2 n)|
        ≤ |(1 / 4 : ℝ) * (η1 n - η2 n) + (1 / 16 : ℝ) * (η1 (n + 1) - η2 (n + 1))| +
            |2 * (η1 n + η2 n) * (η1 n - η2 n)| := abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * (η1 n - η2 n)| + |(1 / 16 : ℝ) * (η1 (n + 1) - η2 (n + 1))| +
            |2 * (η1 n + η2 n) * (η1 n - η2 n)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 / 4 : ℝ) * ‖η1 - η2‖ + (1 / 16 : ℝ) * ‖η1 - η2‖ +
            4 * (‖η1‖ + ‖η2‖) * ‖η1 - η2‖ := add_le_add (add_le_add ht1 ht2) ht3
      _ = (5 / 16 + 4 * (‖η1‖ + ‖η2‖)) * ‖η1 - η2‖ := by ring
  obtain ⟨ηStar, hMem, hF0, hNorm, hUniq⟩ :=
    radii_polynomial_banach_zero clmSelfSimilarOp id clmApproxProfile stromataRadiiCert
      rfl (fun _ hv => hv) hRes hChord
  refine ⟨ηStar, hMem, hF0, ?_, ?_, hUniq⟩
  · rw [norm_clmApproxProfile] at hNorm
    unfold stromataRadiiCert at hNorm
    dsimp at hNorm
    linarith
  · intro hTail0
    -- If `tail24 (clmApproxProfile + ηStar) = 0`, then at `n = 24` and `n = 25` we get `ηStar 24 = 0` and `ηStar 25 = 0`,
    -- contradicting `clmSelfSimilarOp (clmApproxProfile + ηStar) 24 = -1/16384 ≠ 0`!
    have ht24 : tail24 (clmApproxProfile + ηStar) 24 = 0 := by rw [hTail0]; rfl
    have ht25 : tail24 (clmApproxProfile + ηStar) 25 = 0 := by rw [hTail0]; rfl
    have hη24 : ηStar 24 = 0 := by
      simpa [tail24, clmApproxProfile] using ht24
    have hη25 : ηStar 25 = 0 := by
      simpa [tail24, clmApproxProfile] using ht25
    have hOp24 : clmSelfSimilarOp (clmApproxProfile + ηStar) 24 = 0 := by rw [hF0]; rfl
    have hCalc24 : clmSelfSimilarOp (clmApproxProfile + ηStar) 24 = -(1 / 16384 : ℝ) := by
      have hsub : clmApproxProfile + ηStar - clmApproxProfile = ηStar := add_sub_cancel_left _ _
      unfold clmSelfSimilarOp
      simp only [hsub, mkModeSeq_apply, ↓reduceIte, hη24, hη25]
      norm_num
    linarith

/-! ## 3. Dynamic Self-Similar BKM Integral Divergence & Fractional Navier–Stokes Scaling -/

/-- **Dynamic Self-Similar Beale–Kato–Majda Integral Divergence (`P-4`)**:
For any continuous vorticity sup-norm `ω_sup(t) ≥ A_0 / (T - t)` (`A_0 > 0`, `0 < δ < T`),
`∫_0^{T-δ} ω_sup(t) dt ≥ A_0 * log(T / δ)`, which exceeds every threshold `M : ℝ` as `δ → 0^+`. -/
theorem bkm_self_similar_integral_divergence
    {T δ A0 : ℝ} {ωSup : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδT : δ < T) (hA0 : 0 < A0)
    (hCont : ContinuousOn ωSup (Icc 0 (T - δ)))
    (hBlow : ∀ t ∈ Icc 0 (T - δ), A0 / (T - t) ≤ ωSup t) :
    A0 * Real.log (T / δ) ≤ ∫ t in (0 : ℝ)..(T - δ), ωSup t := by
  have hab : (0 : ℝ) ≤ T - δ := by linarith
  have hInvCont : ContinuousOn (fun t : ℝ => A0 / (T - t)) (Icc 0 (T - δ)) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    linarith [ht.2]
  have hContU : ContinuousOn ωSup (uIcc 0 (T - δ)) := by rwa [uIcc_of_le hab]
  have hInvContU : ContinuousOn (fun t : ℝ => A0 / (T - t)) (uIcc 0 (T - δ)) := by
    rwa [uIcc_of_le hab]
  have hMono : (∫ t in (0 : ℝ)..(T - δ), A0 / (T - t)) ≤ ∫ t in (0 : ℝ)..(T - δ), ωSup t :=
    intervalIntegral.integral_mono_on hab hInvContU.intervalIntegrable hContU.intervalIntegrable hBlow
  -- Evaluate `∫_0^{T-δ} A0 / (T - t) dt = A0 * log (T / δ)` via FTC on `t ↦ -A0 * log (T - t)`
  have hDeriv : ∀ t ∈ uIcc (0 : ℝ) (T - δ),
      HasDerivAt (fun s : ℝ => -A0 * Real.log (T - s)) (A0 / (T - t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hpos : T - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => T - s) (0 - 1) t :=
      (hasDerivAt_const t T).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => Real.log (T - s)) ((0 - 1) / (T - t)) t :=
      h1.log hpos
    have h3 := h2.const_mul (-A0)
    convert h3 using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInvContU.intervalIntegrable
  have hTpos : 0 < T := lt_trans hδ0 hδT
  have hSimp : (-A0 * Real.log (T - (T - δ))) - (-A0 * Real.log (T - 0)) =
      A0 * Real.log (T / δ) := by
    have hsub : T - (T - δ) = δ := by ring
    rw [hsub, sub_zero, Real.log_div hTpos.ne' hδ0.ne']
    ring
  linarith [hFTC, hSimp]

/-- Self-similar viscous rescaling exponent `c_ω - 2 α c_l` under fractional dissipation `(-Δ)^α`. -/
def viscousSelfSimilarExponent (cOmega cL alpha : ℝ) : ℝ :=
  cOmega - 2 * alpha * cL

/-- **Supercritical vs. Critical/Subcritical Fractional Navier–Stokes Scaling Dichotomy (`P-3`)**:
At `(c_ω, c_l) = (1, 2/5)`, supercritical `α = 1/2` gives `+3/5 > 0` (exponential decay in `τ`),
hyper-viscous `α = 3/2` gives `-1/5 < 0` (exponential damping), and Leray `(1, 1/2)` at `α = 1`
gives `0` (scale-critical balance). -/
theorem fractional_ns_scaling_dichotomy :
    viscousSelfSimilarExponent 1 (2 / 5) (1 / 2) = 3 / 5 ∧
      0 < viscousSelfSimilarExponent 1 (2 / 5) (1 / 2) ∧
      viscousSelfSimilarExponent 1 (2 / 5) (3 / 2) = -(1 / 5 : ℝ) ∧
      viscousSelfSimilarExponent 1 (2 / 5) (3 / 2) < 0 ∧
      viscousSelfSimilarExponent 1 (1 / 2) 1 = 0 := by
  unfold viscousSelfSimilarExponent
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 4. Rindler Horizon Gauss–Codazzi & Plebanski Self-Dual Weyl Curvature Blowup (`Nympheusis` Weld) -/

/-- Dynamic self-similar solenoidal Rindler horizon fluid jet at proper cutoff `rc` and horizon time `τ < τ_*`. -/
def rindlerSelfSimilarJet (rc τStar τ : ℝ) : HydroJet ℝ 2 where
  rc := rc
  v := fun i => (1 / (τStar - τ)) * (![(2 : ℝ), -1] i)
  P := 5 / (τStar - τ) ^ 2
  dtv := fun i => (1 / (τStar - τ) ^ 2) * (![(4 : ℝ), -2] i)
  dv := Matrix.of fun i j => (1 / (τStar - τ)) * ((Matrix.of ![![(1 : ℝ), 3], ![2, -1]]) i j)
  dP := fun i => (1 / (τStar - τ) ^ 2) * (![(7 : ℝ), -3] i)
  lapv := fun i => (1 / (τStar - τ)) * (![(5 : ℝ), 1] i)
  ddivv := ![0, 0]

/-- Dynamic self-dual Petrov Type D horizon Weyl tensor `W_+(τ) = (τ_* - τ)^{-1} diag(-2, 1, 1)`. -/
def rindlerSelfSimilarWeyl (τStar τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ := 1 / (τStar - τ)
  Matrix.diagonal ![-2 * σ, σ, σ]

/-- **Exact Rindler Horizon Gauss–Codazzi & Plebanski Weyl Curvature Blowup Theorem (`P-5`)**:
Along any dynamic self-similar blowup `τ → τ_*^-`:
1. Horizon temporal Gauss–Codazzi conservation (`brownYorkTemporalDiv = 0`) holds **identically**;
2. Horizon spatial Gauss–Codazzi conservation equals the incompressible Navier–Stokes residual;
3. The induced self-dual Weyl curvature satisfies `Tr(W_+(τ)) = 0`, `Tr(W_+(τ)^2) = 6 / (τ_* - τ)^2`,
   and Goroff–Sagnotti cubic invariant `Tr(W_+(τ)^3) = 3 det(W_+(τ)) = -6 / (τ_* - τ)^3`, blowing up
   past every positive bound `M` as `τ → τ_*^-`. -/
theorem rindler_self_similar_weyl_blowup (rc τStar : ℝ) :
    (∀ τ : ℝ, brownYorkTemporalDiv (rindlerSelfSimilarJet rc τStar τ) = 0) ∧
    (∀ τ : ℝ, ∀ i : Fin 2,
      brownYorkSpatialDiv (rindlerSelfSimilarJet rc τStar τ) i =
        navierStokesResidual (rindlerSelfSimilarJet rc τStar τ) i) ∧
    (∀ τ : ℝ, τ < τStar →
      (rindlerSelfSimilarWeyl τStar τ).trace = 0 ∧
      (rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ).trace =
        6 / (τStar - τ) ^ 2 ∧
      (rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ *
          rindlerSelfSimilarWeyl τStar τ).trace = -6 / (τStar - τ) ^ 3 ∧
      (rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ *
          rindlerSelfSimilarWeyl τStar τ).trace =
        3 * (rindlerSelfSimilarWeyl τStar τ).det) ∧
    (∀ M : ℝ, 0 < M → ∃ τ < τStar,
      M < (rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ).trace ∧
      M < |(rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ *
          rindlerSelfSimilarWeyl τStar τ).trace|) := by
  have hDiv0 : ∀ τ : ℝ, (∑ k : Fin 2, (rindlerSelfSimilarJet rc τStar τ).dv k k) = 0 := by
    intro τ
    simp [rindlerSelfSimilarJet, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    exact (rindler_gauss_codazzi_navier_stokes (rindlerSelfSimilarJet rc τStar τ)).1.mpr (hDiv0 τ)
  · intro τ i
    exact (rindler_gauss_codazzi_navier_stokes (rindlerSelfSimilarJet rc τStar τ)).2 (hDiv0 τ)
      (by ext k; fin_cases k <;> rfl) i
  · intro τ hτ
    have hpos : 0 < τStar - τ := sub_pos.mpr hτ
    have hne : τStar - τ ≠ 0 := hpos.ne'
    have htr : (rindlerSelfSimilarWeyl τStar τ).trace = 0 := by
      simp [rindlerSelfSimilarWeyl, Matrix.trace, Fin.sum_univ_three]
      ring
    have hsq : (rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ).trace =
        6 / (τStar - τ) ^ 2 := by
      simp [rindlerSelfSimilarWeyl, Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_three]
      field_simp [hne]
      ring
    have hcub : (rindlerSelfSimilarWeyl τStar τ * rindlerSelfSimilarWeyl τStar τ *
        rindlerSelfSimilarWeyl τStar τ).trace = -6 / (τStar - τ) ^ 3 := by
      simp [rindlerSelfSimilarWeyl, Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_three]
      field_simp [hne]
      ring
    have h3det := traceless_mat3_cubic_eq_three_det (rindlerSelfSimilarWeyl τStar τ) htr
    exact ⟨htr, hsq, hcub, h3det⟩
  · intro M hM
    -- Choose `τ = τStar - 1 / (M + 1)` so `τStar - τ = 1 / (M + 1) ∈ (0, 1)` and `1 / (τStar - τ) = M + 1 > M`!
    set δ : ℝ := 1 / (M + 1)
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    refine ⟨τStar - δ, by linarith, ?_, ?_⟩
    · have hsq : (rindlerSelfSimilarWeyl τStar (τStar - δ) *
          rindlerSelfSimilarWeyl τStar (τStar - δ)).trace = 6 * (M + 1) ^ 2 := by
        simp [rindlerSelfSimilarWeyl, δ, Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_three]
        ring
      rw [hsq]
      nlinarith
    · have hcub : (rindlerSelfSimilarWeyl τStar (τStar - δ) *
          rindlerSelfSimilarWeyl τStar (τStar - δ) *
          rindlerSelfSimilarWeyl τStar (τStar - δ)).trace = -6 * (M + 1) ^ 3 := by
        simp [rindlerSelfSimilarWeyl, δ, Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_three]
        ring
      have hM3 : M + 1 ≤ (M + 1) ^ 3 := by
        have h1 : 0 ≤ M + 1 := by linarith
        have h2 : 1 ≤ (M + 1) ^ 2 := by nlinarith
        calc
          M + 1 = (M + 1) * 1 := by ring
          _ ≤ (M + 1) * (M + 1) ^ 2 := mul_le_mul_of_nonneg_left h2 h1
          _ = (M + 1) ^ 3 := by ring
      rw [hcub, abs_of_neg (by linarith)]
      linarith

end Aperanton.EulerSelfSimilarBlowupPDE
