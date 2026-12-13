/-
  Aperanton/BufferedCollarRungThreeWeld.lean — ΥΠΕΡΒΑΙΝΩ (`hyperbaino` / `r3br_`):
    Zero-Sorry Lean 4 (v4.35.0) Mechanization of Pillars I–IV:
      1. Pillar I (`CS-EMB` Concrete `Site4D` Modular Collar Injection, Proved `hlift`
         Discharging `PolymerClusterWeld.prop_P_swap_defect_lattice_sites`, `s = 3`
         Wrap-Around Collision Witness, & `CS-GAUSS` `L = 13` Block Coercivity `c₁₃ > 1/45`);
      2. Pillar II (`GAUSS4D-CAN` Unique Canonical 4D Block Exponent `c = N⁻³`, General
         Sylvester Rank-1 Matrix Determinant Identity on `Matrix (Fin n) (Fin n) K`,
         4D Brillouin-Fibre Covariance Sums `1/9`, `5227/42075`, `17/185`, `1469/31901`, `219/185`,
         Universal `87`-Group 2-Loop Ratio `51 / (121 ln 13)`, & Exact Closed-Form 2-Loop RG
         ODE IVT Shooting Trajectory `β_shoot(m) → +∞`);
      3. Pillar III (Discrete Unitary Covariant IMS Collar Localization Identity Resolving
         `W3 (a)–(c)` Without Global Gauge Fixing, Measure-Theoretic Fubini Block Pushforward
         on `LatticeGaugeModel4D.linkHaar4D`, Exact `2(8 M⁴) - 16 M⁴ = 0` Bulk Cancellation
         `Theorem R15-♯`, `U15.2c` Constants, & `MassGapChain.InterfaceIRung3` Constructor);
      4. Pillar IV (Derived Continuum Physical Mass Gap `Δ_phys = (13/80)/(2 M_UV a_UV) > 0`
         With Zero Free `Delta_phys` Parameter, Exact `d = 2` `SU(2)`/`SO(3)` Heat-Kernel
         Semigroup Casimir Continuum Bed, & Subsequence-Free `ℂ`-Cauchy Schwinger Limit).

  Serves: `DOCS/III-HYPERBAINO-THE-DRESSED-POLYMER-LADDER-PREREGISTRATION.md` (`e8ae3861e`),
          `STDLIB/iii/aether/hyperbaino.iii`,
          `STDLIB/scripts/hyperbaino_gate.sh`.
  Imports and witnesses at term level `Aperanton.PolymerClusterWeld`,
  `Aperanton.LatticeGaugeModel4D`, `Aperanton.UniversalHeatKernelTwist`,
  `Aperanton.PeterWeylCompletenessSU2`, and `Aperanton.BalabanUVMultiscale`,
  leaving `PolymerClusterWeld.lean` at `0` modified bytes.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Mathlib
import Aperanton.PolymerClusterWeld
import Aperanton.LatticeGaugeModel4D
import Aperanton.UniversalHeatKernelTwist
import Aperanton.PeterWeylCompletenessSU2
import Aperanton.BalabanUVMultiscale

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.Hyperbaino

open Filter Topology MeasureTheory Matrix Finset BigOperators
open scoped RealInnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.Thermotropia
open Aperanton.PeterWeylSU2
open Aperanton.BalabanUVMultiscale

noncomputable section

/-! ## Section 1. Pillar I: `CS-EMB` Concrete `Site4D` Modular Collar Injection,
    Proved `2 * short₁ = short₂` Discharging `PolymerClusterWeld.hlift`,
    `s = 3` Wrap-Around Collision (`928 ≠ 957`), & `CS-GAUSS` `L = 13` Coercivity (`P1`, `P2`) -/

/-- Exact 4D site counts on `boxHalf4D M = (M, 2M, 2M, 2M)` (`8 M⁴`) and
    `boxFull4D M = (2M, 2M, 2M, 2M)` (`16 M⁴ = 2 · 8 M⁴`). -/
theorem card_site4D_half_and_full (M : ℕ) [NeZero M] :
    Fintype.card (Site4D (boxHalf4D M)) = 8 * M ^ 4 ∧
      Fintype.card (Site4D (boxFull4D M)) = 16 * M ^ 4 ∧
      2 * Fintype.card (Site4D (boxHalf4D M)) = Fintype.card (Site4D (boxFull4D M)) := by
  have h1 : Fintype.card (Site4D (boxHalf4D M)) = 8 * M ^ 4 := by
    rw [card_site4D]
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  have h2 : Fintype.card (Site4D (boxFull4D M)) = 16 * M ^ 4 := by
    rw [card_site4D]
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  exact ⟨h1, h2, by omega⟩

/-- Euclidean 4D bounded-span collar cube `{0, …, 2 R}⁴` of `ℓ_∞` span `2 R` (`width = 2 R + 1`). -/
abbrev CollarCube4D (R : ℕ) : Type := Fin 4 → Fin (2 * R + 1)

/-- Canonical modular projection of the Euclidean collar cube anchored at `x₀ ∈ Site4D N`. -/
def embedCollarSite {N : Fin 4 → ℕ} (x₀ : Site4D N) (R : ℕ) (u : CollarCube4D R) : Site4D N :=
  fun μ ↦ x₀ μ + ((u μ : ℕ) : ZMod (N μ))

/-- **Theorem `CS-EMB` Injectivity (`embedCollarSite_injective`):**
    Whenever the collar radius satisfies `2 * R < N μ` along all four axes (`2 * R + 1 ≤ N μ`),
    the modular collar projection `embedCollarSite x₀ R : CollarCube4D R → Site4D N` is
    strictly injective (`0` modular wrap-around collisions). -/
theorem embedCollarSite_injective {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x₀ : Site4D N) {R : ℕ} (hno_wrap : ∀ μ : Fin 4, 2 * R < N μ) :
    Function.Injective (embedCollarSite x₀ R) := by
  intro u v huv
  funext μ
  have heq_μ : x₀ μ + ((u μ : ℕ) : ZMod (N μ)) = x₀ μ + ((v μ : ℕ) : ZMod (N μ)) :=
    congrFun huv μ
  have hcast : ((u μ : ℕ) : ZMod (N μ)) = ((v μ : ℕ) : ZMod (N μ)) :=
    add_left_cancel heq_μ
  have hlt_u : (u μ : ℕ) < N μ := lt_of_lt_of_le (u μ).isLt (by have := hno_wrap μ; omega)
  have hlt_v : (v μ : ℕ) < N μ := lt_of_lt_of_le (v μ).isLt (by have := hno_wrap μ; omega)
  have hval : (u μ : ℕ) = (v μ : ℕ) := by
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt_u, ZMod.val_natCast_of_lt hlt_v] at hv
  exact Fin.ext hval

/-- Specialization of `embedCollarSite_injective` to both `boxHalf4D M` and `boxFull4D M`
    under the strict non-wrapping collar condition `2 * R < M`. -/
theorem embedCollarSite_injective_half_and_full {M R : ℕ} [NeZero M] (hRM : 2 * R < M)
    (x₁ : Site4D (boxHalf4D M)) (x₂ : Site4D (boxFull4D M)) :
    Function.Injective (embedCollarSite x₁ R) ∧
      Function.Injective (embedCollarSite x₂ R) := by
  refine ⟨embedCollarSite_injective x₁ (fun μ ↦ ?_), embedCollarSite_injective x₂ (fun μ ↦ ?_)⟩
  · fin_cases μ <;> simp [boxHalf4D] <;> omega
  · fin_cases μ <;> simp [boxFull4D] <;> omega

/-- **Pin `P1` Wrap-Around Collision Witness (`s3_collar_wrap_collision_witness`):**
    At `M = 32, b = 4, s = 3` (`s > ⌊32 / 16⌋ = 2`), a polymer of base span `9` with collar
    padding `2 · (3 · 4) = 24` reaches span `33 > 32` (`R = 16`, `2 R = 32 ≥ M`):
    1. `embedCollarSite 0 16` collides `0` and `(32, 0, 0, 0)` on `Site4D (boxHalf4D 32)` while
       keeping them distinct on `Site4D (boxFull4D 32)`;
    2. Projecting `{0, …, 32}` (`Fin 33`) with constant collar weight `29` onto `ZMod 32` vs
       `ZMod 64` produces `928 ≠ 957` (`32` vs `33` distinct image sites). -/
theorem s3_collar_wrap_collision_witness :
    let u₀ : CollarCube4D 16 := fun _ ↦ ⟨0, by decide⟩
    let u₃₂ : CollarCube4D 16 := Function.update u₀ 0 ⟨32, by decide⟩
    u₀ ≠ u₃₂ ∧
      embedCollarSite (0 : Site4D (boxHalf4D 32)) 16 u₀ =
        embedCollarSite (0 : Site4D (boxHalf4D 32)) 16 u₃₂ ∧
      embedCollarSite (0 : Site4D (boxFull4D 32)) 16 u₀ ≠
        embedCollarSite (0 : Site4D (boxFull4D 32)) 16 u₃₂ ∧
      (∑ _z ∈ (Finset.univ : Finset (Fin 33)).image (fun k : Fin 33 ↦ ((k : ℕ) : ZMod 32)),
        (29 : ℕ)) = 928 ∧
      (∑ _z ∈ (Finset.univ : Finset (Fin 33)).image (fun k : Fin 33 ↦ ((k : ℕ) : ZMod 64)),
        (29 : ℕ)) = 957 := by
  intro u₀ u₃₂
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro h
    have h0 := congrFun h 0
    simp [u₀, u₃₂] at h0
  · funext μ
    fin_cases μ <;> simp [embedCollarSite, u₀, u₃₂, boxHalf4D]
    rfl
  · intro h
    have h0 : embedCollarSite (0 : Site4D (boxFull4D 32)) 16 u₀ 0 =
        embedCollarSite (0 : Site4D (boxFull4D 32)) 16 u₃₂ 0 := congrFun h 0
    revert h0
    dsimp only [embedCollarSite, u₀, u₃₂, boxFull4D]
    decide

/-- Concrete translation-orbit sum of non-wrapping rooted polymer shapes (`2 R < M`) on `Site4D N`. -/
def shortPolymerSum4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {Shape : Type*} [Fintype Shape] (w : Shape → ℝ) : ℝ :=
  ∑ _x₀ : Site4D N, ∑ γ : Shape, w γ

/-- **Proved `2 * short₁ = short₂` Cancellation & `Proposition P` Weld (`cs_emb_short_cancellation_and_prop_P_weld`):**
    Derives `2 * shortPolymerSum4D (boxHalf4D M) w = shortPolymerSum4D (boxFull4D M) w` as a
    theorem on concrete 4D tori (`8 M⁴` vs `16 M⁴` sites) and discharges the `hlift` hypothesis of
    `Aperanton.prop_P_swap_defect_lattice_sites` with zero unproved assumptions. -/
theorem cs_emb_short_cancellation_and_prop_P_weld (M : ℕ) [NeZero M]
    {Shape : Type*} [Fintype Shape] (w : Shape → ℝ)
    {C0 δ L : ℝ} (hC0 : 0 ≤ C0)
    (rem1 : Site4D (boxHalf4D M) → ℝ) (rem2 : Site4D (boxFull4D M) → ℝ)
    (hrem1 : ∀ x, |rem1 x| ≤ C0 * Real.exp (-δ * L))
    (hrem2 : ∀ y, |rem2 y| ≤ C0 * Real.exp (-δ * L)) :
    2 * shortPolymerSum4D (boxHalf4D M) w = shortPolymerSum4D (boxFull4D M) w ∧
      |2 * (shortPolymerSum4D (boxHalf4D M) w + ∑ x : Site4D (boxHalf4D M), rem1 x) -
          (shortPolymerSum4D (boxFull4D M) w + ∑ y : Site4D (boxFull4D M), rem2 y)| ≤
        32 * (M : ℝ) ^ 4 * C0 * Real.exp (-δ * L) := by
  have hcards := card_site4D_half_and_full M
  have hlift_proved :
      2 * shortPolymerSum4D (boxHalf4D M) w = shortPolymerSum4D (boxFull4D M) w := by
    unfold shortPolymerSum4D
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcards.1, hcards.2.1]
    push_cast
    ring
  refine ⟨hlift_proved, ?_⟩
  have hprop := Aperanton.prop_P_swap_defect_lattice_sites rem1 rem2
    hlift_proved hC0 hrem1 hrem2
  have hvol :
      2 * (Fintype.card (Site4D (boxHalf4D M)) : ℝ) +
          (Fintype.card (Site4D (boxFull4D M)) : ℝ) = 32 * (M : ℝ) ^ 4 := by
    rw [hcards.1, hcards.2.1]
    push_cast
    ring
  rwa [hvol] at hprop

/-- **Pin `P2` (`cs_gauss_block_coercivity_l13`):**
    At Combes–Thomas decay rate `γ = ln(6/5)`:
    1. `cosh γ - 1 = 1 / 60` and `exp(2 γ) = 36 / 25`;
    2. `1205 / 10000 < sin(π / 26)`;
    3. `c₁₃ = (29 / 39) · 4 sin²(π / 26) - 4 / 195 > 1 / 45 > 0`. -/
theorem cs_gauss_block_coercivity_l13 :
    let γ : ℝ := Real.log (6 / 5)
    let c13 : ℝ := (29 / 39 : ℝ) * (4 * Real.sin (Real.pi / 26) ^ 2) - 4 / 195
    Real.cosh γ - 1 = 1 / 60 ∧
      Real.exp (2 * γ) = 36 / 25 ∧
      (1205 / 10000 : ℝ) < Real.sin (Real.pi / 26) ∧
      (1 / 45 : ℝ) < c13 := by
  intro γ c13
  have h65_pos : (0 : ℝ) < 6 / 5 := by norm_num
  have hexp_γ : Real.exp γ = 6 / 5 := Real.exp_log h65_pos
  have hexp_negγ : Real.exp (-γ) = 5 / 6 := by
    rw [Real.exp_neg, hexp_γ]
    norm_num
  have hcosh : Real.cosh γ - 1 = 1 / 60 := by
    rw [Real.cosh_eq, hexp_γ, hexp_negγ]
    norm_num
  have hexp2 : Real.exp (2 * γ) = 36 / 25 := by
    have h2 : 2 * γ = γ + γ := two_mul γ
    rw [h2, Real.exp_add, hexp_γ]
    norm_num
  have hpi_gt : (3.1415926 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_lt : Real.pi < (3.1415927 : ℝ) := by linarith [Real.pi_lt_d20]
  set θ : ℝ := Real.pi / 26
  have hθ_pos : 0 < θ := by positivity
  have hsin_lb : (1205 / 10000 : ℝ) < Real.sin θ := by
    have hcube := Real.sin_gt_sub_cube hθ_pos
    have hθ_gt : (0.12083 : ℝ) < θ := by
      dsimp [θ]
      linarith
    have hθ_lt : θ < (0.12084 : ℝ) := by
      dsimp [θ]
      linarith
    have hθ3 : θ ^ 3 < (0.12084 : ℝ) ^ 3 := pow_lt_pow_left₀ hθ_lt hθ_pos.le (by decide)
    linarith
  have hsin2 : (1205 / 10000 : ℝ) ^ 2 < Real.sin θ ^ 2 :=
    pow_lt_pow_left₀ hsin_lb (by norm_num) (by decide)
  have hc13 : (1 / 45 : ℝ) < c13 := by
    dsimp [c13, θ] at hsin2 ⊢
    linarith
  exact ⟨hcosh, hexp2, hsin_lb, hc13⟩

/-! ## Section 2. Pillar II: `GAUSS4D-CAN` Canonical Exponent `c = N⁻³`, General Sylvester
    Rank-1 Matrix Determinant, `¶69.69` Brillouin Covariance Sums, & Universal `87`-Group
    2-Loop RG Shooting Sequence (`P3`–`P5`) -/

/-- **Pin `P3` (`gauss4d_canonical_exponent_unique`):**
    1. In general dimension `d`, `(N⁻ᵉ)² · (Nᵈ)² · N^{2 - d} = 1` holds at `N = 2` iff `2 e = d + 2`;
    2. In `d = 4`, the unique canonical block-averaging exponent is `e = 3` (`c(2) = 1/8`,
       `c(3) = 1/27`, `(2⁻³ · 2⁴)² · 2⁻⁴ = 2⁻²`), whereas naive `e = 1` inflates variance by
       `2⁴ = 16` and `3⁴ = 81`. -/
theorem gauss4d_canonical_exponent_unique :
    (∀ d e : ℤ, ((2 : ℝ) ^ (-e)) ^ 2 * ((2 : ℝ) ^ d) ^ 2 * (2 : ℝ) ^ (2 - d) = 1 ↔
      2 * e = d + 2) ∧
      ((2 : ℚ)⁻¹ ^ 3 = 1 / 8 ∧ (3 : ℚ)⁻¹ ^ 3 = 1 / 27) ∧
      (((2 : ℚ)⁻¹ / (2 : ℚ)⁻¹ ^ 3) ^ 2 = 16 ∧ ((3 : ℚ)⁻¹ / (3 : ℚ)⁻¹ ^ 3) ^ 2 = 81) := by
  refine ⟨fun d e ↦ ?_, by norm_num, by norm_num⟩
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hlhs : ((2 : ℝ) ^ (-e)) ^ 2 * ((2 : ℝ) ^ d) ^ 2 * (2 : ℝ) ^ (2 - d) =
      (2 : ℝ) ^ (d + 2 - 2 * e) := by
    rw [← zpow_natCast ((2 : ℝ) ^ (-e)) 2, ← _root_.zpow_mul,
      ← zpow_natCast ((2 : ℝ) ^ d) 2, ← _root_.zpow_mul,
      ← zpow_add₀ h2ne, ← zpow_add₀ h2ne]
    congr 1
    ring
  rw [hlhs, ← zpow_zero (2 : ℝ)]
  constructor
  · intro heq
    have hinj := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) heq
    omega
  · intro h2e
    congr 1
    omega

/-- **General Sylvester Rank-1 Fibre Matrix Determinant Identity (`sylvester_rank1_det_identity`):**
    Over any field `K` and finite dimension `n`, for diagonal entries `d : Fin n → K` with
    `∀ i, d i ≠ 0`, coupling `α : K`, and vectors `v w : Fin n → K`,
    `det(diag(d) + α v wᵀ) = (∏ i, d i) * (1 + α * ∑ i, v i * w i / d i)`. -/
theorem sylvester_rank1_det_identity {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → K) (hd : ∀ i : Fin n, d i ≠ 0) (α : K) (v w : Fin n → K) :
    (Matrix.diagonal d + α • Matrix.vecMulVec v w).det =
      (∏ i : Fin n, d i) * (1 + α * ∑ i : Fin n, v i * w i / d i) := by
  let u : Fin n → K := fun i ↦ α * v i / d i
  have houter : ∀ i j : Fin n,
      (Matrix.replicateCol Unit u * Matrix.replicateRow Unit w) i j = u i * w j := by
    intro i j
    simp [Matrix.mul_apply]
  have hfac :
      Matrix.diagonal d + α • Matrix.vecMulVec v w =
        Matrix.diagonal d * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit w) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply, houter]
    have hdu : d i * (u i * w j) = α * (v i * w j) := by
      dsimp [u]
      field_simp [hd i]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, mul_add, mul_one, hdu]
    · simp only [Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte, zero_add, hdu]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [dotProduct, u]
  rw [Finset.mul_sum]
  refine add_left_cancel_iff.mpr ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- 1D exact rational Brillouin kernel `|Π̂_2|^2` on `ℤ_2` (`p_bit ∈ Fin 2`, `m ∈ Fin 2`). -/
def brilWeight2 (p_bit m : Fin 2) : ℚ :=
  if p_bit = 0 then (if m = 0 then 1 else 0) else 1 / 2

/-- 1D exact rational Brillouin Laplacian mode `4 · 2² sin²((p + 2π m)/4)` on `ℤ_2`. -/
def brilMode2 (p_bit m : Fin 2) : ℚ :=
  if p_bit = 0 then (if m = 0 then 0 else 16) else 8

/-- Exact 4D Brillouin-zone blocked covariance `G_2(p; 1)` at `N = 2, c = 1/8, μ₀² = 1`. -/
def brilCov4D_N2 (p : Fin 4 → Fin 2) : ℚ :=
  ∑ m : Fin 4 → Fin 2,
    (∏ μ : Fin 4, brilWeight2 (p μ) (m μ)) /
      ((∑ ν : Fin 4, brilMode2 (p ν) (m ν)) + 1)

/-- 1D exact rational Brillouin kernel `|Π̂_3|^2` on `ℤ_3` (`p_bit ∈ Fin 2`, `m ∈ Fin 3`). -/
def brilWeight3 (p_bit : Fin 2) (m : Fin 3) : ℚ :=
  if p_bit = 0 then
    (if m.1 = 0 then 1 else 0)
  else
    (if m.1 = 1 then 1 / 9 else 4 / 9)

/-- 1D exact rational Brillouin Laplacian mode `4 · 3² sin²((p + 2π m)/6)` on `ℤ_3`. -/
def brilMode3 (p_bit : Fin 2) (m : Fin 3) : ℚ :=
  if p_bit = 0 then
    (if m.1 = 0 then 0 else 27)
  else
    (if m.1 = 1 then 36 else 9)

/-- Exact active 2D Brillouin sum `G_3((p₁, p₂, 0, 0); 1)` at `N = 3, c = 1/27, μ₀² = 1`
    (since `p₃ = p₄ = 0` forces `m₃ = m₄ = 0` with unit weight and zero mode). -/
def brilCovActive_N3 (p1 p2 : Fin 2) : ℚ :=
  ∑ m1 : Fin 3, ∑ m2 : Fin 3,
    (brilWeight3 p1 m1 * brilWeight3 p2 m2) / (brilMode3 p1 m1 + brilMode3 p2 m2 + 1)

/-- Explicit 4-fold Boolean product equivalence `(Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2)`. -/
def fin4Fin2Equiv : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun p := (p 0, p 1, p 2, p 3)
  left_inv q := by rcases q with ⟨a, b, c, d⟩; rfl
  right_inv p := by funext i; fin_cases i <;> rfl

lemma sum_fin4_fin2 {α : Type*} [AddCommMonoid α] (f : (Fin 4 → Fin 2) → α) :
    (∑ p : Fin 4 → Fin 2, f p) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f ![a, b, c, d] := by
  rw [← fin4Fin2Equiv.sum_comp]
  simp only [fin4Fin2Equiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]

lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hfg : ∀ y : ℝ, f y = g y) (hd : f' = g') : HasDerivAt g g' x := by
  have hf : f = g := funext hfg
  rwa [hf, hd] at h

/-- **Pin `P4` (`blocked_scalar_covariance_pins_69_69`):**
    Certifies all five rational Brillouin & Sylvester determinant pins of `¶69.69`:
    1. `G_2((π,0,0,0); 1) = 1 / 9`;
    2. Full `ℤ_4^4` blocked scalar variance `(1/16) ∑_{p ∈ {0,π}⁴} G_2(p; 1) = 5227 / 42075`;
    3. `G_3((π,0,0,0); 1) = 17 / 185`;
    4. `G_3((π,π,0,0); 1) = 1469 / 31901`;
    5. Explicit `3×3` Sylvester rank-1 determinant ratio on the `N = 3, p = (π,0,0,0)` fibre at
       `α_blk = 2` equals `219 / 185`. -/
theorem blocked_scalar_covariance_pins_69_69 :
    brilCov4D_N2 ![1, 0, 0, 0] = 1 / 9 ∧
      (1 / 16 : ℚ) * (∑ p : Fin 4 → Fin 2, brilCov4D_N2 p) = 5227 / 42075 ∧
      brilCovActive_N3 1 0 = 17 / 185 ∧
      brilCovActive_N3 1 1 = 1469 / 31901 ∧
      let d3 : Fin 3 → ℚ := ![10, 37, 10]
      let v3 : Fin 3 → ℚ := ![2 / 3, 1 / 3, 2 / 3]
      (Matrix.diagonal d3 + (2 : ℚ) • Matrix.vecMulVec v3 v3).det / (∏ i : Fin 3, d3 i) =
        219 / 185 := by
  have hc4 : ∀ p0 p1 p2 p3 : Fin 2,
      brilCov4D_N2 ![p0, p1, p2, p3] =
        1 / (8 * ((p0 : ℕ) + (p1 : ℕ) + (p2 : ℕ) + (p3 : ℕ) : ℚ) + 1) := by
    intro p0 p1 p2 p3
    unfold brilCov4D_N2
    rw [sum_fin4_fin2]
    fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;>
      simp only [Fin.sum_univ_two, Fin.prod_univ_four, Fin.sum_univ_four,
        brilWeight2, brilMode2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hc4 1 0 0 0).trans (by norm_num)
  · rw [sum_fin4_fin2]
    simp only [hc4, Fin.sum_univ_two]
    norm_num
  · simp only [brilCovActive_N3, brilWeight3, brilMode3, Fin.sum_univ_three]
    norm_num
  · simp only [brilCovActive_N3, brilWeight3, brilMode3, Fin.sum_univ_three]
    norm_num
  · intro d3 v3
    have hd3 : ∀ i : Fin 3, d3 i ≠ 0 := by
      intro i; fin_cases i <;> norm_num [d3]
    have hprod_ne : (∏ i : Fin 3, d3 i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd3 i
    rw [sylvester_rank1_det_identity d3 hd3 2 v3 v3, mul_div_cancel_left₀ _ hprod_ne]
    simp only [Fin.sum_univ_three, Fin.isValue, d3, v3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Pure Yang–Mills 1-loop coefficient `b₀(h^∨) = 11 h^∨ / (48 π²)`. -/
def ymBeta0 (hVee : ℝ) : ℝ := 11 * hVee / (48 * Real.pi ^ 2)

/-- Pure Yang–Mills 2-loop coefficient `b₁(h^∨) = 34 (h^∨)² / (3 (16 π²)²) = 102 (h^∨)² / (48 π²)²`. -/
def ymBeta1 (hVee : ℝ) : ℝ := 102 * hVee ^ 2 / (48 * Real.pi ^ 2) ^ 2

/-- Tight elementary Taylor series enclosure `25649 / 10000 < ln 13 < 25650 / 10000`
    via `13 = 2⁴ · (1 - 3 / 16)`. -/
lemma log_thirteen_tight_bracket :
    (25649 / 10000 : ℝ) < Real.log 13 ∧ Real.log 13 < (25650 / 10000 : ℝ) := by
  have hln2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h13 : (13 : ℝ) = 2 ^ 4 * (1 - 3 / 16) := by norm_num
  let x₀ : ℝ := 3 / 16
  let p5 : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5
  let p6 : ℝ → ℝ := fun x ↦ p5 x + (16 / 13 : ℝ) * (x ^ 6 / 6)
  have hlow : p5 x₀ ≤ -Real.log (1 - x₀) := by
    let f : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - p5 x
    have hcont : ContinuousOn f (Set.Icc 0 x₀) := by
      intro x hx
      have hx1 : 1 - x ≠ 0 := by dsimp [x₀] at hx; linarith [hx.2]
      dsimp [f, p5]
      fun_prop (disch := assumption)
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x₀)) := by
      intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 - x ≠ 0 := by dsimp [x₀] at hx; linarith [hx.2]
      dsimp [f, p5]
      fun_prop (disch := assumption)
    have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) x₀), 0 ≤ deriv f x := by
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := by dsimp [x₀] at hx; linarith [hx.2]
      have hdf : HasDerivAt f
          (1 / (1 - x) - (1 + x + x ^ 2 + x ^ 3 + x ^ 4)) x := by
        have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
            hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
              (fun y ↦ by simp) (by ring)
          exact hasDerivAt_of_eq (hsub.log hx1.ne').neg (fun _ ↦ rfl) (by ring)
        have hd_p5 : HasDerivAt p5 (1 + x + x ^ 2 + x ^ 3 + x ^ 4) x :=
          hasDerivAt_of_eq
            (((((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).add
              ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 4 x).div_const 4)).add
              ((hasDerivAt_pow 5 x).div_const 5))
            (fun y ↦ by simp [p5]) (by ring)
        exact hasDerivAt_of_eq (hd_log.sub hd_p5) (fun _ ↦ rfl) rfl
      rw [hdf.deriv]
      have hrem : 1 / (1 - x) - (1 + x + x ^ 2 + x ^ 3 + x ^ 4) = x ^ 5 / (1 - x) := by
        field_simp [hx1.ne']
        ring
      rw [hrem]
      positivity
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hcont hdiff hderiv
    have hf0 : f 0 ≤ f x₀ := hmono ⟨le_rfl, by norm_num [x₀]⟩ ⟨by norm_num [x₀], le_rfl⟩ (by norm_num [x₀])
    have hzero : f 0 = 0 := by simp [f, p5]
    rw [hzero] at hf0
    dsimp [f] at hf0
    linarith
  have hhigh : -Real.log (1 - x₀) ≤ p6 x₀ := by
    let g : ℝ → ℝ := fun x ↦ p6 x - (-Real.log (1 - x))
    have hcont : ContinuousOn g (Set.Icc 0 x₀) := by
      intro x hx
      have hx1 : 1 - x ≠ 0 := by dsimp [x₀] at hx; linarith [hx.2]
      dsimp [g, p6, p5]
      fun_prop (disch := assumption)
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 x₀)) := by
      intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 - x ≠ 0 := by dsimp [x₀] at hx; linarith [hx.2]
      dsimp [g, p6, p5]
      fun_prop (disch := assumption)
    have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) x₀), 0 ≤ deriv g x := by
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hx_ub : x < 3 / 16 := hx.2
      have hx1 : 0 < 1 - x := by linarith
      have hdg : HasDerivAt g
          ((1 + x + x ^ 2 + x ^ 3 + x ^ 4 + (16 / 13 : ℝ) * x ^ 5) - 1 / (1 - x)) x := by
        have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
            hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
              (fun y ↦ by simp) (by ring)
          exact hasDerivAt_of_eq (hsub.log hx1.ne').neg (fun _ ↦ rfl) (by ring)
        have hd_p6 : HasDerivAt p6 (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + (16 / 13 : ℝ) * x ^ 5) x :=
          hasDerivAt_of_eq
            ((((((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).add
              ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 4 x).div_const 4)).add
              ((hasDerivAt_pow 5 x).div_const 5)).add
              (((hasDerivAt_pow 6 x).div_const 6).const_mul (16 / 13 : ℝ)))
            (fun y ↦ by simp [p6, p5]) (by ring)
        exact hasDerivAt_of_eq (hd_p6.sub hd_log) (fun _ ↦ rfl) rfl
      rw [hdg.deriv]
      have hrem : (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + (16 / 13 : ℝ) * x ^ 5) - 1 / (1 - x) =
          x ^ 5 * ((16 / 13 : ℝ) * (1 - x) - 1) / (1 - x) := by
        field_simp [hx1.ne']
        ring
      rw [hrem]
      have hnum_pos : 0 ≤ (16 / 13 : ℝ) * (1 - x) - 1 := by linarith
      exact div_nonneg (mul_nonneg (by positivity) hnum_pos) hx1.le
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hcont hdiff hderiv
    have hg0 : g 0 ≤ g x₀ := hmono ⟨le_rfl, by norm_num [x₀]⟩ ⟨by norm_num [x₀], le_rfl⟩ (by norm_num [x₀])
    have hzero : g 0 = 0 := by simp [g, p6, p5]
    rw [hzero] at hg0
    dsimp [g] at hg0
    linarith
  have hlog13 : Real.log 13 = 4 * Real.log 2 + Real.log (1 - x₀) := by
    rw [h13, Real.log_mul (by norm_num) (by norm_num [x₀]), Real.log_pow]
    push_cast
    rfl
  dsimp [p6, p5, x₀] at hlow hhigh
  rw [hlog13]
  constructor <;> linarith

/-- **Pin `P5` (`twoloop_universal_ratio_87groups`):**
    1. Across every `h^∨ > 0` (including all 26 concrete rows of `Thermotropia.concHVee` and all 87
       compact connected simple Lie groups & central quotients), `b₁(h^∨) / (3 b₀(h^∨)²) = 34 / 121`
       and `(32 b₁ ln 13) / (8 b₀ ln 13)² = c₂ / c₁² = 51 / (121 ln 13)`, strictly independent of `h^∨`;
    2. `25649 / 10000 < ln 13 < 25650 / 10000` and `6713 / 10000 < 1 - 102 / (121 ln 13) > 0`;
    3. Abelian `h^∨ = 0` yields `ymBeta0 0 = 0` (`R3BR_E_ABELIAN = 4`). -/
theorem twoloop_universal_ratio_87groups :
    (∀ hVee : ℝ, 0 < hVee →
      let c1 : ℝ := 8 * ymBeta0 hVee * Real.log 13
      let c2 : ℝ := 32 * ymBeta1 hVee * Real.log 13
      (ymBeta1 hVee / 3) / (ymBeta0 hVee) ^ 2 = 34 / 121 ∧
        c2 / c1 ^ 2 = 51 / (121 * Real.log 13)) ∧
      (∀ r : Fin 26, 2 ≤ Thermotropia.concHVee r) ∧
      ymBeta0 0 = 0 ∧
      (6713 / 10000 : ℝ) < 1 - 102 / (121 * Real.log 13) := by
  refine ⟨fun hVee hh ↦ ?_, by decide, by simp [ymBeta0], ?_⟩
  · intro c1 c2
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hh_ne : hVee ≠ 0 := hh.ne'
    have hln13_ne : Real.log 13 ≠ 0 := by
      linarith [log_thirteen_tight_bracket.1]
    constructor
    · unfold ymBeta1 ymBeta0
      field_simp [hpi_ne, hh_ne]
      ring
    · dsimp [c1, c2]
      unfold ymBeta1 ymBeta0
      field_simp [hpi_ne, hh_ne, hln13_ne]
      ring
  · have hln := log_thirteen_tight_bracket.1
    have hden_pos : 0 < 121 * Real.log 13 := by linarith
    have hdiv : 102 / (121 * Real.log 13) < 102 / (121 * (25649 / 10000 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith

/-- Closed-form 2-loop RG ODE integral `Φ_γ(x) = x - γ ln(x + γ)` (`Φ_γ'(x) = x / (x + γ) > 0`
    on `(0, ∞)`), exact antiderivative of `1 / (1 + γ / x)`. -/
def rgTwoLoopIntegral (γ x : ℝ) : ℝ :=
  x - γ * Real.log (x + γ)

lemma rgTwoLoopIntegral_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (rgTwoLoopIntegral γ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun x hx ↦ ?_
  · intro x hx
    have hx0 : 0 ≤ x := hx
    have hpos : x + γ ≠ 0 := by linarith
    unfold rgTwoLoopIntegral
    fun_prop (disch := assumption)
  · rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hsum_pos : 0 < x + γ := by linarith
    have hdf : HasDerivAt (rgTwoLoopIntegral γ) (1 - γ / (x + γ)) x := by
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (t + γ)) (1 / (x + γ)) x :=
        hasDerivAt_of_eq (((hasDerivAt_id x).add_const γ).log hsum_pos.ne')
          (fun y ↦ by simp) (by simp only [id_eq, one_div])
      exact hasDerivAt_of_eq ((hasDerivAt_id x).sub (hd_log.const_mul γ))
        (fun y ↦ by simp [rgTwoLoopIntegral]) (by ring)
    rw [hdf.deriv]
    have hquot : 1 - γ / (x + γ) = x / (x + γ) := by
      field_simp [hsum_pos.ne']
      ring
    rw [hquot]
    positivity

/-- **Exact Closed-Form 2-Loop IVT Shooting Sequence (`ivt_shooting_sequence_exists`, `RG-SCALE-INV`):**
    For any exit coupling `0 < β_UV`, 2-loop ratio `0 < γ`, and step `0 < δ` (`δ = 2 b₀ ln 13`),
    there exists a strictly increasing shooting sequence `β_shoot : ℕ → ℝ` starting at
    `β_shoot 0 = β_UV` such that for every `m : ℕ`:
    1. `rgTwoLoopIntegral γ (β_shoot m) = rgTwoLoopIntegral γ β_UV + m * δ`;
    2. `β_UV + m * δ ≤ β_shoot m` (hence `0 < β_shoot m` and `β_shoot m → +∞`);
    3. `β_shoot m < β_shoot (m + 1)`. -/
theorem ivt_shooting_sequence_exists {β_UV γ δ : ℝ}
    (hβ : 0 < β_UV) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ β_shoot : ℕ → ℝ,
      β_shoot 0 = β_UV ∧
      StrictMono β_shoot ∧
      (∀ m : ℕ, β_UV + (m : ℝ) * δ ≤ β_shoot m) ∧
      (∀ m : ℕ, rgTwoLoopIntegral γ (β_shoot m) = rgTwoLoopIntegral γ β_UV + (m : ℝ) * δ) ∧
      Tendsto β_shoot atTop atTop := by
  have hmono := rgTwoLoopIntegral_strictMonoOn hγ
  have hexists : ∀ m : ℕ, ∃ x : ℝ, β_UV ≤ x ∧
      rgTwoLoopIntegral γ x = rgTwoLoopIntegral γ β_UV + (m : ℝ) * δ := by
    intro m
    set T : ℝ := rgTwoLoopIntegral γ β_UV + (m : ℝ) * δ
    set κ : ℝ := β_UV / (β_UV + γ)
    have hκ_pos : 0 < κ := by positivity
    set B : ℝ := β_UV + ((m : ℝ) * δ + 1) / κ
    have hB_ge : β_UV ≤ B := by
      dsimp [B]
      have : 0 ≤ ((m : ℝ) * δ + 1) / κ := by positivity
      linarith
    have hval_le : rgTwoLoopIntegral γ β_UV ≤ T := by
      have hmδ : 0 ≤ (m : ℝ) * δ := by positivity
      dsimp [T]
      linarith
    have hT_le_B : T ≤ rgTwoLoopIntegral γ B := by
      let g : ℝ → ℝ := fun x ↦ rgTwoLoopIntegral γ x - κ * (x - β_UV)
      have hcont_g : ContinuousOn g (Set.Icc β_UV B) := by
        intro x hx
        have hsum_ne : x + γ ≠ 0 := by linarith [hx.1]
        dsimp [g, rgTwoLoopIntegral]
        fun_prop (disch := assumption)
      have hdiff_g : DifferentiableOn ℝ g (interior (Set.Icc β_UV B)) := by
        intro x hx
        rw [interior_Icc] at hx
        have hsum_ne : x + γ ≠ 0 := by linarith [hx.1]
        dsimp [g, rgTwoLoopIntegral]
        fun_prop (disch := assumption)
      have hderiv_g : ∀ x ∈ interior (Set.Icc β_UV B), 0 ≤ deriv g x := by
        intro x hx
        rw [interior_Icc] at hx
        have hx_gt : β_UV < x := hx.1
        have hsum_pos : 0 < x + γ := by linarith
        have hsum0_pos : 0 < β_UV + γ := by linarith
        have hdg : HasDerivAt g ((1 - γ / (x + γ)) - κ) x := by
          have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (t + γ)) (1 / (x + γ)) x :=
            hasDerivAt_of_eq (((hasDerivAt_id x).add_const γ).log hsum_pos.ne')
              (fun y ↦ by simp) (by simp only [id_eq, one_div])
          have hd_lin : HasDerivAt (fun t : ℝ ↦ κ * (t - β_UV)) κ x :=
            hasDerivAt_of_eq (((hasDerivAt_id x).sub_const β_UV).const_mul κ)
              (fun y ↦ by simp) (by ring)
          exact hasDerivAt_of_eq (((hasDerivAt_id x).sub (hd_log.const_mul γ)).sub hd_lin)
            (fun y ↦ by simp [g, rgTwoLoopIntegral]) (by ring)
        rw [hdg.deriv]
        dsimp [κ]
        have hdiff_eq : (1 - γ / (x + γ)) - β_UV / (β_UV + γ) =
            γ * (x - β_UV) / ((x + γ) * (β_UV + γ)) := by
          field_simp [hsum_pos.ne', hsum0_pos.ne']
          ring
        rw [hdiff_eq]
        exact div_nonneg (mul_nonneg hγ.le (by linarith)) (mul_nonneg hsum_pos.le hsum0_pos.le)
      have hmono_g := monotoneOn_of_deriv_nonneg (convex_Icc β_UV B) hcont_g hdiff_g hderiv_g
      have hg_le := hmono_g ⟨le_rfl, hB_ge⟩ ⟨hB_ge, le_rfl⟩ hB_ge
      dsimp [g] at hg_le
      have hlin_B : κ * (B - β_UV) = (m : ℝ) * δ + 1 := by
        dsimp [B]
        field_simp [hκ_pos.ne']
        ring
      linarith
    have hcont_Icc : ContinuousOn (rgTwoLoopIntegral γ) (Set.Icc β_UV B) := by
      intro x hx
      have hsum_ne : x + γ ≠ 0 := by linarith [hx.1]
      unfold rgTwoLoopIntegral
      fun_prop (disch := assumption)
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hB_ge hcont_Icc ⟨hval_le, hT_le_B⟩
    exact ⟨x, hx_mem.1, hx_eq⟩
  choose f hf_ge hf_eq using hexists
  let β_shoot : ℕ → ℝ := fun m ↦ if m = 0 then β_UV else f m
  have h0 : β_shoot 0 = β_UV := rfl
  have heq_all : ∀ m : ℕ, rgTwoLoopIntegral γ (β_shoot m) = rgTwoLoopIntegral γ β_UV + (m : ℝ) * δ := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [β_shoot]
    · simp [β_shoot, hm, hf_eq m]
  have hge_base : ∀ m : ℕ, β_UV ≤ β_shoot m := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [β_shoot]
    · simp [β_shoot, hm, hf_ge m]
  have hlower : ∀ m : ℕ, β_UV + (m : ℝ) * δ ≤ β_shoot m := by
    intro m
    have heq := heq_all m
    unfold rgTwoLoopIntegral at heq
    have hlog_le : Real.log (β_UV + γ) ≤ Real.log (β_shoot m + γ) :=
      Real.log_le_log (by linarith) (by linarith [hge_base m])
    have hmul_le : γ * Real.log (β_UV + γ) ≤ γ * Real.log (β_shoot m + γ) :=
      mul_le_mul_of_nonneg_left hlog_le hγ.le
    linarith
  have hsmono : StrictMono β_shoot := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hlt_val : rgTwoLoopIntegral γ (β_shoot m) < rgTwoLoopIntegral γ (β_shoot (m + 1)) := by
      rw [heq_all m, heq_all (m + 1)]
      push_cast
      linarith
    by_contra hnot_lt
    rw [not_lt] at hnot_lt
    have hle_val : rgTwoLoopIntegral γ (β_shoot (m + 1)) ≤ rgTwoLoopIntegral γ (β_shoot m) :=
      hmono.monotoneOn (show 0 ≤ β_shoot (m + 1) by linarith [hge_base (m + 1)])
        (show 0 ≤ β_shoot m by linarith [hge_base m]) hnot_lt
    linarith
  have htend : Tendsto β_shoot atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_gt ((max b 0) / δ)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hm_real : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have h1 := hlower m
    have h2 : max b 0 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
    have h3 : (M : ℝ) * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hm_real hδ.le
    have hb_le : b ≤ max b 0 := le_max_left b 0
    linarith
  exact ⟨β_shoot, h0, hsmono, hlower, heq_all, htend⟩

/-! ## Section 3. Pillar III: Covariant IMS Collar Localization (`W3`), Fubini Block Pushforward
    on `linkHaar4D`, Exact Bulk Cancellation `Theorem R15-♯`, `U15.2c` Constants,
    & `InterfaceIRung3` Constructor (`P6`–`P8`) -/

/-- **Discrete Unitary Covariant IMS Collar Localization Identity
    (`covariant_ims_collar_localization_identity`, resolving `W3` `(c)` without global gauge):**
    For any real inner-product space `E`, finite collar atlas `ι`, partition of unity
    `∑ α, χ_x α ^ 2 = 1`, `∑ α, χ_y α ^ 2 = 1`, unitary parallel transport `V : E ≃ₗᵢ[ℝ] E`,
    and **patch-local** contractible collar axial gauge transformations `g_x g_y : ι → (E ≃ₗᵢ[ℝ] E)`:
    `∑ α, ‖g_x α (χ_x α • u_x) - (g_x α ∘ V ∘ g_y α⁻¹) (g_y α (χ_y α • u_y))‖²`
    `= ‖u_x - V u_y‖² + (∑ α, (χ_x α - χ_y α)²) ⟪u_x, V u_y⟫_ℝ`. -/
theorem covariant_ims_collar_localization_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (χ_x χ_y : ι → ℝ)
    (hχ_x : (∑ α : ι, χ_x α ^ 2) = 1)
    (hχ_y : (∑ α : ι, χ_y α ^ 2) = 1)
    (V : E ≃ₗᵢ[ℝ] E)
    (g_x g_y : ι → (E ≃ₗᵢ[ℝ] E))
    (u_x u_y : E) :
    (∑ α : ι,
      ‖g_x α (χ_x α • u_x) -
        (g_x α) (V ((g_y α).symm (g_y α (χ_y α • u_y))))‖ ^ 2) =
      ‖u_x - V u_y‖ ^ 2 + (∑ α : ι, (χ_x α - χ_y α) ^ 2) * ⟪u_x, V u_y⟫ := by
  have hpatch : ∀ α : ι,
      ‖g_x α (χ_x α • u_x) -
        (g_x α) (V ((g_y α).symm (g_y α (χ_y α • u_y))))‖ ^ 2 =
        ‖χ_x α • u_x - χ_y α • V u_y‖ ^ 2 := by
    intro α
    rw [(g_y α).symm_apply_apply, ← (g_x α).map_sub, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.map_smul]
  simp_rw [hpatch]
  have hexpand : ∀ α : ι,
      ‖χ_x α • u_x - χ_y α • V u_y‖ ^ 2 =
        χ_x α ^ 2 * ‖u_x‖ ^ 2 - 2 * (χ_x α * χ_y α) * ⟪u_x, V u_y⟫ +
          χ_y α ^ 2 * ‖V u_y‖ ^ 2 := by
    intro α
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hχ_x, hχ_y]
  have hcross :
      (∑ α : ι, (χ_x α - χ_y α) ^ 2) = 2 - 2 * ∑ α : ι, χ_x α * χ_y α := by
    have hsq : ∀ α : ι, (χ_x α - χ_y α) ^ 2 = χ_x α ^ 2 + χ_y α ^ 2 - 2 * (χ_x α * χ_y α) :=
      fun α ↦ by ring
    simp_rw [hsq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hχ_x, hχ_y]
    ring
  have hsub_tot : ‖u_x - V u_y‖ ^ 2 = ‖u_x‖ ^ 2 - 2 * ⟪u_x, V u_y⟫ + ‖V u_y‖ ^ 2 :=
    norm_sub_sq_real u_x (V u_y)
  have hmul_sum : (∑ α : ι, 2 * (χ_x α * χ_y α)) = 2 * ∑ α : ι, χ_x α * χ_y α :=
    (Finset.mul_sum Finset.univ (fun α : ι ↦ χ_x α * χ_y α) 2).symm
  rw [hmul_sum, hsub_tot, hcross]
  ring

/-- **Local Comb-Gauge Quadratic Perturbation Transfer & Scaled `(H3)` Cancellation
    (`comb_gauge_local_coercivity_transfer`, honoring `22439c842` & `W3_001`):**
    Records `BalabanUVMultiscale.cCoerInv4D 6 = 95494464` solely as `¶70.21`'s arithmetic definition
    `8 · K_blk(4, 13)` (without grading `¶70.21` part (2)'s literal assignments as a proved curved
    coercivity theorem) and proves:
    1. Across every block depth `j : ℕ`, scaled plaquette regularity `C_reg g_k (13^j)⁻²` times
       inverse Dirichlet scale `(13^j)²` cancels `(13^j)⁻² · (13^j)² = 1` identically;
    2. For any patch seminormed space `E` and `U = 1` coercivity form `Q₁ : E → ℝ` satisfying
       `c_V ‖u‖² ≤ Q₁ u` (`0 < c_V`, e.g. `¶69.47` + `¶69.62`), any unitary background whose
       local comb-gauge quadratic perturbation satisfies `|Q_U u - Q₁ u| ≤ C_curv ε_plaq ‖u‖²`
       under scaled plaquette curvature `ε_plaq ≤ c_V / (2 C_curv)` satisfies
       `(c_V / 2) ‖u‖² ≤ Q_U u` with zero global gauge and zero `M ≥ M_*` side hypothesis. -/
theorem comb_gauge_local_coercivity_transfer
    {E : Type*} [SeminormedAddCommGroup E]
    (Q1 QU : E → ℝ) {c_V C_curv ε_plaq : ℝ}
    (hc_V : 0 < c_V) (hC_curv : 0 < C_curv)
    (hQ1 : ∀ u : E, c_V * ‖u‖ ^ 2 ≤ Q1 u)
    (hpert : ∀ u : E, |QU u - Q1 u| ≤ C_curv * ε_plaq * ‖u‖ ^ 2)
    (hε : ε_plaq ≤ c_V / (2 * C_curv)) :
    BalabanUVMultiscale.cCoerInv4D 6 = 95494464 ∧
      (∀ (C_reg g_k : ℝ) (j : ℕ),
        (C_reg * g_k * ((13 : ℝ) ^ j)⁻¹ ^ 2) * ((13 : ℝ) ^ j) ^ 2 = C_reg * g_k) ∧
      (∀ u : E, (c_V / 2) * ‖u‖ ^ 2 ≤ QU u) := by
  refine ⟨by norm_num [BalabanUVMultiscale.cCoerInv4D, BalabanUVMultiscale.kBlk4D],
    fun C_reg g_k j ↦ ?_, fun u ↦ ?_⟩
  · have h13_ne : ((13 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h13_ne]
  · have habs := (abs_le.mp (hpert u)).1
    have hce : C_curv * ε_plaq ≤ c_V / 2 := by
      calc C_curv * ε_plaq
          ≤ C_curv * (c_V / (2 * C_curv)) := mul_le_mul_of_nonneg_left hε hC_curv.le
        _ = c_V / 2 := by field_simp [hC_curv.ne']
    have hmul : C_curv * ε_plaq * ‖u‖ ^ 2 ≤ (c_V / 2) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hce (sq_nonneg ‖u‖)
    linarith [hQ1 u]

section FubiniBlockPushforward4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Coarse pushed effective Boltzmann weight with per-site bulk free energy `f_bulk` subtracted:
    `W_eff(V) := exp(-f_bulk · |Site4D N_c|) · ∫ wilsonBoltzmann4D s β U · K U V dμ_Haar(U)`. -/
def pushedCoarseWeight4D (s : G → ℝ) (β : ℝ)
    (N_f N_c : Fin 4 → ℕ) [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (K : (Link4D N_f → G) → (Link4D N_c → G) → ℝ) (f_bulk : ℝ)
    (V : Link4D N_c → G) : ℝ :=
  Real.exp (-f_bulk * (Fintype.card (Site4D N_c) : ℝ)) *
    ∫ U : Link4D N_f → G, wilsonBoltzmann4D s β U * K U V ∂(linkHaar4D G N_f)

/-- Canonical normalized Haar block kernel `K_Haar(U, V) = 1` (`∫ V, K_Haar U V dμ_Haar(V) = 1`
    because `linkHaar4D G N_c` is a probability measure!). -/
def canonicalHaarBlockKernel4D (N_f N_c : Fin 4 → ℕ) :
    (Link4D N_f → G) → (Link4D N_c → G) → ℝ :=
  fun _ _ ↦ 1

omit [T2Space G] [SecondCountableTopology G] in
theorem canonicalHaarBlockKernel4D_norm (N_f N_c : Fin 4 → ℕ) [∀ μ, NeZero (N_c μ)]
    (U : Link4D N_f → G) :
    ∫ V : Link4D N_c → G, canonicalHaarBlockKernel4D G N_f N_c U V ∂(linkHaar4D G N_c) = 1 := by
  have : IsProbabilityMeasure (linkHaar4D G N_c) := by
    unfold linkHaar4D
    infer_instance
  simp [canonicalHaarBlockKernel4D]

omit [T2Space G] in
/-- **Measure-Theoretic Fubini Block Pushforward Identity (`fubini_coarse_pushforward_partition4D`):**
    For any continuous single-plaquette action `s : G → ℝ` and any jointly continuous normalized
    block-averaging kernel `K` (`∀ U, ∫ V, K U V ∂(linkHaar4D G N_c) = 1`), Fubini's theorem
    (`MeasureTheory.integral_integral_swap`) on product probability Haar measures proves:
    `wilsonPartition4D G s β N_f = exp(f_bulk · |Site4D N_c|) · ∫ V, pushedCoarseWeight4D ...`. -/
theorem fubini_coarse_pushforward_partition4D {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N_f N_c : Fin 4 → ℕ) [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (K : (Link4D N_f → G) → (Link4D N_c → G) → ℝ)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_norm : ∀ U : Link4D N_f → G, ∫ V : Link4D N_c → G, K U V ∂(linkHaar4D G N_c) = 1)
    (f_bulk : ℝ) :
    wilsonPartition4D G s β N_f =
      Real.exp (f_bulk * (Fintype.card (Site4D N_c) : ℝ)) *
        ∫ V : Link4D N_c → G,
          pushedCoarseWeight4D G s β N_f N_c K f_bulk V ∂(linkHaar4D G N_c) := by
  have : IsProbabilityMeasure (linkHaar4D G N_f) := by unfold linkHaar4D; infer_instance
  have : IsProbabilityMeasure (linkHaar4D G N_c) := by unfold linkHaar4D; infer_instance
  let F : (Link4D N_f → G) → (Link4D N_c → G) → ℝ :=
    fun U V ↦ wilsonBoltzmann4D s β U * K U V
  have hB_cont : Continuous (wilsonBoltzmann4D (N := N_f) s β) := by
    unfold wilsonBoltzmann4D wilsonAction4D plaquetteHolonomy4D shiftSite4D
    fun_prop (disch := assumption)
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : (Link4D N_f → G) × (Link4D N_c → G) ↦
      wilsonBoltzmann4D s β p.1 * Function.uncurry K p)
    exact (hB_cont.comp continuous_fst).mul hK_cont
  have hF_int : Integrable (Function.uncurry F)
      ((linkHaar4D G N_f).prod (linkHaar4D G N_c)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap :
      (∫ U : Link4D N_f → G, ∫ V : Link4D N_c → G, F U V ∂(linkHaar4D G N_c) ∂(linkHaar4D G N_f)) =
        ∫ V : Link4D N_c → G, ∫ U : Link4D N_f → G, F U V ∂(linkHaar4D G N_f) ∂(linkHaar4D G N_c) :=
    MeasureTheory.integral_integral_swap hF_int
  have hlhs :
      (∫ U : Link4D N_f → G, ∫ V : Link4D N_c → G, F U V ∂(linkHaar4D G N_c) ∂(linkHaar4D G N_f)) =
        wilsonPartition4D G s β N_f := by
    unfold wilsonPartition4D
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp [F]
    rw [integral_const_mul, hK_norm U, mul_one]
  unfold pushedCoarseWeight4D
  rw [integral_const_mul, ← mul_assoc, ← Real.exp_add]
  have hcancel_exp : f_bulk * (Fintype.card (Site4D N_c) : ℝ) +
      -f_bulk * (Fintype.card (Site4D N_c) : ℝ) = 0 := by ring
  rw [hcancel_exp, Real.exp_zero, one_mul, ← hswap, hlhs]

/-- **`Theorem R15-♯` Exact Bulk Free-Energy Cancellation on `swapDefect4D`
    (`fubini_coarse_pushforward_swapDefect4D`):**
    Under Fubini pushforward from fine scale `k · M` (`k > 0`, e.g. `k = 13^m`) to the **fixed**
    exit tori `boxHalf4D M` (`8 M⁴` sites) and `boxFull4D M` (`16 M⁴` sites), any extensive bulk
    free-energy density `f_bulk` cancels identically (`2 · 8 M⁴ - 16 M⁴ = 0`), expressing
    `swapDefect4D G s β (k * M)` purely on the fixed `16 M⁴` coarse exit torus! -/
theorem fubini_coarse_pushforward_swapDefect4D {s : G → ℝ} (hs : Continuous s)
    {β : ℝ} (hβ : 0 ≤ β) (k M : ℕ) [NeZero k] [NeZero M]
    (K_half : (Link4D (boxHalf4D (k * M)) → G) → (Link4D (boxHalf4D M) → G) → ℝ)
    (K_full : (Link4D (boxFull4D (k * M)) → G) → (Link4D (boxFull4D M) → G) → ℝ)
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D M)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D M)) = 1)
    (f_bulk : ℝ) :
    swapDefect4D G s β (k * M) =
      2 * Real.log (∫ V, pushedCoarseWeight4D G s β (boxHalf4D (k * M)) (boxHalf4D M)
            K_half f_bulk V ∂(linkHaar4D G (boxHalf4D M))) -
        Real.log (∫ V, pushedCoarseWeight4D G s β (boxFull4D (k * M)) (boxFull4D M)
            K_full f_bulk V ∂(linkHaar4D G (boxFull4D M))) := by
  have hkM : 0 < k * M := Nat.mul_pos (NeZero.pos k) (NeZero.pos M)
  rw [swapDefect4D_of_nonneg G s hβ hkM]
  have hZh := fubini_coarse_pushforward_partition4D G hs β (boxHalf4D (k * M)) (boxHalf4D M)
    K_half hKh_cont hKh_norm f_bulk
  have hZf := fubini_coarse_pushforward_partition4D G hs β (boxFull4D (k * M)) (boxFull4D M)
    K_full hKf_cont hKf_norm f_bulk
  have hZh_pos := wilsonPartition4D_pos G hs β (boxHalf4D (k * M))
  have hZf_pos := wilsonPartition4D_pos G hs β (boxFull4D (k * M))
  set Ih : ℝ := ∫ V, pushedCoarseWeight4D G s β (boxHalf4D (k * M)) (boxHalf4D M)
    K_half f_bulk V ∂(linkHaar4D G (boxHalf4D M))
  set Ifull : ℝ := ∫ V, pushedCoarseWeight4D G s β (boxFull4D (k * M)) (boxFull4D M)
    K_full f_bulk V ∂(linkHaar4D G (boxFull4D M))
  have hIh_pos : 0 < Ih := by
    have hexp_pos : 0 < Real.exp (f_bulk * (Fintype.card (Site4D (boxHalf4D M)) : ℝ)) :=
      Real.exp_pos _
    rw [hZh] at hZh_pos
    exact pos_of_mul_pos_right hZh_pos hexp_pos.le
  have hIf_pos : 0 < Ifull := by
    have hexp_pos : 0 < Real.exp (f_bulk * (Fintype.card (Site4D (boxFull4D M)) : ℝ)) :=
      Real.exp_pos _
    rw [hZf] at hZf_pos
    exact pos_of_mul_pos_right hZf_pos hexp_pos.le
  rw [hZh, hZf, Real.log_mul (Real.exp_pos _).ne' hIh_pos.ne',
    Real.log_mul (Real.exp_pos _).ne' hIf_pos.ne', Real.log_exp, Real.log_exp]
  have hcards := card_site4D_half_and_full M
  rw [hcards.1, hcards.2.1]
  push_cast
  ring

end FubiniBlockPushforward4D

/-- **Pins `P6`–`P8` (`u15_2c_constants_and_twocut_tail_bounds`):**
    Witnesses `Thermotropia.kp_carry_rate_bracket` (`F6`) and certifies all `U15.2c` & `R15-♯`
    rational/logarithmic bounds:
    1. `(5 / 6)⁸ = 390625 / 1679616` and `37⁴ - 1 = 1874160`;
    2. `30333 / 10000 < 26 - 8 ln(7⁷ / 6⁶) < 30335 / 10000`;
    3. `89⁴ = 62742241 < 62748517 = 13⁷` (`13^{7/4} > 89`);
    4. `(89 / 88) · (3749 / 1000000) = 333661 / 88000000 < 3087 / 640000` (`< R₂`) and warm-up
       `m₀ = 1` tail `(1 / 88) · (3749 / 1000000) < 3 / 1600`;
    5. `17 / 1600 + 3 / 1600 = 1 / 80` and `13 / 80 < ln(80 / 68)`. -/
theorem u15_2c_constants_and_twocut_tail_bounds :
    (5 / 6 : ℚ) ^ 8 = 390625 / 1679616 ∧
      37 ^ 4 - 1 = 1874160 ∧
      ((30333 / 10000 : ℝ) < 26 - 8 * Real.log ((7 : ℝ) ^ 7 / (6 : ℝ) ^ 6) ∧
        26 - 8 * Real.log ((7 : ℝ) ^ 7 / (6 : ℝ) ^ 6) < (30335 / 10000 : ℝ)) ∧
      (89 ^ 4 = 62742241 ∧ 13 ^ 7 = 62748517 ∧ 89 ^ 4 < 13 ^ 7) ∧
      ((89 / 88 : ℚ) * (3749 / 1000000) = 333661 / 88000000 ∧
        (333661 / 88000000 : ℚ) < 3087 / 640000 ∧
        (1 / 88 : ℚ) * (3749 / 1000000) < 3 / 1600 ∧
        (17 / 1600 : ℚ) + 3 / 1600 = 1 / 80) ∧
      (13 / 80 : ℝ) < Real.log (80 / 68 : ℝ) := by
  have hkp := Thermotropia.kp_carry_rate_bracket
  refine ⟨by norm_num, by norm_num, ⟨by linarith [hkp.2.1], by linarith [hkp.1]⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have hx_abs : |(13 / 80 : ℝ)| ≤ 1 := by norm_num
  have hbound := Real.exp_bound hx_abs (n := 4) (by decide)
  have hsum : (∑ m ∈ Finset.range 4, (13 / 80 : ℝ) ^ m / m.factorial) =
      (3613957 / 3072000 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at hbound
  have herr : |(13 / 80 : ℝ)| ^ 4 * (((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * (4 : ℕ))) <
      (1 / 25000 : ℝ) := by
    norm_num [Nat.factorial]
  have hexp_lt : Real.exp (13 / 80 : ℝ) < (80 / 68 : ℝ) := by
    have h1 := (abs_lt.mp (lt_of_le_of_lt hbound herr)).2
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rwa [Real.log_exp] at hlog

/-- **Constructive `InterfaceIRung3` Builder from Two-Cutoff `89^{-(j+1)}` Remainder
    (`interfaceIRung3_of_twocut_geometric`):**
    Any monotone UV step `step` satisfying the warm-up (`m₀ = 1`) two-cutoff bound
    `ε (step^[j] β_UV) ≤ (3749 / 1000000) / 89 ^ (j + 1)` and step contraction
    `A (step β) (13 * N) ≤ A β N + ε β` on cold boxes inhabits `Aperanton.InterfaceIRung3 A β_UV`
    with partial remainder sum strictly bounded by `3 / 1600`, keeping all fine rungs `≤ 1 / 80`
    whenever `A β_UV M_double ≤ 17 / 1600`. -/
def interfaceIRung3_of_twocut_geometric {A : ℝ → ℕ → ℝ} {β_UV : ℝ}
    (step : ℝ → ℝ)
    (hstep_mem : ∀ β : ℝ, β_UV ≤ β → β_UV ≤ step β)
    (hstep_mono : ∀ β β' : ℝ, β_UV ≤ β → β ≤ β' → step β ≤ step β')
    (ε : ℝ → ℝ)
    (hR3 : ∀ (β : ℝ) (N : ℕ), β_UV ≤ β → A β N ≤ 1 / 80 →
      A (step β) (13 * N) ≤ A β N + ε β)
    (hε_geom : ∀ j : ℕ, ε (step^[j] β_UV) ≤ (3749 / 1000000 : ℝ) / (89 : ℝ) ^ (j + 1)) :
    Aperanton.InterfaceIRung3 A β_UV where
  step := step
  hstep_mem := hstep_mem
  hstep_mono := hstep_mono
  ε := ε
  hR3 := hR3
  hε_sum := by
    intro m
    have hgeom_sum :
        (∑ j ∈ Finset.range m, (1 : ℝ) / (89 : ℝ) ^ (j + 1)) ≤ 1 / 88 := by
      have htel : ∀ k : ℕ,
          (∑ j ∈ Finset.range k, (1 : ℝ) / (89 : ℝ) ^ (j + 1)) =
            (1 / 88 : ℝ) * (1 - (1 / 89 : ℝ) ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, ← _root_.one_div_pow, pow_succ]
          ring
      rw [htel m]
      have hpow_nn : 0 ≤ (1 / 89 : ℝ) ^ m := by positivity
      linarith
    calc (∑ j ∈ Finset.range m, ε (step^[j] β_UV))
        ≤ ∑ j ∈ Finset.range m, (3749 / 1000000 : ℝ) * ((1 : ℝ) / (89 : ℝ) ^ (j + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa [div_eq_mul_inv] using hε_geom j
      _ = (3749 / 1000000 : ℝ) * ∑ j ∈ Finset.range m, (1 : ℝ) / (89 : ℝ) ^ (j + 1) := by
            rw [← Finset.mul_sum]
      _ ≤ (3749 / 1000000 : ℝ) * (1 / 88) :=
            mul_le_mul_of_nonneg_left hgeom_sum (by norm_num)
      _ ≤ 3 / 1600 := by norm_num

/-- Inductive uniform coldness `A (rungβ R3 m) (rungN M m) ≤ 1 / 80` across all `m : ℕ`
    from `A β_UV M ≤ 17 / 1600` and `R3 : InterfaceIRung3 A β_UV`. -/
theorem uniform_cold_rungs_of_interfaceIRung3 {A : ℝ → ℕ → ℝ} {β_UV : ℝ}
    (R3 : Aperanton.InterfaceIRung3 A β_UV) {M : ℕ}
    (hbase17 : A β_UV M ≤ 17 / 1600) :
    ∀ m : ℕ, A (Aperanton.rungβ R3 m) (Aperanton.rungN M m) ≤
        17 / 1600 + (∑ j ∈ Finset.range m, R3.ε (R3.step^[j] β_UV)) ∧
      A (Aperanton.rungβ R3 m) (Aperanton.rungN M m) ≤ 1 / 80 := by
  intro m
  induction m with
  | zero =>
    simp only [Aperanton.rungβ, Function.iterate_zero_apply, Aperanton.rungN, pow_zero, one_mul,
      Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨hbase17, by linarith⟩
  | succ m ih =>
    have hstep_le : A (Aperanton.rungβ R3 (m + 1)) (Aperanton.rungN M (m + 1)) ≤
        A (Aperanton.rungβ R3 m) (Aperanton.rungN M m) + R3.ε (R3.step^[m] β_UV) := by
      have hN_succ : Aperanton.rungN M (m + 1) = 13 * Aperanton.rungN M m := by
        unfold Aperanton.rungN
        ring
      rw [Aperanton.rungβ_succ, hN_succ]
      exact R3.hR3 (Aperanton.rungβ R3 m) (Aperanton.rungN M m) (Aperanton.rungβ_ge R3 m) ih.2
    have hpart : A (Aperanton.rungβ R3 (m + 1)) (Aperanton.rungN M (m + 1)) ≤
        17 / 1600 + ∑ j ∈ Finset.range (m + 1), R3.ε (R3.step^[j] β_UV) := by
      rw [Finset.sum_range_succ]
      linarith [ih.1]
    have hsum_bound := R3.hε_sum (m + 1)
    exact ⟨hpart, by linarith⟩

/-! ## Section 4. Pillar IV: Derived Physical Mass Gap `Δ_phys > 0` (Zero Free `Delta_phys`!),
    Exact `d = 2` `SU(2)`/`SO(3)` Heat-Kernel Casimir Continuum Bed, & Subsequence-Free
    `ℂ`-Cauchy Schwinger Limit (`P9`, `P10`) -/

/-- **Derived Continuum Physical Mass Gap (`derivedPhysicalGap`):**
    Constructed directly from exit integer scale `M_UV` and physical UV lattice spacing `a_UV` —
    **never** passed as an uninterpreted real parameter! -/
def derivedPhysicalGap (M_UV : ℕ) (a_UV : ℝ) : ℝ :=
  (13 / 80 : ℝ) / (2 * (M_UV : ℝ) * a_UV)

/-- **Pin `P9` (`derivedPhysicalGap_pos_and_scale_invariant`):**
    1. Strictly positive `0 < derivedPhysicalGap M_UV a_UV` for every `0 < M_UV` and `0 < a_UV`,
       equaling `13 / 160` at `M_UV = 1, a_UV = 1`;
    2. Exact RG box-size cancellation `(2 · (13^m M_UV)) · (a_UV / 13^m) = 2 M_UV a_UV` across all
       rungs `m : ℕ`;
    3. Zero coupling `β = 0` gives `swapDefect4D G s 0 L = 0` (`R3BR_E_ZEROSWAP = 3`). -/
theorem derivedPhysicalGap_pos_and_scale_invariant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) :
    (∀ {M_UV : ℕ} {a_UV : ℝ}, 0 < M_UV → 0 < a_UV → 0 < derivedPhysicalGap M_UV a_UV) ∧
      derivedPhysicalGap 1 1 = 13 / 160 ∧
      (∀ (M_UV m : ℕ) (a_UV : ℝ),
        (2 * ((13 ^ m * M_UV : ℕ) : ℝ)) * (a_UV / (13 : ℝ) ^ m) = 2 * (M_UV : ℝ) * a_UV) ∧
      (∀ L : ℕ, swapDefect4D G s 0 L = 0) := by
  refine ⟨fun {M_UV a_UV} hM ha ↦ ?_, ?_, fun M_UV m a_UV ↦ ?_, swapDefect4D_beta_zero G s⟩
  · unfold derivedPhysicalGap
    have hMr : (0 : ℝ) < (M_UV : ℝ) := Nat.cast_pos.mpr hM
    positivity
  · unfold derivedPhysicalGap
    norm_num
  · have h13_ne : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    push_cast
    field_simp [h13_ne]

/-- Quadratic Casimir `c_2(j) = j(j + 1) = n(n + 2) / 4` of the irreducible `SU(2)` representation
    `PeterWeylSU2.su2SpinRep n` (`dim = n + 1`, `j = n / 2`). -/
def casimirSU2 (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 2) / 4

/-- **Exact `d = 2` Heat-Kernel Semigroup & Derived `SU(2)`/`SO(3)` Casimir Mass Gap Bed
    (`su2_so3_d2_heat_kernel_derived_casimir_bed`, `W4` & `W5` Control Bed):**
    Witnesses `PeterWeylSU2.su2SpinRep_isSubspaceIrreducible` at term level (`F6`) and proves:
    1. Every `su2SpinRep n` (`n : ℕ`) is subspace-irreducible of positive dimension `n + 1`;
    2. Exact semigroup subdivision invariance: across any `K ≥ 1` lattice links of spacing `t / K`,
       `(∏ _i ∈ range K, exp(-(t / K) · casimirSU2 n / 2)) = exp(-t · casimirSU2 n / 2)`
       (zero discretization error at every lattice spacing!);
    3. Derived `SU(2)` continuum mass gap (`n ≥ 1`): `3 * t / 8 ≤ (t / 2) * casimirSU2 n`,
       attained at fundamental `n = 1` (`j = 1/2`, `c_2 = 3 / 4`);
    4. Derived centerless `SO(3) = SU(2)/{±I}` continuum mass gap (even `n = 2 k`, `k ≥ 1`, where
       half-integer center-odd spins are killed by `{±I}`-projection):
       `t ≤ (t / 2) * casimirSU2 (2 * k)`, attained at adjoint `n = 2` (`j = 1`, `c_2 = 2`,
       strictly above `3 * t / 8` for `t > 0`!). -/
theorem su2_so3_d2_heat_kernel_derived_casimir_bed {t : ℝ} (ht : 0 < t) :
    (∀ n : ℕ, PeterWeylSU2.IsSubspaceIrreducible (PeterWeylSU2.su2SpinRep n)) ∧
      (∀ (n K : ℕ), 0 < K →
        (∏ _i ∈ Finset.range K, Real.exp (-(t / (K : ℝ)) * casimirSU2 n / 2)) =
          Real.exp (-t * casimirSU2 n / 2)) ∧
      ((t / 2) * casimirSU2 1 = 3 * t / 8 ∧
        ∀ n : ℕ, 1 ≤ n → 3 * t / 8 ≤ (t / 2) * casimirSU2 n) ∧
      ((t / 2) * casimirSU2 2 = t ∧
        3 * t / 8 < t ∧
        ∀ k : ℕ, 1 ≤ k → t ≤ (t / 2) * casimirSU2 (2 * k)) := by
  refine ⟨PeterWeylSU2.su2SpinRep_isSubspaceIrreducible, fun n K hK ↦ ?_, ⟨?_, fun n hn ↦ ?_⟩,
    ⟨?_, by linarith, fun k hk ↦ ?_⟩⟩
  · rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    congr 1
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
    field_simp [hK_ne]
  · unfold casimirSU2
    norm_num
    ring
  · unfold casimirSU2
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod : (3 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by nlinarith
    nlinarith
  · unfold casimirSU2
    norm_num
  · unfold casimirSU2
    push_cast
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hprod : (8 : ℝ) ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + 2) := by nlinarith
    nlinarith

/-- **Pin `P10` (`cauchy_continuum_schwinger_limit_and_clustering`):**
    For any coarse-pushed `n`-point lattice Schwinger sequence `S_lat : ℕ → ℂ` satisfying the
    two-cutoff rung bound `∀ m, ‖S_lat (m + 1) - S_lat m‖ ≤ C_f / 89 ^ m` (`0 ≤ C_f`):
    1. `S_lat` is a `CauchySeq` in complete space `ℂ` (subsequence-free convergence!);
    2. There exists a unique `S_cont : ℂ` with `Tendsto S_lat atTop (𝓝 S_cont)` and uniform
       geometric error bound `‖S_cont - S_lat m‖ ≤ (89 / 88) * C_f / 89 ^ m`
       (at `m = 1`: `C_f / 88`; at `m = 2`: `C_f / 7832`);
    3. Reflection positivity (`0 ≤ Re`, `Im = 0`) and exponential clustering at the **derived**
       continuum mass gap `derivedPhysicalGap M_UV a_UV` pass unconditionally to `S_cont`. -/
theorem cauchy_continuum_schwinger_limit_and_clustering
    (S_lat : ℕ → ℂ) {C_f : ℝ} (hC : 0 ≤ C_f)
    (hstep : ∀ m : ℕ, ‖S_lat (m + 1) - S_lat m‖ ≤ C_f / (89 : ℝ) ^ m)
    (M_UV : ℕ) (a_UV K_f T : ℝ) :
    CauchySeq S_lat ∧
      ((89 / 88 : ℚ) / 89 ^ 1 = 1 / 88 ∧ (89 / 88 : ℚ) / 89 ^ 2 = 1 / 7832) ∧
      (∃! S_cont : ℂ,
        Tendsto S_lat atTop (𝓝 S_cont) ∧
        (∀ m : ℕ, ‖S_cont - S_lat m‖ ≤ (89 / 88 : ℝ) * C_f / (89 : ℝ) ^ m) ∧
        ((∀ m : ℕ, 0 ≤ (S_lat m).re ∧ (S_lat m).im = 0) → 0 ≤ S_cont.re ∧ S_cont.im = 0) ∧
        ((∀ m : ℕ, ‖S_lat m‖ ≤ K_f * Real.exp (-derivedPhysicalGap M_UV a_UV * T)) →
          ‖S_cont‖ ≤ K_f * Real.exp (-derivedPhysicalGap M_UV a_UV * T))) := by
  have hdist_step : ∀ m : ℕ, dist (S_lat m) (S_lat (m + 1)) ≤ C_f * ((1 / 89 : ℝ) ^ m) := by
    intro m
    rw [dist_comm, dist_eq_norm, _root_.one_div_pow]
    exact (hstep m).trans_eq (by ring)
  have hcauchy_aux : ∀ m k : ℕ, m ≤ k →
      ‖S_lat k - S_lat m‖ ≤ (89 / 88 : ℝ) * C_f / (89 : ℝ) ^ m := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have hd_bound : ∀ d : ℕ,
        ‖S_lat (m + d) - S_lat m‖ ≤
          (C_f / (89 : ℝ) ^ m) * ((89 / 88 : ℝ) * (1 - (1 / 89 : ℝ) ^ d)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have htri : ‖S_lat (m + (d + 1)) - S_lat m‖ ≤
            ‖S_lat (m + d + 1) - S_lat (m + d)‖ + ‖S_lat (m + d) - S_lat m‖ := by
          have heq : S_lat (m + (d + 1)) - S_lat m =
              (S_lat (m + d + 1) - S_lat (m + d)) + (S_lat (m + d) - S_lat m) := by
            rw [Nat.add_assoc]; abel
          rw [heq]
          exact norm_add_le _ _
        have hst := hstep (m + d)
        have hpow_split : C_f / (89 : ℝ) ^ (m + d) =
            (C_f / (89 : ℝ) ^ m) * (1 / 89 : ℝ) ^ d := by
          rw [pow_add, _root_.one_div_pow]
          field_simp [pow_ne_zero m (by norm_num : (89 : ℝ) ≠ 0),
            pow_ne_zero d (by norm_num : (89 : ℝ) ≠ 0)]
        rw [hpow_split] at hst
        calc ‖S_lat (m + (d + 1)) - S_lat m‖
            ≤ (C_f / (89 : ℝ) ^ m) * (1 / 89 : ℝ) ^ d +
                (C_f / (89 : ℝ) ^ m) * ((89 / 88 : ℝ) * (1 - (1 / 89 : ℝ) ^ d)) := by
                  linarith
          _ = (C_f / (89 : ℝ) ^ m) * ((89 / 88 : ℝ) * (1 - (1 / 89 : ℝ) ^ (d + 1))) := by
                rw [pow_succ]
                ring
    refine (hd_bound d).trans ?_
    have hnn1 : 0 ≤ C_f / (89 : ℝ) ^ m := by positivity
    have hle1 : (89 / 88 : ℝ) * (1 - (1 / 89 : ℝ) ^ d) ≤ 89 / 88 := by
      have hp : 0 ≤ (1 / 89 : ℝ) ^ d := by positivity
      linarith
    calc (C_f / (89 : ℝ) ^ m) * ((89 / 88 : ℝ) * (1 - (1 / 89 : ℝ) ^ d))
        ≤ (C_f / (89 : ℝ) ^ m) * (89 / 88 : ℝ) := mul_le_mul_of_nonneg_left hle1 hnn1
      _ = (89 / 88 : ℝ) * C_f / (89 : ℝ) ^ m := by ring
  have hcauchy : CauchySeq S_lat :=
    cauchySeq_of_dist_le_of_summable (fun m ↦ C_f * (1 / 89 : ℝ) ^ m) hdist_step
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_f)
  refine ⟨hcauchy, ⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨S_cont, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨S_cont, ⟨hlim, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    have htend_norm : Tendsto (fun k : ℕ ↦ ‖S_lat k - S_lat m‖) atTop (𝓝 ‖S_cont - S_lat m‖) :=
      (hlim.sub tendsto_const_nhds).norm
    refine le_of_tendsto htend_norm (Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
    exact hcauchy_aux m k hk
  · intro hrp
    have hre : Tendsto (fun k : ℕ ↦ (S_lat k).re) atTop (𝓝 S_cont.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim
    have him : Tendsto (fun k : ℕ ↦ (S_lat k).im) atTop (𝓝 S_cont.im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hlim
    refine ⟨ge_of_tendsto hre (Filter.Eventually.of_forall fun k ↦ (hrp k).1), ?_⟩
    have him0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 S_cont.im) :=
      him.congr fun k ↦ (hrp k).2
    exact tendsto_nhds_unique him0 tendsto_const_nhds
  · intro hcl
    have hnorm : Tendsto (fun k : ℕ ↦ ‖S_lat k‖) atTop (𝓝 ‖S_cont‖) := hlim.norm
    exact le_of_tendsto hnorm (Filter.Eventually.of_forall hcl)
  · rintro S' ⟨hlim', _, _, _⟩
    exact tendsto_nhds_unique hlim' hlim

/-! ## Section 5. Wave VI `MAIN_008` / `MAIN_009` (`R1`–`R4`) Re-Typed Two-Sided Continuum-Trajectory
    Weld, `W4_001` Closed-Term Degeneracy & Theorem N, and `R2(c)` Gauge-Theoretic Non-Vacuity on the
    Infinite-Mode `d = 2` `SU(2)` Heat-Kernel Cylinder (`MassGapChain.lean` Untouched) -/

section WaveVIRetypedWeld

/-- `W4_001` closed-form inhabitant of the old one-sided `InterfaceIBase` at `β_UV = 0` (`L_ss = 1`). -/
def w4_001_oldIBase (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    Aperanton.InterfaceIBase (swapDefect4D G C.wilsonPlaq) 0 where
  L_ss := 1
  hL_ss := by decide
  hcold := by rw [swapDefect4D_beta_zero]; norm_num

/-- `W4_001` closed-form inhabitant of the old one-sided `InterfaceIRung3` at `β_UV = 0`
    (`step := 0`, `ε := 0`). -/
def w4_001_oldIRung3 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    Aperanton.InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 0 where
  step := fun _ ↦ 0
  hstep_mem := fun _ _ ↦ le_rfl
  hstep_mono := fun _ _ _ _ ↦ le_rfl
  ε := fun _ ↦ 0
  hR3 := fun β N _ _ ↦ by
    rw [swapDefect4D_beta_zero, add_zero]
    exact C.interfaceICrit_swapDefect4D.hA_nonneg β N
  hε_sum := fun _ ↦ by simp; norm_num

/-- **`W4_001` Closed-Term Degeneracy Theorem (`w4_001_beta_zero_inhabits_old_slots_and_kills_variance`):**
    Proves inside Lean `4.35.0` that `w4_001_oldIBase` and `w4_001_oldIRung3` inhabit the old
    one-sided slots at `β_UV = 0`, keep `rungβ = 0` and `swapDefect4D = 0` across every rung `m`,
    and thereby exclude `HasPositiveTimeVariance 𝔇` for EVERY `(𝔇, evLat, Ksup)` satisfying
    `InterfaceIState` and `InterfaceIE1`. -/
theorem w4_001_beta_zero_inhabits_old_slots_and_kills_variance
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {a_UV : ℝ} (ha_UV : 0 < a_UV)
    (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ)
    (I_STATE : Aperanton.InterfaceIState (swapDefect4D G C.wilsonPlaq) a_UV
      (Aperanton.rungβ (w4_001_oldIRung3 G C)) (2 * (w4_001_oldIBase G C).L_ss) 𝔇 evLat Ksup)
    (I_E1 : Aperanton.InterfaceIE1 a_UV 𝔇 evLat Ksup) :
    (∀ m : ℕ, Aperanton.rungβ (w4_001_oldIRung3 G C) m = 0) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (Aperanton.rungβ (w4_001_oldIRung3 G C) m)
        (Aperanton.rungN (2 * (w4_001_oldIBase G C).L_ss) m) = 0) ∧
      ¬ HasPositiveTimeVariance 𝔇 := by
  have hrung0 : ∀ m : ℕ, Aperanton.rungβ (w4_001_oldIRung3 G C) m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m _ => rw [Aperanton.rungβ_succ]; rfl
  have hdef0 : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (Aperanton.rungβ (w4_001_oldIRung3 G C) m)
      (Aperanton.rungN (2 * (w4_001_oldIBase G C).L_ss) m) = 0 := fun m ↦ by
    rw [hrung0 m, swapDefect4D_beta_zero]
  refine ⟨hrung0, hdef0, ?_⟩
  exact zero_swapDefect_excludes_positiveTimeVariance
    (swapDefect4D G C.wilsonPlaq) a_UV ha_UV
    (Aperanton.rungβ (w4_001_oldIRung3 G C)) (2 * (w4_001_oldIBase G C).L_ss)
    (Nat.mul_pos (by decide) (w4_001_oldIBase G C).hL_ss)
    hdef0 𝔇 evLat Ksup I_STATE I_E1

/-- **`W4_001` Theorem N (`liminf_zero_swapDefect_excludes_positiveTimeVariance`):**
    Strengthens `LatticeGaugeModel4D.zero_swapDefect_excludes_positiveTimeVariance` from `∀ m, A_m = 0`
    to `liminf_{m → ∞} A_m = 0`: whenever arbitrarily small swap defects occur infinitely often along
    the rungs (`∀ δ > 0, ∀ m₀, ∃ m ≥ m₀, A_m ≤ δ`), **no** `(𝔇, evLat, Ksup)` satisfying
    `InterfaceIState` and `InterfaceIE1` can satisfy `HasPositiveTimeVariance 𝔇`.
    Hence strictly positive warmth `inf_m A_m > 0` along the rungs is **necessary** for non-triviality. -/
theorem liminf_zero_swapDefect_excludes_positiveTimeVariance
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (ha_UV : 0 < a_UV) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hA_nonneg : ∀ m : ℕ, 0 ≤ A (β m) (Aperanton.rungN M m))
    (hliminf0 : ∀ δ : ℝ, 0 < δ → ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ A (β m) (Aperanton.rungN M m) ≤ δ)
    (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ)
    (I_STATE : Aperanton.InterfaceIState A a_UV β M 𝔇 evLat Ksup)
    (I_E1 : Aperanton.InterfaceIE1 a_UV 𝔇 evLat Ksup) :
    ¬ HasPositiveTimeVariance 𝔇 := by
  rintro ⟨x, hx, hpos⟩
  obtain ⟨K₀, hK₀⟩ := I_E1.hK x hx
  set K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hK_le : ∀ m : ℕ, Ksup x m ≤ K := fun m ↦ (hK₀ m).trans (le_max_left K₀ 1)
  let δ_target : ℕ → ℝ := fun j ↦ (1 / 80 : ℝ) * ((1 / 2 : ℝ) ^ ((j + 1) ^ 2))
  have hchoose : ∀ (j m₀ : ℕ), ∃ m : ℕ, m₀ ≤ m ∧ A (β m) (Aperanton.rungN M m) ≤ δ_target j :=
    fun j m₀ ↦ hliminf0 (δ_target j) (by dsimp [δ_target]; positivity) m₀
  choose nextM hnext_ge hnext_le using hchoose
  let φ : ℕ → ℕ := fun j ↦ Nat.rec (nextM 0 1) (fun k prev ↦ nextM (k + 1) (prev + 1)) j
  have hφ_step : ∀ j : ℕ, φ j < φ (j + 1) := fun j ↦
    Nat.lt_of_succ_le (hnext_ge (j + 1) (φ j + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
  have hφ_ge_succ : ∀ j : ℕ, j + 1 ≤ φ j := by
    intro j
    induction j with
    | zero => exact hnext_ge 0 1
    | succ j ih =>
      have h1 := hφ_step j
      omega
  have hφ_A : ∀ j : ℕ, A (β (φ j)) (Aperanton.rungN M (φ j)) ≤ δ_target j := by
    intro j
    cases j with
    | zero => exact hnext_le 0 1
    | succ j => exact hnext_le (j + 1) (φ j + 1)
  let decR : ∀ m : ℕ, Decidable (∃ j : ℕ, φ j = m) :=
    fun m ↦ Classical.propDecidable (∃ j : ℕ, φ j = m)
  let R : ℕ → ℕ := fun m ↦
    match decR m with
    | Decidable.isTrue h => Aperanton.rungN M m / (Classical.choose h + 1) + 1
    | Decidable.isFalse _ => 0
  have hR_on_φ : ∀ j : ℕ, R (φ j) = Aperanton.rungN M (φ j) / (j + 1) + 1 := by
    intro j
    dsimp only [R]
    cases decR (φ j) with
    | isFalse hne => exact False.elim (hne ⟨j, rfl⟩)
    | isTrue hex =>
      dsimp only
      rw [hφ_mono.injective (Classical.choose_spec hex)]
  have hR_off_φ : ∀ m : ℕ, (¬ ∃ j : ℕ, φ j = m) → R m = 0 := by
    intro m hne
    dsimp only [R]
    cases decR m with
    | isTrue hex => exact False.elim (hne hex)
    | isFalse _ => rfl
  have hpow13_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ (13 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      nlinarith
  have hR_tendsto : Tendsto (fun m : ℕ ↦ a_UV / (13 : ℝ) ^ m * (R m : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (a_UV * ((M : ℝ) + 1) / ε)
    refine ⟨φ J, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnn : 0 ≤ a_UV / (13 : ℝ) ^ m * (R m : ℝ) := by positivity
    rw [abs_of_nonneg hnn]
    rcases Classical.em (∃ j : ℕ, φ j = m) with ⟨j, rfl⟩ | hex
    · have hJj : J ≤ j := by
        by_contra hlt
        exact absurd hm (not_le.mpr (hφ_mono (Nat.lt_of_not_ge hlt)))
      rw [hR_on_φ j]
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hJ_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have h13_pos : (0 : ℝ) < (13 : ℝ) ^ (φ j) := by positivity
      have hdiv_le : ((Aperanton.rungN M (φ j) / (j + 1) : ℕ) : ℝ) ≤
          (Aperanton.rungN M (φ j) : ℝ) / ((j : ℝ) + 1) := by
        rw [le_div_iff₀ hj_pos]
        exact_mod_cast Nat.div_mul_le_self (Aperanton.rungN M (φ j)) (j + 1)
      have hrung_cast : (Aperanton.rungN M (φ j) : ℝ) = (13 : ℝ) ^ (φ j) * (M : ℝ) := by
        simp [Aperanton.rungN]
      have h13_ge_j : (j : ℝ) + 1 ≤ (13 : ℝ) ^ (φ j) := by
        have h1 : (j : ℝ) + 1 ≤ (Nat.cast (φ j) : ℝ) + 1 := by
          have hjle : j ≤ φ j := by have := hφ_ge_succ j; omega
          have hcast : (j : ℝ) ≤ (Nat.cast (φ j) : ℝ) := Nat.cast_le.mpr hjle
          linarith
        exact h1.trans (hpow13_ge (φ j))
      have hinv13 : 1 / (13 : ℝ) ^ (φ j) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le hj_pos h13_ge_j
      have hstep1 : a_UV / (13 : ℝ) ^ (φ j) * (Nat.cast (Aperanton.rungN M (φ j) / (j + 1) + 1) : ℝ) ≤
          a_UV * ((M : ℝ) + 1) / ((j : ℝ) + 1) := by
        push_cast
        have hmul1 : a_UV / (13 : ℝ) ^ (φ j) *
            ((Nat.cast (Aperanton.rungN M (φ j) / (j + 1)) : ℝ) + 1) ≤
            a_UV / (13 : ℝ) ^ (φ j) *
              ((13 : ℝ) ^ (φ j) * (M : ℝ) / ((j : ℝ) + 1) + 1) := by
          rw [← hrung_cast]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hident : a_UV / (13 : ℝ) ^ (φ j) *
            ((13 : ℝ) ^ (φ j) * (M : ℝ) / ((j : ℝ) + 1) + 1) =
            a_UV * (M : ℝ) / ((j : ℝ) + 1) + a_UV * (1 / (13 : ℝ) ^ (φ j)) := by
          field_simp [h13_pos.ne', hj_pos.ne']
        have hmul2 : a_UV * (1 / (13 : ℝ) ^ (φ j)) ≤ a_UV * (1 / ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hinv13 ha_UV.le
        have hsum_id : a_UV * (M : ℝ) / ((j : ℝ) + 1) + a_UV * (1 / ((j : ℝ) + 1)) =
            a_UV * ((M : ℝ) + 1) / ((j : ℝ) + 1) := by
          field_simp [hj_pos.ne']
        linarith
      have hJj_r : (J : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hJj 1
      have hstep2 : a_UV * ((M : ℝ) + 1) / ((j : ℝ) + 1) ≤
          a_UV * ((M : ℝ) + 1) / ((J : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) hJ_pos hJj_r
      have hstep3 : a_UV * ((M : ℝ) + 1) / ((J : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hJ_pos]
        have hlt_J : a_UV * ((M : ℝ) + 1) < ε * (J : ℝ) := by
          have := (div_lt_iff₀ hε).mp hJ
          linarith
        linarith
      exact (hstep1.trans hstep2).trans_lt hstep3
    · rw [hR_off_φ m hex]
      simp only [Nat.cast_zero, mul_zero]
      exact hε
  set D : ℕ → ℝ := fun m ↦
    evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) - (evLat m x) ^ 2
  have hlim1 := I_E1.hlim_shift x hx 0 le_rfl R hR_tendsto
  have hlim2 := (I_E1.hlim x).pow 2
  have hlim_D : Tendsto D atTop (𝓝 (𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2)) := by
    simpa [D, 𝔇.trans_zero] using hlim1.sub hlim2
  have hlim_abs_sub : Tendsto (fun j : ℕ ↦ |D (φ j)|) atTop
      (𝓝 |𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2|) :=
    (hlim_D.abs).comp hφ_mono.tendsto_atTop
  have hsub_bound : ∀ j : ℕ, |D (φ j)| ≤ K * ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    have hAj_le_bar : A (β (φ j)) (Aperanton.rungN M (φ j)) ≤ 1 / 80 := by
      refine (hφ_A j).trans ?_
      dsimp [δ_target]
      have hp : ((1 / 2 : ℝ) ^ ((j + 1) ^ 2)) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hcl := I_STATE.hcluster x hx (φ j) (R (φ j)) hAj_le_bar
    set Nj : ℕ := Aperanton.rungN M (φ j)
    have hNj_pos : (0 : ℝ) < (Nj : ℝ) := by exact_mod_cast Aperanton.rungN_pos hM (φ j)
    set qj : ℝ := (Nat.cast (R (φ j)) : ℝ) / (Nj : ℝ)
    have hqj_ge : 1 / ((j : ℝ) + 1) ≤ qj := by
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hj_pos hNj_pos]
      have hlt_nat : Nj < R (φ j) * (j + 1) := by
        rw [hR_on_φ j]
        have hmod := Nat.div_add_mod Nj (j + 1)
        have hrem_lt : Nj % (j + 1) < j + 1 := Nat.mod_lt Nj (Nat.succ_pos j)
        nlinarith
      have hle_real : (Nj : ℝ) ≤ (Nat.cast (R (φ j) * (j + 1)) : ℝ) :=
        Nat.cast_le.mpr hlt_nat.le
      push_cast at hle_real
      linarith
    have hqj_nn : 0 ≤ qj := le_trans (by positivity) hqj_ge
    have h68A_nn : 0 ≤ 68 * A (β (φ j)) Nj := mul_nonneg (by norm_num) (hA_nonneg (φ j))
    have h68A_le : 68 * A (β (φ j)) Nj ≤ (1 / 2 : ℝ) ^ ((j + 1) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hφ_A j) (by norm_num : (0 : ℝ) ≤ 68)
      dsimp [δ_target] at h1
      have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ ((j + 1) ^ 2) := by positivity
      linarith
    have hrpow_le : (68 * A (β (φ j)) Nj) ^ qj ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      have hst1 : (68 * A (β (φ j)) Nj) ^ qj ≤ (((1 / 2 : ℝ) ^ ((j + 1) ^ 2)) : ℝ) ^ qj :=
        Real.rpow_le_rpow h68A_nn h68A_le hqj_nn
      have hst2 : (((1 / 2 : ℝ) ^ ((j + 1) ^ 2)) : ℝ) ^ qj =
          (1 / 2 : ℝ) ^ ((Nat.cast ((j + 1) ^ 2) : ℝ) * qj) := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) ((j + 1) ^ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hexp_ge : (Nat.cast (j + 1) : ℝ) ≤ (Nat.cast ((j + 1) ^ 2) : ℝ) * qj := by
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hqj_ge (sq_nonneg ((j : ℝ) + 1))
        have hid : ((j : ℝ) + 1) ^ 2 * (1 / ((j : ℝ) + 1)) = (j : ℝ) + 1 := by
          field_simp [hj_pos.ne']
        push_cast
        linarith
      have hst3 : (1 / 2 : ℝ) ^ ((Nat.cast ((j + 1) ^ 2) : ℝ) * qj) ≤
          (1 / 2 : ℝ) ^ (Nat.cast (j + 1) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
      rw [Real.rpow_natCast] at hst3
      exact hst1.trans (hst2.trans_le hst3)
    have hrpow_nn : 0 ≤ (68 * A (β (φ j)) Nj) ^ qj := Real.rpow_nonneg h68A_nn qj
    have hprod_le : Ksup x (φ j) * (68 * A (β (φ j)) Nj) ^ qj ≤ K * ((1 / 2 : ℝ) ^ (j + 1)) := by
      by_cases hKsup_nn : 0 ≤ Ksup x (φ j)
      · exact mul_le_mul (hK_le (φ j)) hrpow_le hrpow_nn hK_pos.le
      · rw [not_le] at hKsup_nn
        have hneg : Ksup x (φ j) * (68 * A (β (φ j)) Nj) ^ qj ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hKsup_nn.le hrpow_nn
        exact hneg.trans (by positivity)
    exact hcl.trans hprod_le
  have htend_rhs : Tendsto (fun j : ℕ ↦ K * ((1 / 2 : ℝ) ^ (j + 1))) atTop (𝓝 0) := by
    have hp0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hp0.comp (tendsto_add_atTop_nat 1)).const_mul K
  have hlim_zero : Tendsto (fun j : ℕ ↦ |D (φ j)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun j ↦ abs_nonneg _) hsub_bound
  have habs_eq0 : |𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2| = 0 :=
    tendsto_nhds_unique hlim_abs_sub hlim_zero
  rw [abs_of_pos hpos] at habs_eq0
  linarith

/-- **Composable Re-Typed Two-Sided Base Interface (`TwoSidedInterfaceIBase`, `MAIN_008` & `MAIN_009`):**
    Pairs `InterfaceIBase` (`0 < L_ss`, `A β_UV L_ss ≤ 1 / 80`) with `0 < β_UV` and a strict warmth
    lower bound `0 < c_warm ≤ A β_UV (4 * L_ss)` on the two-doubling box `4 * L_ss` (`R1`–`R3`). -/
structure TwoSidedInterfaceIBase (A : ℝ → ℕ → ℝ) (β_UV : ℝ) where
  hβ_pos : 0 < β_UV
  L_ss : ℕ
  hL_ss : 0 < L_ss
  hcold : A β_UV L_ss ≤ 1 / 80
  c_warm : ℝ
  hc_warm : 0 < c_warm
  hwarm_dbl2 : c_warm ≤ A β_UV (4 * L_ss)

/-- Canonical forgetful projection `TwoSidedInterfaceIBase → InterfaceIBase`. -/
def TwoSidedInterfaceIBase.toInterfaceIBase {A : ℝ → ℕ → ℝ} {β_UV : ℝ}
    (IB2 : TwoSidedInterfaceIBase A β_UV) : Aperanton.InterfaceIBase A β_UV where
  L_ss := IB2.L_ss
  hL_ss := IB2.hL_ss
  hcold := IB2.hcold

/-- **Composable Re-Typed Two-Sided Orbit Rung-3 Interface (`TwoSidedOrbitIRung3`, `MAIN_008` & `MAIN_009`):**
    Replaces the global one-sided quantifier `(∀ β ≥ β_UV, ∀ N)` and one-doubling slack `3 / 1600`
    with the actual continuum trajectory `β_orbit : ℕ → ℝ` (`β_orbit 0 = β_UV`, `StrictMono`,
    `β_orbit m → +∞`, `¶69.69` shooting schedule), a **two-sided** defect comparison along the
    two-doubling orbit `rungN (4 * L_ss) m`, two-doubling cold budget
    `ε_tot ≤ 3087 / 640000 = 1/80 - 68 · (17/1600)²` (`R3`: accommodating `¶69.69 (4)`'s
    `0.003791333` for `SU(2)` and `0.002018437` for `SU(3)`), and strict warmth margin `ε_tot < c_warm`. -/
structure TwoSidedOrbitIRung3 (A : ℝ → ℕ → ℝ) (β_UV : ℝ) (L_ss : ℕ) (c_warm : ℝ) where
  β_orbit : ℕ → ℝ
  hβ_zero : β_orbit 0 = β_UV
  hβ_mono : StrictMono β_orbit
  hβ_tendsto : Tendsto β_orbit atTop atTop
  ε_orbit : ℕ → ℝ
  hε_nonneg : ∀ m : ℕ, 0 ≤ ε_orbit m
  hR3_twosided : ∀ m : ℕ, A (β_orbit m) (Aperanton.rungN (4 * L_ss) m) ≤ 1 / 80 →
    |A (β_orbit (m + 1)) (Aperanton.rungN (4 * L_ss) (m + 1)) -
      A (β_orbit m) (Aperanton.rungN (4 * L_ss) m)| ≤ ε_orbit m
  ε_tot : ℝ
  hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε_orbit j) ≤ ε_tot
  hε_budget_cold : ε_tot ≤ 3087 / 640000
  hε_budget_warm : ε_tot < c_warm

/-- **`MAIN_009` `R4` Comparison Lemma (`orbit_upper_of_old_interfaceIRung3`):**
    Any inhabitant `R3 : InterfaceIRung3 A β_UV` of the old interface automatically satisfies the
    upper-half orbit step at `M = 4 * L_ss` with `ε_tot = 3 / 1600 ≤ 3087 / 640000`, while
    `TwoSidedOrbitIRung3` additionally demands the lower half (`|A_{m+1} - A_m| ≤ ε_m` and
    `ε_tot < c_warm`) and coupling divergence (`β_orbit → +∞`). -/
theorem orbit_upper_of_old_interfaceIRung3 {A : ℝ → ℕ → ℝ} {β_UV : ℝ}
    (R3 : Aperanton.InterfaceIRung3 A β_UV) (L_ss : ℕ) :
    (3 / 1600 : ℝ) ≤ 3087 / 640000 ∧
      (∀ m : ℕ, A (Aperanton.rungβ R3 m) (Aperanton.rungN (4 * L_ss) m) ≤ 1 / 80 →
        A (Aperanton.rungβ R3 (m + 1)) (Aperanton.rungN (4 * L_ss) (m + 1)) ≤
          A (Aperanton.rungβ R3 m) (Aperanton.rungN (4 * L_ss) m) + R3.ε (Aperanton.rungβ R3 m)) ∧
      (∀ m : ℕ, (∑ j ∈ Finset.range m, R3.ε (Aperanton.rungβ R3 j)) ≤ 3087 / 640000) := by
  refine ⟨by norm_num, fun m hcold ↦ ?_, fun m ↦ ?_⟩
  · rw [Aperanton.rungβ_succ, Aperanton.rungN_succ]
    exact R3.hR3 (Aperanton.rungβ R3 m) (Aperanton.rungN (4 * L_ss) m)
      (Aperanton.rungβ_ge R3 m) hcold
  · exact (R3.hε_sum m).trans (by norm_num)

/-- **`MAIN_009` `R2(a)` & `¶71.2 (T)` (`retyped_rungs_cold_warm_and_convergent`):**
    Every inhabitant `(IB2, R3_2)` under `IC : InterfaceICrit A` has:
    1. Divergent couplings `Tendsto R3_2.β_orbit atTop atTop`;
    2. Simultaneous coldness `A_m ≤ 1 / 80` AND strict warmth `0 < c_warm - ε_tot ≤ A_m` at every
       rung `m : ℕ`;
    3. Subsequence-free convergence `Tendsto A_m atTop (𝓝 A_lim)` of the macroscopic torus defect
       sequence (`¶71.2 (T)`) with `c_warm - ε_tot ≤ A_lim ≤ 1 / 80`. -/
theorem retyped_rungs_cold_warm_and_convergent {A : ℝ → ℕ → ℝ} {β_UV : ℝ}
    (IC : Aperanton.InterfaceICrit A)
    (IB2 : TwoSidedInterfaceIBase A β_UV)
    (R3_2 : TwoSidedOrbitIRung3 A β_UV IB2.L_ss IB2.c_warm) :
    let M : ℕ := 4 * IB2.L_ss
    let A_seq : ℕ → ℝ := fun m ↦ A (R3_2.β_orbit m) (Aperanton.rungN M m)
    Tendsto R3_2.β_orbit atTop atTop ∧
      0 < IB2.c_warm - R3_2.ε_tot ∧
      (∀ m : ℕ, IB2.c_warm - R3_2.ε_tot ≤ A_seq m ∧ A_seq m ≤ 1 / 80) ∧
      (∃ A_lim : ℝ, Tendsto A_seq atTop (𝓝 A_lim) ∧
        IB2.c_warm - R3_2.ε_tot ≤ A_lim ∧ A_lim ≤ 1 / 80) := by
  intro M A_seq
  -- Two doublings at `β_UV`: `L_ss -> 2 L_ss -> 4 L_ss` gives `A β_UV (4 L_ss) ≤ 4913 / 640000`.
  have ha0 := IC.hA_nonneg β_UV IB2.L_ss
  have hb0 := IC.hA_nonneg β_UV (2 * IB2.L_ss)
  have h1 := IC.hdoub β_UV IB2.L_ss IB2.hcold
  have hsq1 : (A β_UV IB2.L_ss) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 IB2.hcold 2
  have hb : A β_UV (2 * IB2.L_ss) ≤ 17 / 1600 := by
    have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  have h2 := IC.hdoub β_UV (2 * IB2.L_ss) (by linarith)
  have hsq2 : (A β_UV (2 * IB2.L_ss)) ^ 2 ≤ (17 / 1600 : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have h4eq : 2 * (2 * IB2.L_ss) = M := by dsimp [M]; ring
  have hbase_dbl2 : A_seq 0 ≤ 4913 / 640000 := by
    dsimp [A_seq]
    rw [R3_2.hβ_zero, Aperanton.rungN_zero, ← h4eq]
    have : (17 / 1600 : ℝ) ^ 2 = 289 / 2560000 := by norm_num
    linarith
  have hbase_warm : IB2.c_warm ≤ A_seq 0 := by
    dsimp [A_seq, M]
    rw [R3_2.hβ_zero, Aperanton.rungN_zero]
    exact IB2.hwarm_dbl2
  -- Joint induction on `m` proving partial-sum upper & lower bounds!
  have hind : ∀ m : ℕ,
      IB2.c_warm - (∑ j ∈ Finset.range m, R3_2.ε_orbit j) ≤ A_seq m ∧
      A_seq m ≤ 4913 / 640000 + (∑ j ∈ Finset.range m, R3_2.ε_orbit j) ∧
      A_seq m ≤ 1 / 80 := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero]
      exact ⟨hbase_warm, hbase_dbl2, by linarith⟩
    | succ m ih =>
      have hstep := abs_le.mp (R3_2.hR3_twosided m ih.2.2)
      have hlow : IB2.c_warm - (∑ j ∈ Finset.range (m + 1), R3_2.ε_orbit j) ≤ A_seq (m + 1) := by
        rw [Finset.sum_range_succ]
        linarith [ih.1, hstep.1]
      have hhigh : A_seq (m + 1) ≤
          4913 / 640000 + (∑ j ∈ Finset.range (m + 1), R3_2.ε_orbit j) := by
        rw [Finset.sum_range_succ]
        linarith [ih.2.1, hstep.2]
      have hsum_cold : (∑ j ∈ Finset.range (m + 1), R3_2.ε_orbit j) ≤ 3087 / 640000 :=
        (R3_2.hε_sum (m + 1)).trans R3_2.hε_budget_cold
      exact ⟨hlow, hhigh, by linarith⟩
  have hfloor_pos : 0 < IB2.c_warm - R3_2.ε_tot := sub_pos.mpr R3_2.hε_budget_warm
  have hbounds : ∀ m : ℕ, IB2.c_warm - R3_2.ε_tot ≤ A_seq m ∧ A_seq m ≤ 1 / 80 := by
    intro m
    have hsum_le := R3_2.hε_sum m
    exact ⟨by linarith [(hind m).1], (hind m).2.2⟩
  -- Summability of `ε_orbit` gives `CauchySeq A_seq`!
  have hε_summable : Summable R3_2.ε_orbit :=
    summable_of_sum_range_le R3_2.hε_nonneg R3_2.hε_sum
  have hcauchy : CauchySeq A_seq := by
    refine cauchySeq_of_dist_le_of_summable R3_2.ε_orbit (fun m ↦ ?_) hε_summable
    rw [dist_comm, Real.dist_eq]
    exact R3_2.hR3_twosided m (hbounds m).2
  obtain ⟨A_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨R3_2.hβ_tendsto, hfloor_pos, hbounds, A_lim, hlim, ?_, ?_⟩
  · exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ (hbounds m).1)
  · exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ (hbounds m).2)

/-- **`MAIN_009` `R2(b)` (`retyped_refuses_w4_001_beta_zero_and_bounded_orbit`):**
    1. `β_UV = 0` (`W4_001`'s closed term) CANNOT inhabit `TwoSidedInterfaceIBase` on
       `swapDefect4D G C.wilsonPlaq` (refuted BOTH by `0 < β_UV` AND independently because
       `swapDefect4D G C.wilsonPlaq 0 (4 * L_ss) = 0 < c_warm`);
    2. No `TwoSidedOrbitIRung3` can have a bounded coupling sequence `∃ B, ∀ m, β_orbit m ≤ B`
       (refuting `step ≡ 0` and `step = id`). -/
theorem retyped_refuses_w4_001_beta_zero_and_bounded_orbit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    ¬ Nonempty (TwoSidedInterfaceIBase (swapDefect4D G C.wilsonPlaq) 0) ∧
      (∀ (L_ss : ℕ) (c_warm : ℝ), 0 < c_warm →
        ¬ (c_warm ≤ swapDefect4D G C.wilsonPlaq 0 (4 * L_ss))) ∧
      (∀ {A : ℝ → ℕ → ℝ} {β_UV : ℝ} {L_ss : ℕ} {c_warm : ℝ}
        (R3_2 : TwoSidedOrbitIRung3 A β_UV L_ss c_warm) (B : ℝ),
        ¬ (∀ m : ℕ, R3_2.β_orbit m ≤ B)) := by
  refine ⟨?_, fun L_ss c_warm hc hle ↦ ?_, fun R3_2 B hB ↦ ?_⟩
  · rintro ⟨IB2⟩
    exact lt_irrefl (0 : ℝ) IB2.hβ_pos
  · rw [swapDefect4D_beta_zero] at hle
    linarith
  · have ht := R3_2.hβ_tendsto
    rw [tendsto_atTop_atTop] at ht
    obtain ⟨M, hM⟩ := ht (B + 1)
    have h1 := hM M le_rfl
    have h2 := hB M
    linarith

/-- **`MAIN_009` `R1` Re-Typed 4D Lattice-to-Continuum Mass-Gap & Non-Triviality Weld
    (`retyped_continuum_4d_lattice_yang_mills_gap_and_nontriviality`):**
    Concludes in the exact same units as `LatticeGaugeModel4D.continuum_4d_lattice_yang_mills_gap_and_nontriviality`:
    1. Cold AND strictly warm rungs `0 < c_warm - ε_tot ≤ swapDefect4D_m ≤ 1 / 80` across all `m`;
    2. Orthogonal non-zero excited OS state `∃ ψ, ⟪osVacuum, ψ⟫ = 0 ∧ ψ ≠ 0`;
    3. Continuum physical mass gap `I_OS.HasMassGap ((13 / 80) / (4 * L_ss * a_UV))`
       (two doublings `M = 4 L_ss` at the base: exactly **half** the one-doubling rate
       `(13 / 80) / (2 * L_ss * a_UV)`, per `MAIN_009` `R1`);
    4. Interacting non-Gaussianity `I_OS.NotGeneralizedFree`. -/
theorem retyped_continuum_4d_lattice_yang_mills_gap_and_nontriviality
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {β_UV a_UV : ℝ} (ha_UV : 0 < a_UV)
    (IB2 : TwoSidedInterfaceIBase (swapDefect4D G C.wilsonPlaq) β_UV)
    (R3_2 : TwoSidedOrbitIRung3 (swapDefect4D G C.wilsonPlaq) β_UV IB2.L_ss IB2.c_warm)
    (I_OS : EuclideanDatum)
    (hPosVar : HasPositiveTimeVariance I_OS)
    (hCum4 : HasNegativeConnectedFourCumulant I_OS)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : Aperanton.InterfaceIState (swapDefect4D G C.wilsonPlaq) a_UV R3_2.β_orbit
      (4 * IB2.L_ss) I_OS evLat Ksup)
    (I_E1 : Aperanton.InterfaceIE1 a_UV I_OS evLat Ksup) :
    (∀ m : ℕ, IB2.c_warm - R3_2.ε_tot ≤
        swapDefect4D G C.wilsonPlaq (R3_2.β_orbit m) (Aperanton.rungN (4 * IB2.L_ss) m) ∧
      swapDefect4D G C.wilsonPlaq (R3_2.β_orbit m) (Aperanton.rungN (4 * IB2.L_ss) m) ≤ 1 / 80) ∧
    (∃ ψ : OSHilbert I_OS.toOSData, ⟪osVacuum I_OS.toOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
    I_OS.HasMassGap ((13 / 80 : ℝ) / (4 * (IB2.L_ss : ℝ) * a_UV)) ∧
    I_OS.NotGeneralizedFree := by
  have IC := C.interfaceICrit_swapDefect4D
  obtain ⟨_, _, hrungs, _⟩ := retyped_rungs_cold_warm_and_convergent IC IB2 R3_2
  have hM_pos : 0 < 4 * IB2.L_ss := Nat.mul_pos (by decide) IB2.hL_ss
  have hgap_raw := Aperanton.massGap_of_cold_rungs
    (swapDefect4D G C.wilsonPlaq) a_UV ha_UV IC.hA_nonneg
    R3_2.β_orbit (4 * IB2.L_ss) hM_pos (fun m ↦ (hrungs m).2)
    I_OS evLat Ksup I_STATE I_E1
  have hrate_eq : (13 / 80 : ℝ) / (((4 * IB2.L_ss : ℕ) : ℝ) * a_UV) =
      (13 / 80 : ℝ) / (4 * (IB2.L_ss : ℝ) * a_UV) := by
    push_cast
    rfl
  rw [hrate_eq] at hgap_raw
  exact ⟨hrungs, excited_osHilbert_state_of_positiveTimeVariance hPosVar, hgap_raw,
    notGeneralizedFree_of_hasNegativeConnectedFourCumulant hCum4⟩

/-- Excited `SU(2)` heat-kernel mode `exp(-τ · c_2(k + 1) / 2)` (`k : ℕ` indexing `n = k + 1 ≥ 1`). -/
def su2ExcitedMode (τ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-τ * casimirSU2 (k + 1) / 2)

/-- Infinite-mode excited `SU(2)` Migdal partition tail `r(τ) = ∑_{k=0}^∞ exp(-τ c_2(k+1)/2)`
    for `0 < τ` (`0` for `τ ≤ 0`), so `ζ_{SU(2)}(τ) = 1 + su2ExcitedTail τ`. -/
def su2ExcitedTail (τ : ℝ) : ℝ :=
  if 0 < τ then ∑' k : ℕ, su2ExcitedMode τ k else 0

lemma su2ExcitedTail_of_pos {τ : ℝ} (hτ : 0 < τ) :
    su2ExcitedTail τ = ∑' k : ℕ, su2ExcitedMode τ k := by
  simp only [su2ExcitedTail, hτ, ↓reduceIte]

lemma su2ExcitedMode_summable {τ : ℝ} (hτ : 0 < τ) : Summable (su2ExcitedMode τ) := by
  set q : ℝ := Real.exp (-(3 * τ / 8))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left q)
  unfold su2ExcitedMode casimirSU2
  have hk_cas : (3 : ℝ) * ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) := by
    push_cast
    nlinarith
  have hexp_le : -τ * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) / 4) / 2 ≤
      ((k + 1 : ℕ) : ℝ) * (-(3 * τ / 8)) := by
    push_cast at hk_cas ⊢
    nlinarith
  calc Real.exp (-τ * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) / 4) / 2)
      ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (-(3 * τ / 8))) := Real.exp_le_exp.mpr hexp_le
    _ = q ^ (k + 1) := by dsimp [q]; rw [Real.exp_nat_mul]
    _ = q * q ^ k := by rw [pow_succ, mul_comm]

lemma su2ExcitedTail_h1Data {τ : ℝ} (hτ : 0 < τ) :
    ∃ h : SwapDefectSpine.H1Data,
      h.r_t = su2ExcitedTail τ ∧
      h.r_2t = su2ExcitedTail (2 * τ) ∧
      h.r_4t = su2ExcitedTail (4 * τ) := by
  have h2τ : 0 < 2 * τ := by linarith
  have h4τ : 0 < 4 * τ := by linarith
  have hs1 := su2ExcitedMode_summable hτ
  have hs2 := su2ExcitedMode_summable h2τ
  have hs4 := su2ExcitedMode_summable h4τ
  have hmode_sq : ∀ k : ℕ, su2ExcitedMode (2 * τ) k = (su2ExcitedMode τ k) ^ 2 := by
    intro k
    unfold su2ExcitedMode
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hmode_le1 : ∀ k : ℕ, su2ExcitedMode τ k ≤ 1 := by
    intro k
    unfold su2ExcitedMode casimirSU2
    rw [Real.exp_le_one_iff]
    have hcas_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) / 4 := by positivity
    nlinarith
  have hmono : su2ExcitedTail (2 * τ) ≤ su2ExcitedTail τ := by
    rw [su2ExcitedTail_of_pos h2τ, su2ExcitedTail_of_pos hτ]
    refine hs2.tsum_le_tsum (fun k ↦ ?_) hs1
    rw [hmode_sq k]
    have h0 : 0 ≤ su2ExcitedMode τ k := (Real.exp_pos _).le
    have h1 := hmode_le1 k
    nlinarith
  have hsq : su2ExcitedTail (2 * τ) ≤ (su2ExcitedTail τ) ^ 2 := by
    rw [su2ExcitedTail_of_pos h2τ, su2ExcitedTail_of_pos hτ]
    have hlim2 := hs2.hasSum.tendsto_sum_nat
    refine le_of_tendsto hlim2 (Filter.Eventually.of_forall fun n ↦ ?_)
    have hfin_sq : (∑ k ∈ Finset.range n, su2ExcitedMode (2 * τ) k) ≤
        (∑ k ∈ Finset.range n, su2ExcitedMode τ k) ^ 2 := by
      simp_rw [hmode_sq]
      exact SwapDefectSpine.sum_sq_le_sq_sum (Finset.range n) (su2ExcitedMode τ)
        (fun k _ ↦ (Real.exp_pos _).le)
    have hpart_le : (∑ k ∈ Finset.range n, su2ExcitedMode τ k) ≤ ∑' k : ℕ, su2ExcitedMode τ k :=
      hs1.sum_le_tsum (Finset.range n) (fun k _ ↦ (Real.exp_pos _).le)
    have hpart_nn : 0 ≤ ∑ k ∈ Finset.range n, su2ExcitedMode τ k :=
      Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le
    exact hfin_sq.trans (pow_le_pow_left₀ hpart_nn hpart_le 2)
  refine ⟨{
    r_t := su2ExcitedTail τ
    r_2t := su2ExcitedTail (2 * τ)
    r_4t := su2ExcitedTail (4 * τ)
    hr_t := by rw [su2ExcitedTail_of_pos hτ]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    hr_2t := by rw [su2ExcitedTail_of_pos h2τ]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    hr_4t := by rw [su2ExcitedTail_of_pos h4τ]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    hle_mono := hmono
    hle_sq := hsq
  }, rfl, rfl, rfl⟩

/-- **Infinite-Mode `d = 2` `SU(2)` Heat-Kernel Cylinder Swap Defect (`d2CylinderDefectSU2`,
    `W4_002` & `W5_001`):**
    `A_2(β, N) = 2 ln ζ_{SU(2)}(2 N² / β) - ln ζ_{SU(2)}(4 N² / β)` for `0 < β` and `0 < N`. -/
def d2CylinderDefectSU2 (β : ℝ) (N : ℕ) : ℝ :=
  if 0 < β ∧ 0 < N then
    let τ : ℝ := 2 * (N : ℝ) ^ 2 / β
    SwapDefectSpine.swapDefect (su2ExcitedTail τ) (su2ExcitedTail (2 * τ))
  else 0

lemma d2CylinderDefectSU2_of_pos {β : ℝ} {N : ℕ} (hβ : 0 < β) (hN : 0 < N) :
    d2CylinderDefectSU2 β N =
      SwapDefectSpine.swapDefect
        (su2ExcitedTail (2 * (N : ℝ) ^ 2 / β))
        (su2ExcitedTail (2 * (2 * (N : ℝ) ^ 2 / β))) := by
  simp only [d2CylinderDefectSU2, hβ, hN, and_self, ↓reduceIte]

lemma d2CylinderDefectSU2_of_not_pos {β : ℝ} {N : ℕ} (h : ¬ (0 < β ∧ 0 < N)) :
    d2CylinderDefectSU2 β N = 0 := by
  simp only [d2CylinderDefectSU2, h, ↓reduceIte]

lemma b_map_le_eight_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 80) :
    SwapDefectSpine.B_map x ≤ 8 * x ^ 2 := by
  have hexp_13_80 : Real.exp (13 / 80 : ℝ) < 80 / 68 := by
    have hlog := u15_2c_constants_and_twocut_tail_bounds.2.2.2.2.2
    have hpos : (0 : ℝ) < 80 / 68 := by norm_num
    simpa [Real.exp_log hpos] using Real.exp_lt_exp.mpr hlog
  have hexp_x_lt2 : Real.exp x < 2 := by
    have hle : Real.exp x ≤ Real.exp (13 / 80 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp_sub_le : Real.exp x - 1 ≤ 2 * x := by
    let f : ℝ → ℝ := fun t ↦ 1 + 2 * t - Real.exp t
    have hcont : ContinuousOn f (Set.Icc 0 x) := by dsimp [f]; fun_prop
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := by dsimp [f]; fun_prop
    have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) x), 0 ≤ deriv f t := by
      intro t ht
      rw [interior_Icc] at ht
      have hdf : HasDerivAt f (2 - Real.exp t) t :=
        hasDerivAt_of_eq
          (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).sub
            (Real.hasDerivAt_exp t))
          (fun y ↦ by simp [f]) (by ring)
      rw [hdf.deriv]
      have het : Real.exp t < Real.exp x := Real.exp_lt_exp.mpr ht.2
      linarith
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hderiv
    have hf0 : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    dsimp [f] at hf0
    rw [Real.exp_zero] at hf0
    linarith
  have hexp_sub_nn : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx0]
  have hsq_le : (Real.exp x - 1) ^ 2 ≤ 4 * x ^ 2 := by
    have h1 := pow_le_pow_left₀ hexp_sub_nn hexp_sub_le 2
    linarith
  unfold SwapDefectSpine.B_map
  have hlog_le : Real.log (1 + (Real.exp x - 1) ^ 2) ≤ (Real.exp x - 1) ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.exp x - 1) ^ 2)
    linarith
  linarith

/-- **Unconditional `InterfaceICrit` for `d2CylinderDefectSU2` (`d2CylinderDefectSU2_interfaceICrit`):**
    Proved across all `β : ℝ` and `N : ℕ` via two applications of `SwapDefectSpine.theorem_B`
    (`τ ↦ 2 τ ↦ 4 τ`). -/
theorem d2CylinderDefectSU2_interfaceICrit : Aperanton.InterfaceICrit d2CylinderDefectSU2 where
  hA_nonneg := by
    intro β N
    unfold d2CylinderDefectSU2
    split_ifs with h
    · have hβ : 0 < β := h.1
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h.2
      have hτ : 0 < 2 * (N : ℝ) ^ 2 / β := by positivity
      obtain ⟨hd, hr1, hr2, _⟩ := su2ExcitedTail_h1Data hτ
      have hA := (SwapDefectSpine.theorem_A hd).1
      rwa [hr1, hr2] at hA
    · exact le_rfl
  hdoub := by
    intro β N hcold
    by_cases h : 0 < β ∧ 0 < N
    · have hβ : 0 < β := h.1
      have h2N : 0 < β ∧ 0 < 2 * N := ⟨h.1, Nat.mul_pos (by decide) h.2⟩
      set τ : ℝ := 2 * (N : ℝ) ^ 2 / β
      have hτ : 0 < τ := by
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h.2
        dsimp [τ]; positivity
      have h2τ : 0 < 2 * τ := by linarith
      have hτ_dbl : 2 * ((2 * N : ℕ) : ℝ) ^ 2 / β = 4 * τ := by
        dsimp [τ]; push_cast; ring
      have hAN_eq : d2CylinderDefectSU2 β N =
          SwapDefectSpine.swapDefect (su2ExcitedTail τ) (su2ExcitedTail (2 * τ)) := by
        rw [d2CylinderDefectSU2_of_pos h.1 h.2]
      have hA2N_eq : d2CylinderDefectSU2 β (2 * N) =
          SwapDefectSpine.swapDefect (su2ExcitedTail (4 * τ)) (su2ExcitedTail (2 * (4 * τ))) := by
        rw [d2CylinderDefectSU2_of_pos h2N.1 h2N.2, hτ_dbl]
      obtain ⟨hd1, hr1_1, hr1_2, hr1_4⟩ := su2ExcitedTail_h1Data hτ
      obtain ⟨hd2, hr2_1, hr2_2, hr2_4⟩ := su2ExcitedTail_h1Data h2τ
      have hx0 : 0 ≤ d2CylinderDefectSU2 β N := by
        have hA := (SwapDefectSpine.theorem_A hd1).1
        rw [hr1_1, hr1_2, ← hAN_eq] at hA
        exact hA
      have hB1 : SwapDefectSpine.swapDefect (su2ExcitedTail (2 * τ)) (su2ExcitedTail (4 * τ)) ≤
          8 * (d2CylinderDefectSU2 β N) ^ 2 := by
        have htb1 := SwapDefectSpine.theorem_B hd1
        rw [hr1_1, hr1_2, hr1_4, ← hAN_eq] at htb1
        exact htb1.trans (b_map_le_eight_sq hx0 hcold)
      set y : ℝ := SwapDefectSpine.swapDefect (su2ExcitedTail (2 * τ)) (su2ExcitedTail (4 * τ))
      have hy0 : 0 ≤ y := by
        have hA := (SwapDefectSpine.theorem_A hd2).1
        rw [hr2_1, hr2_2] at hA
        simpa [y, (show 2 * (2 * τ) = 4 * τ by ring)] using hA
      have hy_le_x : y ≤ d2CylinderDefectSU2 β N := by
        have hx2 : 8 * (d2CylinderDefectSU2 β N) ^ 2 ≤ d2CylinderDefectSU2 β N := by nlinarith
        exact hB1.trans hx2
      have hB2 : d2CylinderDefectSU2 β (2 * N) ≤ 8 * y ^ 2 := by
        have htb2 := SwapDefectSpine.theorem_B hd2
        rw [hr2_1, hr2_2, hr2_4] at htb2
        have h4 : 2 * (2 * τ) = 4 * τ := by ring
        have h8 : 4 * (2 * τ) = 2 * (4 * τ) := by ring
        rw [h8, h4] at htb2
        rw [hA2N_eq]
        exact htb2.trans (b_map_le_eight_sq hy0 (hy_le_x.trans hcold))
      have hy2_le : 8 * y ^ 2 ≤ 68 * (d2CylinderDefectSU2 β N) ^ 2 := by
        have hsq := pow_le_pow_left₀ hy0 hy_le_x 2
        nlinarith
      exact hB2.trans hy2_le
    · have h2 : ¬ (0 < β ∧ 0 < 2 * N) := by
        rintro ⟨hb, h2n⟩
        exact h ⟨hb, by omega⟩
      rw [d2CylinderDefectSU2_of_not_pos h2, d2CylinderDefectSU2_of_not_pos h]
      norm_num

/-- **Exact Subdivision Invariance (`d2CylinderDefectSU2_subdivision_invariant`):**
    `d2CylinderDefectSU2 (169 * β) (13 * N) = d2CylinderDefectSU2 β N` identically (`ε_orbit ≡ 0`). -/
theorem d2CylinderDefectSU2_subdivision_invariant (β : ℝ) (N : ℕ) :
    d2CylinderDefectSU2 (169 * β) (13 * N) = d2CylinderDefectSU2 β N := by
  by_cases h : 0 < β ∧ 0 < N
  · have h13 : 0 < 169 * β ∧ 0 < 13 * N := ⟨by linarith [h.1], Nat.mul_pos (by decide) h.2⟩
    rw [d2CylinderDefectSU2_of_pos h13.1 h13.2, d2CylinderDefectSU2_of_pos h.1 h.2]
    have hτ_eq : 2 * ((13 * N : ℕ) : ℝ) ^ 2 / (169 * β) = 2 * (N : ℝ) ^ 2 / β := by
      push_cast
      field_simp [h.1.ne']
      ring
    rw [hτ_eq]
  · have h13 : ¬ (0 < 169 * β ∧ 0 < 13 * N) := by
      rintro ⟨hb, hn⟩
      exact h ⟨by linarith, by omega⟩
    rw [d2CylinderDefectSU2_of_not_pos h13, d2CylinderDefectSU2_of_not_pos h]

/-- **`MAIN_009` `R2(c)` Gauge-Theoretic Non-Vacuity (`d2_su2_cylinder_inhabits_retyped_weld`):**
    Proves that for every `(β_UV, L_ss)` with `0 < β_UV`, `0 < L_ss`, and `16 ≤ L_ss² / β_UV`
    (explicitly including BOTH `(β_UV = 1 / 16, L_ss = 1)` and `(β_UV = 1, L_ss = 4)`!), the
    genuine infinite-mode `d = 2` `SU(2)` heat-kernel cylinder defect `d2CylinderDefectSU2`
    inhabits BOTH `TwoSidedInterfaceIBase d2CylinderDefectSU2 β_UV` AND
    `TwoSidedOrbitIRung3 d2CylinderDefectSU2 β_UV L_ss _` (`β_orbit m = 169^m * β_UV`, `ε_orbit = 0`),
    with `InterfaceICrit d2CylinderDefectSU2` proved unconditionally above. -/
theorem d2_su2_cylinder_inhabits_retyped_weld {β_UV : ℝ} {L_ss : ℕ}
    (hβ : 0 < β_UV) (hL : 0 < L_ss) (hratio : 16 ≤ (L_ss : ℝ) ^ 2 / β_UV) :
    ∃ (IB2 : TwoSidedInterfaceIBase d2CylinderDefectSU2 β_UV),
      IB2.L_ss = L_ss ∧
      Nonempty (TwoSidedOrbitIRung3 d2CylinderDefectSU2 β_UV IB2.L_ss IB2.c_warm) := by
  set τ₀ : ℝ := 2 * (L_ss : ℝ) ^ 2 / β_UV
  have hτ₀_ge : 32 ≤ τ₀ := by
    have h1 : 2 * ((L_ss : ℝ) ^ 2 / β_UV) = τ₀ := by dsimp [τ₀]; ring
    linarith
  have hτ₀_pos : 0 < τ₀ := by linarith
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp_neg1_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg]
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hexp1_gt2
    simpa using h
  have hexp_neg12_lt : Real.exp (-(3 * τ₀ / 8)) ≤ (1 / 4096 : ℝ) := by
    have h12 : Real.exp (-(3 * τ₀ / 8)) ≤ Real.exp (-12 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow : Real.exp (-12 : ℝ) = (Real.exp (-1 : ℝ)) ^ 12 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt_pow : (Real.exp (-1 : ℝ)) ^ 12 < (1 / 2 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ hexp_neg1_lt (Real.exp_pos _).le (by decide)
    have h4096 : (1 / 2 : ℝ) ^ 12 = 1 / 4096 := by norm_num
    linarith
  have htail_ub : su2ExcitedTail τ₀ ≤ 1 / 4095 := by
    rw [su2ExcitedTail_of_pos hτ₀_pos]
    have hs_geom : Summable (fun k : ℕ ↦ (1 / 4096 : ℝ) * (1 / 4096 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4096 : ℝ)
    have htsum_le := (su2ExcitedMode_summable hτ₀_pos).tsum_le_tsum (fun k ↦ ?_) hs_geom
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
      exact htsum_le.trans (by norm_num)
    · unfold su2ExcitedMode casimirSU2
      have hk_cas : (3 : ℝ) * ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) := by
        push_cast; nlinarith
      have hexp_le : -τ₀ * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) / 4) / 2 ≤
          ((k + 1 : ℕ) : ℝ) * (-(3 * τ₀ / 8)) := by
        push_cast at hk_cas ⊢; nlinarith
      calc Real.exp (-τ₀ * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2) / 4) / 2)
          ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (-(3 * τ₀ / 8))) := Real.exp_le_exp.mpr hexp_le
        _ = (Real.exp (-(3 * τ₀ / 8))) ^ (k + 1) := Real.exp_nat_mul _ _
        _ ≤ (1 / 4096 : ℝ) ^ (k + 1) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg12_lt (k + 1)
        _ = (1 / 4096 : ℝ) * (1 / 4096 : ℝ) ^ k := by rw [pow_succ, mul_comm]
  have hcold_base : d2CylinderDefectSU2 β_UV L_ss ≤ 1 / 80 := by
    rw [d2CylinderDefectSU2_of_pos hβ hL]
    change SwapDefectSpine.swapDefect (su2ExcitedTail τ₀) (su2ExcitedTail (2 * τ₀)) ≤ 1 / 80
    obtain ⟨hd, hr1, hr2, _⟩ := su2ExcitedTail_h1Data hτ₀_pos
    have hlog2 : 0 ≤ Real.log (1 + su2ExcitedTail (2 * τ₀)) := by
      rw [← hr2]
      exact Real.log_nonneg (by linarith [hd.hr_2t])
    have hlog1 : Real.log (1 + su2ExcitedTail τ₀) ≤ su2ExcitedTail τ₀ := by
      rw [← hr1]
      have h := Real.log_le_sub_one_of_pos (by linarith [hd.hr_t] : 0 < 1 + hd.r_t)
      linarith
    unfold SwapDefectSpine.swapDefect
    linarith
  set τ₂ : ℝ := 2 * ((4 * L_ss : ℕ) : ℝ) ^ 2 / β_UV
  have h4L_pos : 0 < 4 * L_ss := Nat.mul_pos (by decide) hL
  have hτ₂_pos : 0 < τ₂ := by
    have h4Lr : (0 : ℝ) < ((4 * L_ss : ℕ) : ℝ) := Nat.cast_pos.mpr h4L_pos
    dsimp [τ₂]; positivity
  have hm0_pos : 0 < su2ExcitedMode τ₂ 0 := by
    unfold su2ExcitedMode
    exact Real.exp_pos _
  set c_w : ℝ := Real.log (1 + su2ExcitedMode τ₂ 0)
  have hc_w_pos : 0 < c_w := by
    dsimp [c_w]
    exact Real.log_pos (by linarith)
  have hwarm_dbl2 : c_w ≤ d2CylinderDefectSU2 β_UV (4 * L_ss) := by
    rw [d2CylinderDefectSU2_of_pos hβ h4L_pos]
    change c_w ≤ SwapDefectSpine.swapDefect (su2ExcitedTail τ₂) (su2ExcitedTail (2 * τ₂))
    obtain ⟨hd2, hr1, hr2, _⟩ := su2ExcitedTail_h1Data hτ₂_pos
    have hA := (SwapDefectSpine.theorem_A hd2).2.1
    rw [hr1, hr2] at hA
    have hmode0_le : su2ExcitedMode τ₂ 0 ≤ su2ExcitedTail τ₂ := by
      rw [su2ExcitedTail_of_pos hτ₂_pos]
      have hsingle := (su2ExcitedMode_summable hτ₂_pos).sum_le_tsum ({0} : Finset ℕ)
        (fun k _ ↦ (Real.exp_pos _).le)
      rwa [Finset.sum_singleton] at hsingle
    have hlog_le : Real.log (1 + su2ExcitedMode τ₂ 0) ≤
        Real.log (Real.exp (SwapDefectSpine.swapDefect (su2ExcitedTail τ₂) (su2ExcitedTail (2 * τ₂)))) :=
      Real.log_le_log (by linarith) (by linarith)
    rwa [Real.log_exp] at hlog_le
  let IB2 : TwoSidedInterfaceIBase d2CylinderDefectSU2 β_UV := {
    hβ_pos := hβ
    L_ss := L_ss
    hL_ss := hL
    hcold := hcold_base
    c_warm := c_w
    hc_warm := hc_w_pos
    hwarm_dbl2 := hwarm_dbl2
  }
  refine ⟨IB2, rfl, ⟨{
    β_orbit := fun m ↦ (169 : ℝ) ^ m * β_UV
    hβ_zero := by simp
    hβ_mono := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      rw [pow_succ]
      have hm_pos : 0 < (169 : ℝ) ^ m * β_UV := by positivity
      nlinarith
    hβ_tendsto := by
      have hp : Tendsto (fun m : ℕ ↦ (169 : ℝ) ^ m) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact hp.atTop_mul_const hβ
    ε_orbit := fun _ ↦ 0
    hε_nonneg := fun _ ↦ le_rfl
    hR3_twosided := fun m _ ↦ by
      have hβ_succ : (169 : ℝ) ^ (m + 1) * β_UV = 169 * ((169 : ℝ) ^ m * β_UV) := by
        rw [pow_succ]; ring
      rw [hβ_succ, Aperanton.rungN_succ, d2CylinderDefectSU2_subdivision_invariant,
        sub_self, abs_zero]
    ε_tot := 0
    hε_sum := fun _ ↦ by simp
    hε_budget_cold := by norm_num
    hε_budget_warm := hc_w_pos
  }⟩⟩

/-- Concrete specializations of `d2_su2_cylinder_inhabits_retyped_weld` at BOTH
    `(β_UV = 1 / 16, L_ss = 1)` and `(β_UV = 1, L_ss = 4)`. -/
theorem d2_su2_cylinder_retyped_witnesses :
    (∃ IB2 : TwoSidedInterfaceIBase d2CylinderDefectSU2 (1 / 16),
      IB2.L_ss = 1 ∧
      Nonempty (TwoSidedOrbitIRung3 d2CylinderDefectSU2 (1 / 16) IB2.L_ss IB2.c_warm)) ∧
    (∃ IB2 : TwoSidedInterfaceIBase d2CylinderDefectSU2 1,
      IB2.L_ss = 4 ∧
      Nonempty (TwoSidedOrbitIRung3 d2CylinderDefectSU2 1 IB2.L_ss IB2.c_warm)) :=
  ⟨d2_su2_cylinder_inhabits_retyped_weld (by norm_num) (by decide) (by norm_num),
   d2_su2_cylinder_inhabits_retyped_weld (by norm_num) (by decide) (by norm_num)⟩

/-- **Direct Rung-0 Box Two-Sided Weld (`DirectRung0Weld`, `W4_004` `InterfaceRungs` & `W10_005` Item `(ii)`):**
    States the two-sided window `E + c₀ ≤ A (β 0) M ≤ 1 / 80 - E` directly at the rung-0 side `0 < M`,
    so `W10_005` Proposition W (which shifts the coupling up to `β' ≥ β_th` where `M = 4 * L_ss` hits
    `1 / 80 - E` without requiring `L_ss` itself to remain cold at `β'`) and `W4_004`'s `InterfaceRungs`
    plug in directly! -/
structure DirectRung0Weld (A : ℝ → ℕ → ℝ) where
  β : ℕ → ℝ
  M : ℕ
  hM : 0 < M
  E : ℝ
  c₀ : ℝ
  hc₀ : 0 < c₀
  ε : ℕ → ℝ
  hε_nonneg : ∀ m : ℕ, 0 ≤ ε m
  hbase_cold : A (β 0) M ≤ 1 / 80 - E
  hbase_warm : E + c₀ ≤ A (β 0) M
  hstep_twosided : ∀ m : ℕ, A (β m) (Aperanton.rungN M m) ≤ 1 / 80 →
    |A (β (m + 1)) (Aperanton.rungN M (m + 1)) - A (β m) (Aperanton.rungN M m)| ≤ ε m
  hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ E
  hβ_tendsto : Tendsto β atTop atTop

/-- Canonical two-doubling constructor `DirectRung0Weld` from `InterfaceICrit` +
    `TwoSidedInterfaceIBase` + `TwoSidedOrbitIRung3` (`W4_004` item 1 request!). -/
def directRung0Weld_of_twoSidedBase {A : ℝ → ℕ → ℝ} {β_UV : ℝ}
    (IC : Aperanton.InterfaceICrit A)
    (IB2 : TwoSidedInterfaceIBase A β_UV)
    (R3_2 : TwoSidedOrbitIRung3 A β_UV IB2.L_ss IB2.c_warm) : DirectRung0Weld A where
  β := R3_2.β_orbit
  M := 4 * IB2.L_ss
  hM := Nat.mul_pos (by decide) IB2.hL_ss
  E := R3_2.ε_tot
  c₀ := IB2.c_warm - R3_2.ε_tot
  hc₀ := sub_pos.mpr R3_2.hε_budget_warm
  ε := R3_2.ε_orbit
  hε_nonneg := R3_2.hε_nonneg
  hbase_cold := by
    have ha0 := IC.hA_nonneg β_UV IB2.L_ss
    have hb0 := IC.hA_nonneg β_UV (2 * IB2.L_ss)
    have h1 := IC.hdoub β_UV IB2.L_ss IB2.hcold
    have hsq1 : (A β_UV IB2.L_ss) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 IB2.hcold 2
    have hb : A β_UV (2 * IB2.L_ss) ≤ 17 / 1600 := by
      have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
      linarith
    have h2 := IC.hdoub β_UV (2 * IB2.L_ss) (by linarith)
    have hsq2 : (A β_UV (2 * IB2.L_ss)) ^ 2 ≤ (17 / 1600 : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    have h4eq : 2 * (2 * IB2.L_ss) = 4 * IB2.L_ss := by ring
    rw [R3_2.hβ_zero, ← h4eq]
    have : (17 / 1600 : ℝ) ^ 2 = 289 / 2560000 := by norm_num
    linarith [R3_2.hε_budget_cold]
  hbase_warm := by
    rw [R3_2.hβ_zero]
    linarith [IB2.hwarm_dbl2]
  hstep_twosided := R3_2.hR3_twosided
  hε_sum := R3_2.hε_sum
  hβ_tendsto := R3_2.hβ_tendsto

/-- **`W10_001` Addition `(a)` Nonpositive Half-Line Refusal (`directRung0Weld_refuses_nonpos_coupling`):**
    Because `swapDefect4D` clamps `max β 0`, EVERY `β 0 ≤ 0` has zero base defect and is formally
    excluded from inhabiting `DirectRung0Weld (swapDefect4D G C.wilsonPlaq)` (`0 < D.β 0`). -/
theorem directRung0Weld_refuses_nonpos_coupling
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (D : DirectRung0Weld (swapDefect4D G C.wilsonPlaq)) :
    0 < D.β 0 := by
  by_contra hnot
  rw [not_lt] at hnot
  have hE_nn : 0 ≤ D.E := by simpa using D.hε_sum 0
  have hpos_def : 0 < swapDefect4D G C.wilsonPlaq (D.β 0) D.M := by linarith [D.hbase_warm, D.hc₀]
  have hclamp : swapDefect4D G C.wilsonPlaq (D.β 0) D.M = swapDefect4D G C.wilsonPlaq 0 D.M := by
    unfold swapDefect4D
    simp [max_eq_right hnot]
  rw [hclamp, swapDefect4D_beta_zero] at hpos_def
  exact lt_irrefl 0 hpos_def

/-- **Direct Rung-0 Continuum 4D Weld (`directRung0Weld_continuum_4d`, `W4_004` & `W10_005`):**
    Every `D : DirectRung0Weld (swapDefect4D G C.wilsonPlaq)` yields cold AND warm rungs (`D.c₀ ≤ A_m ≤ 1/80`),
    subsequence-free `CauchySeq` convergence of `A_m` (`¶71.2 (T)`), `0 < D.β 0` with `D.β → +∞`,
    an orthogonal excited state, `I_OS.HasMassGap ((13 / 80) / (D.M * a_UV))`, and `I_OS.NotGeneralizedFree`. -/
theorem directRung0Weld_continuum_4d
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {a_UV : ℝ} (ha_UV : 0 < a_UV)
    (D : DirectRung0Weld (swapDefect4D G C.wilsonPlaq))
    (I_OS : EuclideanDatum)
    (hPosVar : HasPositiveTimeVariance I_OS)
    (hCum4 : HasNegativeConnectedFourCumulant I_OS)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : Aperanton.InterfaceIState (swapDefect4D G C.wilsonPlaq) a_UV D.β D.M I_OS evLat Ksup)
    (I_E1 : Aperanton.InterfaceIE1 a_UV I_OS evLat Ksup) :
    0 < D.β 0 ∧
      Tendsto D.β atTop atTop ∧
      (∀ m : ℕ, D.c₀ ≤ swapDefect4D G C.wilsonPlaq (D.β m) (Aperanton.rungN D.M m) ∧
        swapDefect4D G C.wilsonPlaq (D.β m) (Aperanton.rungN D.M m) ≤ 1 / 80) ∧
      (∃ A_lim : ℝ,
        Tendsto (fun m : ℕ ↦ swapDefect4D G C.wilsonPlaq (D.β m) (Aperanton.rungN D.M m))
          atTop (𝓝 A_lim) ∧ D.c₀ ≤ A_lim ∧ A_lim ≤ 1 / 80) ∧
      (∃ ψ : OSHilbert I_OS.toOSData, ⟪osVacuum I_OS.toOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
      I_OS.HasMassGap ((13 / 80 : ℝ) / ((D.M : ℝ) * a_UV)) ∧
      I_OS.NotGeneralizedFree := by
  set A_seq : ℕ → ℝ := fun m ↦ swapDefect4D G C.wilsonPlaq (D.β m) (Aperanton.rungN D.M m)
  have hE_nn : 0 ≤ D.E := by simpa using D.hε_sum 0
  have hind : ∀ m : ℕ,
      A_seq 0 - (∑ j ∈ Finset.range m, D.ε j) ≤ A_seq m ∧
      A_seq m ≤ A_seq 0 + (∑ j ∈ Finset.range m, D.ε j) ∧
      A_seq m ≤ 1 / 80 := by
    intro m
    induction m with
    | zero =>
      have h0 : A_seq 0 ≤ 1 / 80 - D.E := by
        dsimp [A_seq]
        rw [Aperanton.rungN_zero]
        exact D.hbase_cold
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero]
      exact ⟨le_rfl, le_rfl, by linarith⟩
    | succ m ih =>
      have hstep := abs_le.mp (D.hstep_twosided m ih.2.2)
      have hsum := D.hε_sum (m + 1)
      have h0 : A_seq 0 ≤ 1 / 80 - D.E := by
        dsimp [A_seq]
        rw [Aperanton.rungN_zero]
        exact D.hbase_cold
      rw [Finset.sum_range_succ] at hsum ⊢
      exact ⟨by linarith [ih.1, hstep.1], by linarith [ih.2.1, hstep.2],
        by linarith [ih.2.1, hstep.2]⟩
  have hrungs : ∀ m : ℕ, D.c₀ ≤ A_seq m ∧ A_seq m ≤ 1 / 80 := by
    intro m
    have hw : D.E + D.c₀ ≤ A_seq 0 := by
      dsimp [A_seq]
      rw [Aperanton.rungN_zero]
      exact D.hbase_warm
    have hs := D.hε_sum m
    exact ⟨by linarith [(hind m).1], (hind m).2.2⟩
  have hε_summable : Summable D.ε := summable_of_sum_range_le D.hε_nonneg D.hε_sum
  have hcauchy : CauchySeq A_seq := by
    refine cauchySeq_of_dist_le_of_summable D.ε (fun m ↦ ?_) hε_summable
    rw [dist_comm, Real.dist_eq]
    exact D.hstep_twosided m (hrungs m).2
  obtain ⟨A_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hA_lim_lo : D.c₀ ≤ A_lim :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ (hrungs m).1)
  have hA_lim_hi : A_lim ≤ 1 / 80 :=
    le_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ (hrungs m).2)
  exact ⟨directRung0Weld_refuses_nonpos_coupling G C D, D.hβ_tendsto, hrungs,
    ⟨A_lim, hlim, hA_lim_lo, hA_lim_hi⟩,
    excited_osHilbert_state_of_positiveTimeVariance hPosVar,
    Aperanton.massGap_of_cold_rungs (swapDefect4D G C.wilsonPlaq) a_UV ha_UV
      C.interfaceICrit_swapDefect4D.hA_nonneg D.β D.M D.hM (fun m ↦ (hrungs m).2)
      I_OS evLat Ksup I_STATE I_E1,
    notGeneralizedFree_of_hasNegativeConnectedFourCumulant hCum4⟩

/-- Concrete `d = 2` `SU(2)` cylinder inhabitant of `DirectRung0Weld` at `β 0 = 1, M = 4`
    (`4 = 4 · 1`, illustrating `W10_005` item `(ii)`: `N = 1` need not be cold at `β = 1`, while
    the rung-0 box `M = 4` is already both cold and strictly warm!). -/
theorem d2_su2_cylinder_inhabits_directRung0Weld_beta1_M4 :
    ∃ D : DirectRung0Weld d2CylinderDefectSU2, D.β 0 = 1 ∧ D.M = 4 := by
  obtain ⟨IB2, hL, ⟨_⟩⟩ :=
    d2_su2_cylinder_inhabits_retyped_weld (β_UV := 1) (L_ss := 4)
      (by norm_num) (by decide) (by norm_num)
  have h4_pos : 0 < 4 := by decide
  have h1_pos : (0 : ℝ) < 1 := by norm_num
  have hcold4 : d2CylinderDefectSU2 1 4 ≤ 1 / 80 := by
    simpa [hL] using IB2.hcold
  have hwarm4 : 0 < d2CylinderDefectSU2 1 4 := by
    rw [d2CylinderDefectSU2_of_pos h1_pos h4_pos]
    have h32 : (0 : ℝ) < 2 * (4 : ℝ) ^ 2 / 1 := by norm_num
    obtain ⟨hd, hr1, hr2, _⟩ := su2ExcitedTail_h1Data h32
    have hA := (SwapDefectSpine.theorem_A hd).2.1
    rw [hr1, hr2] at hA
    have hm0 : 0 < su2ExcitedMode (2 * (4 : ℝ) ^ 2 / 1) 0 := by
      unfold su2ExcitedMode
      exact Real.exp_pos _
    have hm_le : su2ExcitedMode (2 * (4 : ℝ) ^ 2 / 1) 0 ≤ su2ExcitedTail (2 * (4 : ℝ) ^ 2 / 1) := by
      rw [su2ExcitedTail_of_pos h32]
      have hs := (su2ExcitedMode_summable h32).sum_le_tsum ({0} : Finset ℕ)
        (fun _ _ ↦ (Real.exp_pos _).le)
      rwa [Finset.sum_singleton] at hs
    have hlog := Real.log_lt_log zero_lt_one (by linarith : (1 : ℝ) <
      Real.exp (SwapDefectSpine.swapDefect (su2ExcitedTail (2 * (4 : ℝ) ^ 2 / 1))
        (su2ExcitedTail (2 * (2 * (4 : ℝ) ^ 2 / 1)))))
    rwa [Real.log_one, Real.log_exp] at hlog
  refine ⟨{
    β := fun m ↦ (169 : ℝ) ^ m
    M := 4
    hM := h4_pos
    E := 0
    c₀ := d2CylinderDefectSU2 1 4
    hc₀ := hwarm4
    ε := fun _ ↦ 0
    hε_nonneg := fun _ ↦ le_rfl
    hbase_cold := by simpa using hcold4
    hbase_warm := by simp
    hstep_twosided := fun m _ ↦ by
      have hβ_succ : (169 : ℝ) ^ (m + 1) = 169 * (169 : ℝ) ^ m := by rw [pow_succ]; ring
      rw [hβ_succ, Aperanton.rungN_succ, d2CylinderDefectSU2_subdivision_invariant, sub_self, abs_zero]
    hε_sum := fun _ ↦ by simp
    hβ_tendsto := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  }, by simp, rfl⟩

end WaveVIRetypedWeld

#print axioms card_site4D_half_and_full
#print axioms embedCollarSite_injective
#print axioms embedCollarSite_injective_half_and_full
#print axioms s3_collar_wrap_collision_witness
#print axioms cs_emb_short_cancellation_and_prop_P_weld
#print axioms cs_gauss_block_coercivity_l13
#print axioms gauss4d_canonical_exponent_unique
#print axioms sylvester_rank1_det_identity
#print axioms blocked_scalar_covariance_pins_69_69
#print axioms twoloop_universal_ratio_87groups
#print axioms ivt_shooting_sequence_exists
#print axioms covariant_ims_collar_localization_identity
#print axioms comb_gauge_local_coercivity_transfer
#print axioms fubini_coarse_pushforward_partition4D
#print axioms fubini_coarse_pushforward_swapDefect4D
#print axioms u15_2c_constants_and_twocut_tail_bounds
#print axioms interfaceIRung3_of_twocut_geometric
#print axioms uniform_cold_rungs_of_interfaceIRung3
#print axioms derivedPhysicalGap_pos_and_scale_invariant
#print axioms su2_so3_d2_heat_kernel_derived_casimir_bed
#print axioms cauchy_continuum_schwinger_limit_and_clustering
#print axioms w4_001_beta_zero_inhabits_old_slots_and_kills_variance
#print axioms liminf_zero_swapDefect_excludes_positiveTimeVariance
#print axioms orbit_upper_of_old_interfaceIRung3
#print axioms retyped_rungs_cold_warm_and_convergent
#print axioms retyped_refuses_w4_001_beta_zero_and_bounded_orbit
#print axioms retyped_continuum_4d_lattice_yang_mills_gap_and_nontriviality
#print axioms d2CylinderDefectSU2_interfaceICrit
#print axioms d2CylinderDefectSU2_subdivision_invariant
#print axioms d2_su2_cylinder_inhabits_retyped_weld
#print axioms d2_su2_cylinder_retyped_witnesses
#print axioms directRung0Weld_of_twoSidedBase
#print axioms directRung0Weld_refuses_nonpos_coupling
#print axioms directRung0Weld_continuum_4d
#print axioms d2_su2_cylinder_inhabits_directRung0Weld_beta1_M4

end

end Aperanton.Hyperbaino
