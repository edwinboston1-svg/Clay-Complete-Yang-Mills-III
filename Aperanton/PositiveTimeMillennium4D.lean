/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# From data on a compact group, one hypothesis on cold boxes and one on the correlators, to a
# structure with the functionals, the Hilbert space, the gap and the four clause structures

Namespace `Aperanton.PositiveTimeMillennium4D`. The module imports Mathlib alone. It is the
text of root 1373 (`TwoWallsToClayMillennium4D`) with the fields `osState`, `hOS_vac_inner` and
`hOS_time_bridge` of its two structures on the tests supported at positive times
(`positiveTimeTests`), and with the field `hf_positive : f_var ∈ positiveTimeTests`. Root
`OSSupport` proves that the target structure of root 1373, where those fields are asked of
every test of one point, has no inhabitant.

## The objects
* `Spacetime4 = Fin 4 → ℝ`, `SpacetimeN n`; `euclidNormSq4`, `minkowskiSq4`, `timeRefl4`,
  `timeVec4`, `ClosedForwardCone4D`, `properTime4D`; `E4Group = ℝ⁴ × O(4)` with `e4Act`;
  `PoincareProper4D` with `poincareTrans`.
* `OffDiagSchwartzSubmodule n`: the Schwartz functions of `n` points of `ℝ⁴` that vanish outside
  a bounded set of configurations whose points keep a positive distance from one another.
* `ursellPoly4`: the fourth cumulant as a polynomial in the moments (fifteen terms);
  `OffDiagQuadruple4D`: four test functions of one point with their products of two, three and
  four; `ursellCumulant4 S Q`: `ursellPoly4` of a family of functionals `S` on `Q`.
* `Torus4D L`, `LinkConfig G L`, `gaugeAct`; `LocalGaugeField4D G L r`: a continuous function of
  a site and a configuration, unchanged under `gaugeAct`, that at the site `x` depends only on
  the links at sites within `r` of `x`.
* `positiveTimeTests`: the tests of one point that vanish outside the times `x 0 ≥ δ`, for some
  `δ > 0` that may depend on the test; a submodule of `OffDiagSchwartzSubmodule 1`.
  `positiveTime_tests_separate`: for two such tests `f`, `g` and `t ≥ 0`, where
  `star (f (timeRefl4 (x 0))) * g (x 1 - timeVec4 t)` is not zero the point `x 0` has a
  negative time and the point `x 1` a positive time.
* `oneLoopSlope c_R = (11 / (24 π²)) c_R`. `CompactSimpleGaugeData4D G`: a number `dimG ≥ 3`,
  `c_R > 0`, two elements of `G` that do not commute, `G` infinite, a continuous class function
  `wilsonPlaq`, a function `swapDefect ≥ 0` of a coupling and a side with
  `swapDefect β (2 N) ≤ 68 (swapDefect β N)²` where `swapDefect β N ≤ 1 / 80`, and a family
  `latticeSchwinger` that on a field with the constant value `c` gives `c ^ n * ∫ F`. The
  function `swapDefect` and the family `latticeSchwinger` are fields of the structure.
* `twoLoopStep`, `twoLoopOrbit`, `twoLoopSpacing`, `ColdAlong`, `ColdScale`, `TunedWithin`,
  `SummableTwoLoopColdChain`, `PowerTolerantOrbitStep4D`: as in root 1368.
* `section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP`: with `a = c₁ log 2`, the largest of `β_uv₀`,
  `c₁`, `1`, `a / 2`, `√(2 C_β / a) + 1`, `2 C₂ / κ_KP + 1` and `(12800 C_bd C₂ / a)² + 1`.
* `Section5RGPolymerStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP`: `A ≥ 0`, the doubling
  `A y (2 N) ≤ 68 (A y N)²` on cold boxes, and every cold box `(y, N)` with `N ≥ 1`,
  `y ≥ β_uv₀` and `2 C₂ / y ^ (3 / 2) < κ_KP` has a coupling `y'` with `|y' - T y| ≤ C_β / y²`
  and `A y' (2 N) ≤ A y N + C_bd (2 C₂ / y ^ (3 / 2))`.
* `Wall1ColdRoute4D A c₁`: one of five hypotheses (one cold box above the threshold with the
  step; a finite sequence of couplings with increments at most `3 / 1600` that ends above the
  threshold, with the step; a `PowerTolerantOrbitStep4D`; a cold orbit; a cold chain).
* `JW1MultiChannelCurvature4D`, `JW2AsymptoticFreedom4D`, `JW3StressEnergyTensor4D`,
  `JW4ShortDistanceOPE4D`: four structures of data on a Hilbert space and on the functionals
  (channels with unbounded dimensions and dense states; a radial two-point function with
  `r⁸ (log (1 / r))² S₂_rad r → c_AF > 0`; symmetric conserved operators `T_op` with a nonzero
  trace part; a function `C_id` with the same limit).
* `ClayMillenniumYangMills4D G D`: the target structure (couplings, sides and spacings with
  `L_IR m * a_lat m → ∞`; functionals `schwinger n` that are limits of `D.latticeSchwinger`,
  unchanged under `E4Group` and under permutations, with a positive variance; a separable
  complex Hilbert space with `Ω`, `U_poincare`, `U_tube`, `osState`, `wightman`,
  `wightmanState`; `Δ > 0` with the decay `exp (-Δ τ(y))` on the vectors orthogonal to `Ω`;
  the fixed vectors and the limits of the orbits; a vector `ψ_exc`; a quadruple with a nonzero
  fourth cumulant; `jw1`, …, `jw4`).
* `Wall2CorrelatorWitness4D G D ch ℓ` and `Wall2GroundedCorrelatorControl4D G D`: the data of
  the target along a cold chain `ch` at a length `ℓ`, with bounded orbits of `U_tube` along the
  rays of the cone in the place of its contraction, a vanishing difference under `E4Group` on
  the lattice in the place of the invariance, lattice numbers with a ceiling and a floor in
  the place of the statements on `ψ_exc`, and a floor of the fourth cumulant on the lattice.

## What it proves
* `ursellPoly4_shift_invariant`, `ursellPoly4_wick_eq_zero`, `ursellPoly4_const_eq_zero`,
  `tendsto_ursellCumulant4`: the polynomial does not change when constants are added to the
  four variables; it is zero on the moments of a Gaussian family and of constants; and
  `ursellCumulant4` of convergent functionals converges.
* `local_siteIndependent_const`: on a torus with `4 r + 1 < L`, a `LocalGaugeField4D G L r`
  whose value does not depend on the site is a constant.
* `sum_rpow_neg_three_halves_le`: for `0 < h ≤ B₀`,
  `∑_{j < n} 1 / (B₀ + j h) ^ (3 / 2) ≤ 6 / (h √B₀)`.
* `coldOrbit_of_power_tolerant_step` (`W1a`), `coldChain_of_single_anchor_and_rgStep` (`W1b`),
  `coldChain_of_wall1` (`W1c`): a `PowerTolerantOrbitStep4D` gives a cold orbit on some base
  side `2 ^ r * M₀`; a `Section5RGPolymerStep4D` and one cold box `(y₀, M₀)` with
  `y₀ ≥ section5Threshold …` give a `SummableTwoLoopColdChain` on `2 M₀`; each of the five
  hypotheses gives a `SummableTwoLoopColdChain A c₁`.
* `wall1_gives_coldChain_and_two_scales` (`W1d`): each of the five hypotheses gives a cold
  chain `ch` and `ℓ_* > 0` with `2 ^ m * ch.M * twoLoopSpacing c₁ (ch.y m) → ℓ_*`; for every
  `ε > 0` a rung from which the chain is `ColdAlong`, `ColdScale` and
  `TunedWithin c₁ · · ℓ_* ε`; and for every `k m → ∞`,
  `2 ^ (k m) * (2 ^ m * ch.M) * (ℓ_* / (2 ^ m * ch.M)) → ∞`.
* `os_contraction_of_symm_bounded` (`W2a`), on a complex inner product space: symmetric maps
  `P t`, `t ≥ 0`, with `P (s + t) = P s ∘ P t` and bounded orbits have `‖P t x‖ ≤ ‖x‖`.
* `e4_invariance_of_vanishing_defect` (`W2b`), `excited_state_of_lattice_short_distance_floor`
  (`W2c`), `nongaussian_of_offdiag_ursell4_floor` (`W2d`),
  `asymptotic_freedom_r8_log2_refutes_free_powerlaw` (`W2e`): a difference under `E4Group` that
  tends to zero on the lattice leaves the limit unchanged; from lattice numbers with a ceiling
  `B_exc`, a floor `ε_exc > 0` and the decay at the rate `Δ`: `ψ ≠ 0` and
  `Δ ≤ log (B_exc / ε_exc) / t₀`; a floor `c₄ > 0` of the fourth cumulant on the lattice gives
  a nonzero fourth cumulant of the limit; and `r⁸ (log (1 / r))² S₂_rad r → c_AF > 0` excludes
  `S₂_rad r = c₀ / r⁸`.
* `two_walls_imply_clay_millennium_yang_mills_4D` (`W3`): FROM data `D` on `G`, a
  `Wall1ColdRoute4D D.swapDefect (oneLoopSlope D.c_R)` and a
  `Wall2GroundedCorrelatorControl4D G D`: there are `ℓ_* > 0`, a
  `ClayMillenniumYangMills4D G D` with `0 < Δ`, `log (20 / 17) / ℓ_* ≤ Δ` and
  `Δ ≤ log (B_exc / ε_exc) / t₀`, and a cold chain that for every `ε > 0` is, from some rung
  on, `ColdAlong`, `ColdScale` and `TunedWithin`. The space, the vector, the maps, the
  functionals and the four clause structures are those of the second hypothesis at the chain
  and the length `ℓ_*` of the first.
* `kill_switch_terminal_hot_refutes_wall1`, `kill_switch_conformal_window_refutes_wall1`: where
  every box is hot above a coupling, or where every chain of couplings that tends to infinity
  has a hot rung, no one of the five hypotheses holds.
* `kill_switch_abelian_refutes_gauge_data`, `kill_switch_finite_refutes_gauge_data`: a
  commutative group and a finite group have no `CompactSimpleGaugeData4D`.
* `kill_switch_fixed_torus_refutes_clay_target`,
  `kill_switch_wick_gaussian_refutes_clay_target`,
  `kill_switch_free_proca_powerlaw_refutes_clay_target`,
  `kill_switch_site_independent_refutes_grounded_origin`: in a `ClayMillenniumYangMills4D` the
  physical sides `L_IR m * a_lat m` are not bounded; the functionals are not the moments of a
  Gaussian family; `jw2.S₂_rad` is not `c₀ / r⁸`; and the fields `φ_lat m` are not all
  independent of the site.
* `kill_switch_discontinuous_projection_refutes_strong_cont`: for `Δ > 0` there are symmetric
  contractions `P t` of `ℂ³` with `P 0 = 1` and `P (s + t) = P s ∘ P t` for which
  `P t ψ → ψ` as `t → 0⁺` fails.
-/
set_option autoImplicit false
set_option linter.style.longLine false
namespace Aperanton.PositiveTimeMillennium4D
open Filter Set Topology Finset MeasureTheory Matrix
open scoped BigOperators ComplexConjugate
noncomputable section
/-! ## Section 1. Points, test functions off the diagonal, the fourth cumulant, and the gauge data -/
section GeometryAndGroundedGauge
/-- Four-dimensional spacetime point `ℝ⁴`. -/
abbrev Spacetime4 : Type := Fin 4 → ℝ
/-- Configuration of `n` spacetime points `(ℝ⁴)^n`. -/
abbrev SpacetimeN (n : ℕ) : Type := Fin n → Spacetime4
/-- Euclidean squared norm `‖v‖₂²` on `ℝ⁴`. -/
def euclidNormSq4 (v : Spacetime4) : ℝ := ∑ μ : Fin 4, (v μ) ^ 2
lemma euclidNormSq4_nonneg (v : Spacetime4) : 0 ≤ euclidNormSq4 v :=
  Finset.sum_nonneg fun μ _ ↦ sq_nonneg (v μ)
lemma euclidNormSq4_zero : euclidNormSq4 0 = 0 := by
  simp [euclidNormSq4]
/-- Minkowski metric matrix `η = diag(1, -1, -1, -1)`. -/
def minkowskiEta4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]
/-- Minkowski inner product `p₀ x₀ - p₁ x₁ - p₂ x₂ - p₃ x₃`. -/
def minkowskiInner4 (p x : Spacetime4) : ℝ :=
  p 0 * x 0 - p 1 * x 1 - p 2 * x 2 - p 3 * x 3
/-- Minkowski squared norm `v₀² - v₁² - v₂² - v₃²`. -/
def minkowskiSq4 (v : Spacetime4) : ℝ := minkowskiInner4 v v
/-- Euclidean time reflection `Θ(x₀, x⃗) = (-x₀, x⃗)`. -/
def timeRefl4 (v : Spacetime4) : Spacetime4 := fun μ ↦ if μ = 0 then -v 0 else v μ
/-- Euclidean time basis vector `(t, 0, 0, 0)`. -/
def timeVec4 (t : ℝ) : Spacetime4 := fun μ ↦ if μ = 0 then t else 0
/-- Open forward light cone `V₊`. -/
def ForwardCone4D : Set Spacetime4 := {y | 0 < y 0 ∧ 0 < minkowskiSq4 y}
/-- Closed forward light cone `V̄₊`. -/
def ClosedForwardCone4D : Set Spacetime4 := {y | 0 ≤ y 0 ∧ 0 ≤ minkowskiSq4 y}
/-- Lorentz-invariant proper time `τ(y) = √(y₀² - |y⃗|²)`. -/
def properTime4D (y : Spacetime4) : ℝ := Real.sqrt (minkowskiSq4 y)
/-- Relativistic positive mass shell `{p | p₀ > 0 ∧ p₀² - |p⃗|² ≥ Δ²}`. -/
def PositiveMassShell4D (Δ : ℝ) : Set Spacetime4 := {p | 0 < p 0 ∧ Δ ^ 2 ≤ minkowskiSq4 p}
/-- Relativistic spectrum support `{0} ∪ PositiveMassShell4D Δ`. -/
def VacuumOrMassShell4D (Δ : ℝ) : Set Spacetime4 := {(0 : Spacetime4)} ∪ PositiveMassShell4D Δ
lemma zero_mem_closedForwardCone : (0 : Spacetime4) ∈ ClosedForwardCone4D := by
  refine ⟨le_rfl, ?_⟩; unfold minkowskiSq4 minkowskiInner4; simp
set_option linter.flexible false in
lemma timeVec4_mem_closedForwardCone {t : ℝ} (ht : 0 ≤ t) : timeVec4 t ∈ ClosedForwardCone4D := by
  refine ⟨by simpa [timeVec4] using ht, ?_⟩
  unfold minkowskiSq4 minkowskiInner4 timeVec4; simp; positivity
lemma smul_mem_closedForwardCone {t : ℝ} {y : Spacetime4}
    (ht : 0 ≤ t) (hy : y ∈ ClosedForwardCone4D) : t • y ∈ ClosedForwardCone4D := by
  refine ⟨mul_nonneg ht hy.1, ?_⟩
  have hsq : minkowskiSq4 (t • y) = t ^ 2 * minkowskiSq4 y := by
    unfold minkowskiSq4 minkowskiInner4; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsq]; exact mul_nonneg (sq_nonneg t) hy.2
lemma properTime4D_timeVec4 {t : ℝ} (ht : 0 ≤ t) : properTime4D (timeVec4 t) = t := by
  unfold properTime4D minkowskiSq4 minkowskiInner4 timeVec4
  simp only [↓reduceIte, Fin.reduceEq, mul_zero, sub_zero]
  rw [← sq, Real.sqrt_sq ht]
/-- Full 4D orthogonal group `O(4)` (rotations AND reflections). -/
abbrev O4Group : Type := Matrix.orthogonalGroup (Fin 4) ℝ
/-- Full 4D Euclidean group `E(4) = ℝ⁴ ⋊ O(4)` (translations, rotations, reflections). -/
abbrev E4Group : Type := Spacetime4 × O4Group
/-- Action of `E(4)` on `ℝ⁴`. -/
def e4Act (g : E4Group) (x : Spacetime4) : Spacetime4 := g.1 + g.2.1.mulVec x
/-- Proper orthochronous Lorentz group `SO⁺(1, 3)`. -/
structure ProperOrthochronousLorentz4 where
  mat : Matrix (Fin 4) (Fin 4) ℝ
  hmetric : matᵀ * minkowskiEta4 * mat = minkowskiEta4
  hdet : mat.det = 1
  hortho : 1 ≤ mat 0 0
/-- Proper orthochronous Poincaré group `ℝ⁴ ⋊ SO⁺(1, 3)`. -/
structure PoincareProper4D where
  a : Spacetime4
  Λ : ProperOrthochronousLorentz4
/-- Action of `PoincareProper4D` on `ℝ⁴`. -/
def poincareAct (g : PoincareProper4D) (x : Spacetime4) : Spacetime4 :=
  g.a + g.Λ.mat.mulVec x
/-- Identity element of `ProperOrthochronousLorentz4`. -/
def idLorentz4 : ProperOrthochronousLorentz4 where
  mat := 1
  hmetric := by simp
  hdet := Matrix.det_one
  hortho := by simp
/-- Identity element of `PoincareProper4D`. -/
def idPoincare4D : PoincareProper4D := ⟨0, idLorentz4⟩
/-- Pure spacetime translation `⟨a, 1⟩` in `PoincareProper4D`. -/
def poincareTrans (a : Spacetime4) : PoincareProper4D := ⟨a, idLorentz4⟩
/-- Quantitative off-diagonal compact support separation `‖x_i‖ ≤ R` and `‖x_i - x_j‖ ≥ δ` (`i ≠ j`). -/
def IsOffDiagWithSep (n : ℕ) (δ R : ℝ) (F : SchwartzMap (SpacetimeN n) ℂ) : Prop :=
  0 < δ ∧ 0 < R ∧
  ∀ x : SpacetimeN n, F x ≠ 0 →
    (∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2) ∧
    (∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ euclidNormSq4 (x i - x j))
/-- Off-diagonal compactly supported smooth test predicate on `𝓢((ℝ⁴)^n, ℂ)`. -/
def IsOffDiagTest (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) : Prop :=
  ∃ δ R : ℝ, IsOffDiagWithSep n δ R F
/-- Off-diagonal Schwartz submodule `𝓓_n = C_c^∞((ℝ⁴)^n \ Δ_n, ℂ)`, eliminating diagonal `|x - y|⁻⁸` divergences. -/
def OffDiagSchwartzSubmodule (n : ℕ) : Submodule ℂ (SchwartzMap (SpacetimeN n) ℂ) where
  carrier := {F | IsOffDiagTest n F}
  zero_mem' := ⟨1, 1, one_pos, one_pos, fun _ hx ↦ (hx rfl).elim⟩
  add_mem' := by
    rintro F₁ F₂ ⟨δ₁, R₁, hδ₁, hR₁, h₁⟩ ⟨δ₂, R₂, hδ₂, hR₂, h₂⟩
    refine ⟨min δ₁ δ₂, max R₁ R₂, lt_min hδ₁ hδ₂, lt_max_of_lt_left hR₁, fun x hx ↦ ?_⟩
    have hne : F₁ x ≠ 0 ∨ F₂ x ≠ 0 := by
      by_cases h1 : F₁ x = 0
      · right; intro h2; apply hx; change F₁ x + F₂ x = 0; rw [h1, h2, add_zero]
      · exact Or.inl h1
    rcases hne with hx1 | hx2
    · obtain ⟨hb, hs⟩ := h₁ x hx1
      refine ⟨fun i ↦ (hb i).trans (by nlinarith [le_max_left R₁ R₂]), fun i j hij ↦ ?_⟩
      have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      exact (by nlinarith [min_le_left δ₁ δ₂] : (min δ₁ δ₂) ^ 2 ≤ δ₁ ^ 2).trans (hs i j hij)
    · obtain ⟨hb, hs⟩ := h₂ x hx2
      refine ⟨fun i ↦ (hb i).trans (by nlinarith [le_max_right R₁ R₂]), fun i j hij ↦ ?_⟩
      have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      exact (by nlinarith [min_le_right δ₁ δ₂] : (min δ₁ δ₂) ^ 2 ≤ δ₂ ^ 2).trans (hs i j hij)
  smul_mem' := by
    rintro c F ⟨δ, R, hδ, hR, hF⟩
    refine ⟨δ, R, hδ, hR, fun x hx ↦ hF x fun h0 ↦ hx ?_⟩
    change c • F x = 0; rw [h0, smul_zero]
/-- The fourth cumulant as a polynomial in the moments of four variables: the means `m_i`, the
    second moments `c_ij`, the third moments `t_ijk` and the fourth moment `q₁₂₃₄` (fifteen
    terms). -/
def ursellPoly4 (m₁ m₂ m₃ m₄ c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ t₁₂₃ t₁₂₄ t₁₃₄ t₂₃₄ q₁₂₃₄ : ℂ) : ℂ :=
  q₁₂₃₄
    - (m₁ * t₂₃₄ + m₂ * t₁₃₄ + m₃ * t₁₂₄ + m₄ * t₁₂₃)
    - (c₁₂ * c₃₄ + c₁₃ * c₂₄ + c₁₄ * c₂₃)
    + 2 * (m₁ * m₂ * c₃₄ + m₁ * m₃ * c₂₄ + m₁ * m₄ * c₂₃
         + m₂ * m₃ * c₁₄ + m₂ * m₄ * c₁₃ + m₃ * m₄ * c₁₂)
    - 6 * (m₁ * m₂ * m₃ * m₄)
/-- Exact shift invariance of `ursellPoly4` under `X_i ↦ X_i + a_i`. -/
theorem ursellPoly4_shift_invariant
    (m₁ m₂ m₃ m₄ c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ t₁₂₃ t₁₂₄ t₁₃₄ t₂₃₄ q₁₂₃₄ a₁ a₂ a₃ a₄ : ℂ) :
    ursellPoly4
      (m₁ + a₁) (m₂ + a₂) (m₃ + a₃) (m₄ + a₄)
      (c₁₂ + a₁ * m₂ + a₂ * m₁ + a₁ * a₂)
      (c₁₃ + a₁ * m₃ + a₃ * m₁ + a₁ * a₃)
      (c₁₄ + a₁ * m₄ + a₄ * m₁ + a₁ * a₄)
      (c₂₃ + a₂ * m₃ + a₃ * m₂ + a₂ * a₃)
      (c₂₄ + a₂ * m₄ + a₄ * m₂ + a₂ * a₄)
      (c₃₄ + a₃ * m₄ + a₄ * m₃ + a₃ * a₄)
      (t₁₂₃ + a₁ * c₂₃ + a₂ * c₁₃ + a₃ * c₁₂ + a₁ * a₂ * m₃ + a₁ * a₃ * m₂ + a₂ * a₃ * m₁ + a₁ * a₂ * a₃)
      (t₁₂₄ + a₁ * c₂₄ + a₂ * c₁₄ + a₄ * c₁₂ + a₁ * a₂ * m₄ + a₁ * a₄ * m₂ + a₂ * a₄ * m₁ + a₁ * a₂ * a₄)
      (t₁₃₄ + a₁ * c₃₄ + a₃ * c₁₄ + a₄ * c₁₃ + a₁ * a₃ * m₄ + a₁ * a₄ * m₃ + a₃ * a₄ * m₁ + a₁ * a₃ * a₄)
      (t₂₃₄ + a₂ * c₃₄ + a₃ * c₂₄ + a₄ * c₂₃ + a₂ * a₃ * m₄ + a₂ * a₄ * m₃ + a₃ * a₄ * m₂ + a₂ * a₃ * a₄)
      (q₁₂₃₄ + a₁ * t₂₃₄ + a₂ * t₁₃₄ + a₃ * t₁₂₄ + a₄ * t₁₂₃
        + a₁ * a₂ * c₃₄ + a₁ * a₃ * c₂₄ + a₁ * a₄ * c₂₃ + a₂ * a₃ * c₁₄ + a₂ * a₄ * c₁₃ + a₃ * a₄ * c₁₂
        + a₁ * a₂ * a₃ * m₄ + a₁ * a₂ * a₄ * m₃ + a₁ * a₃ * a₄ * m₂ + a₂ * a₃ * a₄ * m₁ + a₁ * a₂ * a₃ * a₄) =
    ursellPoly4 m₁ m₂ m₃ m₄ c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ t₁₂₃ t₁₂₄ t₁₃₄ t₂₃₄ q₁₂₃₄ := by
  unfold ursellPoly4; ring
/-- `ursellPoly4` is zero on the moments of every Gaussian family, with any means `m_i` and any
    covariances `v_ij`. -/
theorem ursellPoly4_wick_eq_zero (m₁ m₂ m₃ m₄ v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ : ℂ) :
    ursellPoly4 m₁ m₂ m₃ m₄
      (v₁₂ + m₁ * m₂) (v₁₃ + m₁ * m₃) (v₁₄ + m₁ * m₄)
      (v₂₃ + m₂ * m₃) (v₂₄ + m₂ * m₄) (v₃₄ + m₃ * m₄)
      (m₁ * v₂₃ + m₂ * v₁₃ + m₃ * v₁₂ + m₁ * m₂ * m₃)
      (m₁ * v₂₄ + m₂ * v₁₄ + m₄ * v₁₂ + m₁ * m₂ * m₄)
      (m₁ * v₃₄ + m₃ * v₁₄ + m₄ * v₁₃ + m₁ * m₃ * m₄)
      (m₂ * v₃₄ + m₃ * v₂₄ + m₄ * v₂₃ + m₂ * m₃ * m₄)
      (v₁₂ * v₃₄ + v₁₃ * v₂₄ + v₁₄ * v₂₃
        + m₁ * m₂ * v₃₄ + m₁ * m₃ * v₂₄ + m₁ * m₄ * v₂₃
        + m₂ * m₃ * v₁₄ + m₂ * m₄ * v₁₃ + m₃ * m₄ * v₁₂
        + m₁ * m₂ * m₃ * m₄) = 0 := by
  unfold ursellPoly4; ring
/-- `ursellPoly4` is zero on the moments of constants `a_i`. -/
theorem ursellPoly4_const_eq_zero (a₁ a₂ a₃ a₄ : ℂ) :
    ursellPoly4 a₁ a₂ a₃ a₄
      (a₁ * a₂) (a₁ * a₃) (a₁ * a₄) (a₂ * a₃) (a₂ * a₄) (a₃ * a₄)
      (a₁ * a₂ * a₃) (a₁ * a₂ * a₄) (a₁ * a₃ * a₄) (a₂ * a₃ * a₄) (a₁ * a₂ * a₃ * a₄) = 0 := by
  simpa using ursellPoly4_wick_eq_zero a₁ a₂ a₃ a₄ 0 0 0 0 0 0
/-- Separated quadruple of off-diagonal 1-, 2-, 3-, and 4-point tensor-product test functions,
binding the 15-term `ursellCumulant4` directly to the `schwinger` functionals. -/
structure OffDiagQuadruple4D where
  f₁ : OffDiagSchwartzSubmodule 1
  f₂ : OffDiagSchwartzSubmodule 1
  f₃ : OffDiagSchwartzSubmodule 1
  f₄ : OffDiagSchwartzSubmodule 1
  f₁₂ : OffDiagSchwartzSubmodule 2
  f₁₃ : OffDiagSchwartzSubmodule 2
  f₁₄ : OffDiagSchwartzSubmodule 2
  f₂₃ : OffDiagSchwartzSubmodule 2
  f₂₄ : OffDiagSchwartzSubmodule 2
  f₃₄ : OffDiagSchwartzSubmodule 2
  f₁₂₃ : OffDiagSchwartzSubmodule 3
  f₁₂₄ : OffDiagSchwartzSubmodule 3
  f₁₃₄ : OffDiagSchwartzSubmodule 3
  f₂₃₄ : OffDiagSchwartzSubmodule 3
  f₁₂₃₄ : OffDiagSchwartzSubmodule 4
  h₁₂ : ∀ x, f₁₂.1 x = f₁.1 (fun _ ↦ x 0) * f₂.1 (fun _ ↦ x 1)
  h₁₃ : ∀ x, f₁₃.1 x = f₁.1 (fun _ ↦ x 0) * f₃.1 (fun _ ↦ x 1)
  h₁₄ : ∀ x, f₁₄.1 x = f₁.1 (fun _ ↦ x 0) * f₄.1 (fun _ ↦ x 1)
  h₂₃ : ∀ x, f₂₃.1 x = f₂.1 (fun _ ↦ x 0) * f₃.1 (fun _ ↦ x 1)
  h₂₄ : ∀ x, f₂₄.1 x = f₂.1 (fun _ ↦ x 0) * f₄.1 (fun _ ↦ x 1)
  h₃₄ : ∀ x, f₃₄.1 x = f₃.1 (fun _ ↦ x 0) * f₄.1 (fun _ ↦ x 1)
  h₁₂₃ : ∀ x, f₁₂₃.1 x = f₁.1 (fun _ ↦ x 0) * f₂.1 (fun _ ↦ x 1) * f₃.1 (fun _ ↦ x 2)
  h₁₂₄ : ∀ x, f₁₂₄.1 x = f₁.1 (fun _ ↦ x 0) * f₂.1 (fun _ ↦ x 1) * f₄.1 (fun _ ↦ x 2)
  h₁₃₄ : ∀ x, f₁₃₄.1 x = f₁.1 (fun _ ↦ x 0) * f₃.1 (fun _ ↦ x 1) * f₄.1 (fun _ ↦ x 2)
  h₂₃₄ : ∀ x, f₂₃₄.1 x = f₂.1 (fun _ ↦ x 0) * f₃.1 (fun _ ↦ x 1) * f₄.1 (fun _ ↦ x 2)
  h₁₂₃₄ : ∀ x, f₁₂₃₄.1 x = f₁.1 (fun _ ↦ x 0) * f₂.1 (fun _ ↦ x 1) * f₃.1 (fun _ ↦ x 2) * f₄.1 (fun _ ↦ x 3)
/-- Connected 4-point off-diagonal Ursell cumulant of a Schwinger family `S` evaluated on `Q`. -/
def ursellCumulant4 (S : ∀ n, OffDiagSchwartzSubmodule n → ℂ) (Q : OffDiagQuadruple4D) : ℂ :=
  ursellPoly4
    (S 1 Q.f₁) (S 1 Q.f₂) (S 1 Q.f₃) (S 1 Q.f₄)
    (S 2 Q.f₁₂) (S 2 Q.f₁₃) (S 2 Q.f₁₄) (S 2 Q.f₂₃) (S 2 Q.f₂₄) (S 2 Q.f₃₄)
    (S 3 Q.f₁₂₃) (S 3 Q.f₁₂₄) (S 3 Q.f₁₃₄) (S 3 Q.f₂₃₄)
    (S 4 Q.f₁₂₃₄)
/-- Convergence of Schwinger families implies convergence of `ursellCumulant4` automatically. -/
theorem tendsto_ursellCumulant4
    {S_lat : ℕ → ∀ n, OffDiagSchwartzSubmodule n → ℂ}
    {S : ∀ n, OffDiagSchwartzSubmodule n → ℂ}
    (hlim : ∀ n F, Tendsto (fun m ↦ S_lat m n F) atTop (nhds (S n F)))
    (Q : OffDiagQuadruple4D) :
    Tendsto (fun m ↦ ursellCumulant4 (S_lat m) Q) atTop (nhds (ursellCumulant4 S Q)) := by
  unfold ursellCumulant4 ursellPoly4
  exact ((((hlim 4 Q.f₁₂₃₄).sub
    ((((hlim 1 Q.f₁).mul (hlim 3 Q.f₂₃₄)).add ((hlim 1 Q.f₂).mul (hlim 3 Q.f₁₃₄))).add
      ((hlim 1 Q.f₃).mul (hlim 3 Q.f₁₂₄)) |>.add ((hlim 1 Q.f₄).mul (hlim 3 Q.f₁₂₃)))).sub
    ((((hlim 2 Q.f₁₂).mul (hlim 2 Q.f₃₄)).add ((hlim 2 Q.f₁₃).mul (hlim 2 Q.f₂₄))).add
      ((hlim 2 Q.f₁₄).mul (hlim 2 Q.f₂₃)))).add
    (tendsto_const_nhds.mul
      (((((((hlim 1 Q.f₁).mul (hlim 1 Q.f₂)).mul (hlim 2 Q.f₃₄)).add
          (((hlim 1 Q.f₁).mul (hlim 1 Q.f₃)).mul (hlim 2 Q.f₂₄))).add
          (((hlim 1 Q.f₁).mul (hlim 1 Q.f₄)).mul (hlim 2 Q.f₂₃))).add
          (((hlim 1 Q.f₂).mul (hlim 1 Q.f₃)).mul (hlim 2 Q.f₁₄))).add
          (((hlim 1 Q.f₂).mul (hlim 1 Q.f₄)).mul (hlim 2 Q.f₁₃)) |>.add
          (((hlim 1 Q.f₃).mul (hlim 1 Q.f₄)).mul (hlim 2 Q.f₁₂))))).sub
    (tendsto_const_nhds.mul
      ((((hlim 1 Q.f₁).mul (hlim 1 Q.f₂)).mul (hlim 1 Q.f₃)).mul (hlim 1 Q.f₄)))
/-- Four-dimensional periodic torus `(ℤ / L ℤ)⁴`. -/
abbrev Torus4D (L : ℕ) : Type := Fin 4 → ZMod L
/-- Link configurations on the periodic torus `(ℤ / L ℤ)⁴` with gauge group `G`. -/
abbrev LinkConfig (G : Type) (L : ℕ) : Type := (Torus4D L × Fin 4) → G
/-- Lattice `r`-neighborhood predicate on `(ℤ / L ℤ)⁴`. -/
def SiteNear4D (L r : ℕ) (x y : Torus4D L) : Prop :=
  ∃ k : Fin 4 → ℤ, (∀ μ : Fin 4, |k μ| ≤ (r : ℤ)) ∧ ∀ μ : Fin 4, y μ = x μ + (k μ : ZMod L)
/-- Unit shift along axis `μ` on `(ℤ / L ℤ)⁴`. -/
def torusShift (L : ℕ) (x : Torus4D L) (μ : Fin 4) : Torus4D L :=
  fun ν ↦ if ν = μ then x ν + 1 else x ν
/-- Gauge transformation acting on link configurations `U(x, μ) ↦ g(x) U(x, μ) g(x + e_μ)⁻¹`. -/
def gaugeAct {G : Type} [Group G] {L : ℕ} (g : Torus4D L → G) (U : LinkConfig G L) : LinkConfig G L :=
  fun e ↦ g e.1 * U e * (g (torusShift L e.1 e.2))⁻¹
/-- Local, continuous, gauge-invariant lattice observable of radius `r` on `(ℤ / L ℤ)⁴`. -/
structure LocalGaugeField4D (G : Type) [Group G] [TopologicalSpace G] (L r : ℕ) where
  val : Torus4D L → LinkConfig G L → ℂ
  hcont : ∀ x : Torus4D L, Continuous (val x)
  hgauge : ∀ (x : Torus4D L) (g : Torus4D L → G) (U : LinkConfig G L), val x (gaugeAct g U) = val x U
  hlocal : ∀ (x : Torus4D L) (U V : LinkConfig G L),
    (∀ e : Torus4D L × Fin 4, SiteNear4D L r x e.1 → U e = V e) → val x U = val x V
/-- Lemma: on any torus with `4 r + 1 < L`, a site-independent `r`-local field is configuration-constant. -/
theorem local_siteIndependent_const {G : Type} [Group G] [TopologicalSpace G] {L r : ℕ}
    (hL : 4 * r + 1 < L) (φ : LocalGaugeField4D G L r)
    (hsite : ∀ x y U, φ.val x U = φ.val y U) :
    ∃ c : ℂ, ∀ x U, φ.val x U = c := by
  classical
  have : NeZero L := ⟨by omega⟩
  let x₀ : Torus4D L := 0
  let x₁ : Torus4D L := fun μ ↦ if μ = 0 then ((2 * r + 1 : ℕ) : ZMod L) else 0
  have hdisj : ∀ z : Torus4D L, SiteNear4D L r x₀ z → ¬ SiteNear4D L r x₁ z := by
    rintro z ⟨k₀, hk₀, hz₀⟩ ⟨k₁, hk₁, hz₁⟩
    have h0 := (hz₀ 0).symm.trans (hz₁ 0)
    simp only [x₀, x₁, Pi.zero_apply, zero_add, ↓reduceIte] at h0
    have hsub : (((2 * (r : ℤ) + 1) + k₁ 0 - k₀ 0 : ℤ) : ZMod L) = 0 := by
      push_cast at h0 ⊢; linear_combination -h0
    have hdvd : (L : ℤ) ∣ (2 * (r : ℤ) + 1 + k₁ 0 - k₀ 0) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hsub
    have hlo : (1 : ℤ) ≤ 2 * (r : ℤ) + 1 + k₁ 0 - k₀ 0 := by
      have := (abs_le.mp (hk₀ 0)).2; have := (abs_le.mp (hk₁ 0)).1; omega
    have hhi : 2 * (r : ℤ) + 1 + k₁ 0 - k₀ 0 < (L : ℤ) := by
      have := (abs_le.mp (hk₀ 0)).1; have := (abs_le.mp (hk₁ 0)).2; omega
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by nlinarith
    have hq_lt : q < 1 := by nlinarith
    omega
  let U₀ : LinkConfig G L := fun _ ↦ 1
  refine ⟨φ.val x₀ U₀, fun x U ↦ ?_⟩
  let W : LinkConfig G L := fun e ↦ if SiteNear4D L r x₀ e.1 then U e else U₀ e
  have hW_U : φ.val x₀ W = φ.val x₀ U := φ.hlocal x₀ W U fun e he ↦ by simp [W, he]
  have hW_U₀ : φ.val x₁ W = φ.val x₁ U₀ :=
    φ.hlocal x₁ W U₀ fun e he ↦ ite_eq_right_iff.mpr fun h0 ↦ (hdisj e.1 h0 he).elim
  calc φ.val x U = φ.val x₀ U := hsite x x₀ U
    _ = φ.val x₀ W := hW_U.symm
    _ = φ.val x₁ W := hsite x₀ x₁ W
    _ = φ.val x₁ U₀ := hW_U₀
    _ = φ.val x₀ U₀ := hsite x₁ x₀ U₀
/-- Exact universal one-loop Yang–Mills bare-coupling slope `c₁ = (11 / (24 π²)) c_R`. -/
def oneLoopSlope (c_R : ℝ) : ℝ := (11 / (24 * Real.pi ^ 2)) * c_R
lemma oneLoopSlope_pos {c_R : ℝ} (hc : 0 < c_R) : 0 < oneLoopSlope c_R := by
  unfold oneLoopSlope; positivity
/-- Data on a compact group `G`: a number `dimG ≥ 3`, a constant `c_R > 0`, two elements that do
    not commute, `G` infinite, a continuous class function `wilsonPlaq`, a function
    `swapDefect ≥ 0` of a coupling and a side with
    `swapDefect β (2 N) ≤ 68 (swapDefect β N)²` where `swapDefect β N ≤ 1 / 80`, and a family
    `latticeSchwinger` of functionals of a coupling, a side, a spacing and a local gauge field
    that on a field with the constant value `c` gives `c ^ n * ∫ F`. -/
structure CompactSimpleGaugeData4D (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] where
  dimG : ℕ
  hdimG : 3 ≤ dimG
  c_R : ℝ
  hc_R : 0 < c_R
  hnonabelian : ∃ g h : G, g * h ≠ h * g
  hinfinite : Infinite G
  wilsonPlaq : G → ℝ
  hwilsonPlaq_cont : Continuous wilsonPlaq
  hwilsonPlaq_conj : ∀ g h : G, wilsonPlaq (h * g * h⁻¹) = wilsonPlaq g
  swapDefect : ℝ → ℕ → ℝ
  hswap_nn : ∀ β N, 0 ≤ swapDefect β N
  hswap_double68 : ∀ β N, swapDefect β N ≤ 1 / 80 → swapDefect β (2 * N) ≤ 68 * (swapDefect β N) ^ 2
  latticeSchwinger :
    ℝ → (L : ℕ) → ℝ → ∀ {r : ℕ},
      LocalGaugeField4D G L r → (n : ℕ) → OffDiagSchwartzSubmodule n → ℂ
  hlattice_const :
    ∀ (β : ℝ) (L : ℕ) (a : ℝ) {r : ℕ} (φ : LocalGaugeField4D G L r) (c : ℂ),
      (∀ x U, φ.val x U = c) →
      ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
        latticeSchwinger β L a φ n F = c ^ n * ∫ x, F.1 x
/-- Positive-time one-point tests with a support margin depending on the test. -/
def positiveTimeTests : Submodule ℂ (OffDiagSchwartzSubmodule 1) where
  carrier := {f | ∃ δ : ℝ, 0 < δ ∧ ∀ x : SpacetimeN 1, f.1 x ≠ 0 → δ ≤ x 0 0}
  zero_mem' := ⟨1, one_pos, fun _ hx ↦ (hx rfl).elim⟩
  add_mem' := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨min a b, lt_min ha hb, fun x hx ↦ ?_⟩
    by_cases h : f.1 x = 0
    · refine (min_le_right a b).trans (hg x (fun h' ↦ hx ?_))
      change f.1 x + g.1 x = 0
      rw [h, h', add_zero]
    exact (min_le_left a b).trans (hf x h)
  smul_mem' := by
    rintro c f ⟨a, ha, hf⟩
    refine ⟨a, ha, fun x hx ↦ hf x (fun h ↦ hx ?_)⟩
    change c • f.1 x = 0
    rw [h, smul_zero]

theorem positiveTime_tests_separate (f g : positiveTimeTests) {t : ℝ} (ht : 0 ≤ t)
    (x : SpacetimeN 2)
    (hx : star (f.1.1 (fun _ ↦ timeRefl4 (x 0))) * g.1.1 (fun _ ↦ x 1 - timeVec4 t) ≠ 0) :
    x 0 0 < 0 ∧ 0 < x 1 0 := by
  obtain ⟨a, ha, hf⟩ := f.2
  obtain ⟨b, hb, hg⟩ := g.2
  have h₁ := hf (fun _ ↦ timeRefl4 (x 0)) (fun h ↦ hx (by rw [h, star_zero, zero_mul]))
  have h₂ := hg (fun _ ↦ x 1 - timeVec4 t) (right_ne_zero_of_mul hx)
  simp only [timeRefl4, timeVec4, Pi.sub_apply, ↓reduceIte] at h₁ h₂
  constructor <;> linarith

end GeometryAndGroundedGauge
/-! ## Section 2 (`W1`). From one cold box and a step at a fixed length to a cold chain and two scales -/
section Wall1
/-- The two-loop step `T y = y + c₁ log 2 + (51 / 121) c₁² log 2 / y`. -/
def twoLoopStep (c₁ y : ℝ) : ℝ :=
  y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y
/-- Two-loop orbit `T^[j](x)`. -/
def twoLoopOrbit (c₁ x : ℝ) (j : ℕ) : ℝ := (twoLoopStep c₁)^[j] x
/-- Two-loop asymptotic spacing `a_{2ℓ}(c₁, y) = (y / c₁)^(51/121) * exp(-y / c₁)`. -/
def twoLoopSpacing (c₁ y : ℝ) : ℝ := (y / c₁) ^ (51 / 121 : ℝ) * Real.exp (-y / c₁)
/-- ColdAlong: every box `(β m, N m)` stands at or below the bar `1 / 80`. -/
def ColdAlong (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, A (β m) (N m) ≤ 1 / 80
/-- ColdScale: cold along the schedule with diverging couplings and sides. -/
def ColdScale (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ColdAlong A β N ∧ Tendsto β atTop atTop ∧ (∀ m, 1 ≤ N m) ∧
    Tendsto (fun m : ℕ ↦ (N m : ℝ)) atTop atTop
/-- TunedWithin: rescaled two-loop physical cold-block size stays within relative tolerance `ε` of `ℓ`. -/
def TunedWithin (c₁ : ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) (ℓ ε : ℝ) : Prop :=
  0 < ℓ ∧ 0 < ε ∧ ∀ m : ℕ, |((N m : ℝ) * twoLoopSpacing c₁ (β m)) / ℓ - 1| ≤ ε
/-- Diverging summable two-loop cold chain output of Wall 1. -/
structure SummableTwoLoopColdChain (A : ℝ → ℕ → ℝ) (c₁ : ℝ) where
  M : ℕ
  hM : 1 ≤ M
  y : ℕ → ℝ
  err : ℕ → ℝ
  herr_nn : ∀ m, 0 ≤ err m
  herr_sum : Summable err
  hy_ge : ∀ m, c₁ ≤ y m
  hcold : ∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80
  hstep : ∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m
  hy_top : Tendsto y atTop atTop
/-- Explicit UV threshold above which both `2 C₂ / y^{3/2} < κ_KP` and the cumulative RG error tail
`∑ C_bd (2 C₂ / (B₀ + j a / 2)^{3/2}) ≤ 3 / 1600` hold unconditionally. -/
def section5Threshold (c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ) : ℝ :=
  let a : ℝ := c₁ * Real.log 2
  max (max (max β_uv₀ c₁) (max 1 (a / 2)))
      (max (Real.sqrt (2 * C_β / a) + 1)
           (max (2 * C₂ / κ_KP + 1) ((12800 * C_bd * C₂ / a) ^ 2 + 1)))
/-- The step of one scale above `β_uv₀` at a fixed length: `A ≥ 0`, the doubling
    `A y (2 N) ≤ 68 (A y N)²` on cold boxes, and every cold box `(y, N)` with `N ≥ 1`,
    `y ≥ β_uv₀` and `2 C₂ / y ^ (3 / 2) < κ_KP` has a coupling `y'` with
    `|y' - T y| ≤ C_β / y²` and `A y' (2 N) ≤ A y N + C_bd (2 C₂ / y ^ (3 / 2))`. -/
structure Section5RGPolymerStep4D (A : ℝ → ℕ → ℝ) (c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ) : Prop where
  hβ₀ : 0 < β_uv₀
  hCβ : 0 ≤ C_β
  hC₂ : 0 ≤ C₂
  hCbd : 0 ≤ C_bd
  hκ : 0 < κ_KP
  hA_nn : ∀ y N, 0 ≤ A y N
  hA_doub68 : ∀ y N, A y N ≤ 1 / 80 → A y (2 * N) ≤ 68 * (A y N) ^ 2
  hstep : ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP →
    A y N ≤ 1 / 80 →
    ∃ y' : ℝ, |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2 ∧
      A y' (2 * N) ≤ A y N + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))
/-- Power-tolerant UV orbit step (`PowerTolerantOrbitStep4D`), starting from a UV cold seed `x > 0`. -/
structure PowerTolerantOrbitStep4D (A : ℝ → ℕ → ℝ) (c₁ x θ P : ℝ) (M₀ : ℕ) (ρ K : ℕ → ℝ) : Prop where
  hx : 0 < x
  hM₀ : 1 ≤ M₀
  hcold₀ : A x M₀ ≤ 1 / 80
  hA_nn : ∀ y N, 0 ≤ A y N
  hA_doub68 : ∀ y N, A y N ≤ 1 / 80 → A y (2 * N) ≤ 68 * (A y N) ^ 2
  hθ : 0 < θ
  hρ_bounds : ∀ j, 0 < ρ j ∧ ρ j ≤ 1
  hK_ge_one : ∀ j, 1 ≤ K j
  hprod_ρ : ∀ n, θ ≤ ∏ j ∈ Finset.range n, ρ j
  hprod_K : ∀ n, (∏ j ∈ Finset.range n, K j) ≤ P
  hstep : ∀ (r j : ℕ),
    A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
    A (twoLoopOrbit c₁ x (j + 1)) (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
      K j * (A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀))) ^ (ρ j)
/-- Five hypotheses, each of which gives a cold chain. (1) One cold box `(y₀, M₀)`, `M₀ ≥ 1`,
    with `y₀ ≥ section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP`, and a `Section5RGPolymerStep4D`.
    (2) Couplings `β 0, …, β k` with the box `(β 0, M₀)` cold, increments
    `|A (β (j + 1)) (2 ^ (j + 1) * M₀) - A (β j) (2 ^ (j + 1) * M₀)| ≤ 3 / 1600` for `j < k`,
    `β k` at least the same threshold, and a `Section5RGPolymerStep4D`. (3) A
    `PowerTolerantOrbitStep4D`. (4) An orbit that is cold on a base side `M ≥ 1` from a seed
    `x > 0`. (5) A `SummableTwoLoopColdChain`. -/
inductive Wall1ColdRoute4D (A : ℝ → ℕ → ℝ) (c₁ : ℝ) : Prop where
  | from_crossover_anchor_and_rgStep (β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ) (M₀ : ℕ)
      (hM₀ : 1 ≤ M₀) (hcold₀ : A y₀ M₀ ≤ 1 / 80)
      (hanchor : section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP ≤ y₀)
      (hsec5 : Section5RGPolymerStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
  | from_signed_window_handoff_68 (β_uv₀ C_β C₂ C_bd κ_KP : ℝ) (β : ℕ → ℝ) (M₀ k_cross : ℕ)
      (hM₀ : 1 ≤ M₀) (hcold₀ : A (β 0) M₀ ≤ 1 / 80)
      (hwin : ∀ j < k_cross,
        |A (β (j + 1)) (2 ^ (j + 1) * M₀) - A (β j) (2 ^ (j + 1) * M₀)| ≤ 3 / 1600)
      (hcross : section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP ≤ β k_cross)
      (hsec5 : Section5RGPolymerStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
  | from_power_tolerant_uv_orbit (x θ P : ℝ) (M₀ : ℕ) (ρ K : ℕ → ℝ)
      (h : PowerTolerantOrbitStep4D A c₁ x θ P M₀ ρ K)
  | from_cold_orbit (M : ℕ) (x : ℝ) (hM : 1 ≤ M) (hx : 0 < x)
      (horb : ∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80)
  | from_summable_cold_chain (h : Nonempty (SummableTwoLoopColdChain A c₁))
lemma twoLoopOrbit_succ_w1 (c₁ x : ℝ) (j : ℕ) :
    twoLoopOrbit c₁ x (j + 1) = twoLoopStep c₁ (twoLoopOrbit c₁ x j) := by
  simp only [twoLoopOrbit, Function.iterate_succ_apply']
lemma twoLoopOrbit_pos_w1 {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) :
    0 < twoLoopOrbit c₁ x j := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [twoLoopOrbit_succ_w1, twoLoopStep]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
lemma twoLoopOrbit_ge_linear_w1 {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) :
    x + (j : ℝ) * (c₁ * Real.log 2) ≤ twoLoopOrbit c₁ x j := by
  induction j with
  | zero => simp [twoLoopOrbit]
  | succ j ih =>
    rw [twoLoopOrbit_succ_w1, twoLoopStep]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hpos : 0 < twoLoopOrbit c₁ x j := twoLoopOrbit_pos_w1 hc₁ hx j
    have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x j := by positivity
    push_cast; linarith
/-- Elementary telescoping tail bound: for `0 < h ≤ B₀`,
`∑_{j < n} 1 / (B₀ + j h)^(3/2) ≤ 6 / (h √B₀)`. -/
lemma sum_rpow_neg_three_halves_le {B₀ h : ℝ} (hh : 0 < h) (hB : h ≤ B₀) (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (B₀ + (j : ℝ) * h) ^ (3 / 2 : ℝ) ≤
      6 / (h * Real.sqrt B₀) := by
  have hB_pos : 0 < B₀ := lt_of_lt_of_le hh hB
  let u : ℕ → ℝ := fun j ↦ B₀ + (j : ℝ) * h
  have hu_ge_h : ∀ j : ℕ, h ≤ u j := fun j ↦ by
    dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le]
  have hu_pos : ∀ j : ℕ, 0 < u j := fun j ↦ lt_of_lt_of_le hh (hu_ge_h j)
  have hterm : ∀ j : ℕ,
      (1 : ℝ) / (u j) ^ (3 / 2 : ℝ) ≤ (6 / h) * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) := by
    intro j
    have hu0 : 0 < u j := hu_pos j
    have hu1 : 0 < u (j + 1) := hu_pos (j + 1)
    have hs0 : 0 < Real.sqrt (u j) := Real.sqrt_pos.mpr hu0
    have hs1 : 0 < Real.sqrt (u (j + 1)) := Real.sqrt_pos.mpr hu1
    have hstep : u (j + 1) = u j + h := by dsimp [u]; push_cast; ring
    have hs1_le : Real.sqrt (u (j + 1)) ≤ 2 * Real.sqrt (u j) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hu0.le]
      linarith [hu_ge_h j]
    have hrpow : (u j) ^ (3 / 2 : ℝ) = u j * Real.sqrt (u j) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hdiff : 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)) =
        h / (Real.sqrt (u j) * Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))) := by
      have hsq : (Real.sqrt (u (j + 1)) - Real.sqrt (u j)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) = h := by
        calc (Real.sqrt (u (j + 1)) - Real.sqrt (u j)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))
            = (Real.sqrt (u (j + 1))) ^ 2 - (Real.sqrt (u j)) ^ 2 := by ring
          _ = u (j + 1) - u j := by rw [Real.sq_sqrt hu1.le, Real.sq_sqrt hu0.le]
          _ = h := by linarith
      have hden_ne : Real.sqrt (u j) * Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) ≠ 0 := by
        positivity
      rw [div_sub_div _ _ hs0.ne' hs1.ne', eq_div_iff hden_ne]
      have hden0 : Real.sqrt (u j) * Real.sqrt (u (j + 1)) ≠ 0 := by positivity
      field_simp [hden0]
      linarith
    have hden_le : Real.sqrt (u j) * Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) ≤
        6 * (u j * Real.sqrt (u j)) := by
      have h1 : Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) ≤
          (2 * Real.sqrt (u j)) * (3 * Real.sqrt (u j)) :=
        mul_le_mul hs1_le (by linarith) (by positivity) (by positivity)
      have h2 : (2 * Real.sqrt (u j)) * (3 * Real.sqrt (u j)) = 6 * u j := by
        have := Real.sq_sqrt hu0.le; nlinarith
      calc Real.sqrt (u j) * Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))
          = Real.sqrt (u j) * (Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))) := by ring
        _ ≤ Real.sqrt (u j) * (6 * u j) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hs0.le
        _ = 6 * (u j * Real.sqrt (u j)) := by ring
    rw [hrpow, hdiff]
    have hsimp : (6 / h) * (h / (Real.sqrt (u j) * Real.sqrt (u (j + 1)) *
        (Real.sqrt (u (j + 1)) + Real.sqrt (u j)))) =
        6 / (Real.sqrt (u j) * Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))) := by
      field_simp [hh.ne']
    rw [hsimp]
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity) hden_le
    have hcancel : (6 : ℝ) / (6 * (u j * Real.sqrt (u j))) = 1 / (u j * Real.sqrt (u j)) := by
      field_simp [(by positivity : u j * Real.sqrt (u j) ≠ 0)]
    linarith
  calc ∑ j ∈ Finset.range n, (1 : ℝ) / (u j) ^ (3 / 2 : ℝ)
      ≤ ∑ j ∈ Finset.range n, (6 / h) * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (6 / h) * ∑ j ∈ Finset.range n, (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) := by
        rw [← Finset.mul_sum]
    _ = (6 / h) * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u n)) := by
        congr 1; exact Finset.sum_range_sub' (fun j ↦ 1 / Real.sqrt (u j)) n
    _ ≤ (6 / h) * (1 / Real.sqrt (u 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [div_nonneg zero_le_one (Real.sqrt_nonneg (u n))]
    _ = 6 / (h * Real.sqrt B₀) := by
        dsimp [u]; simp only [Nat.cast_zero, zero_mul, add_zero]; ring
/-- Theorem W1a: power-tolerant UV orbit step yields an all-scale cold orbit on `2^r M₀`. -/
theorem coldOrbit_of_power_tolerant_step
    {A : ℝ → ℕ → ℝ} {c₁ x θ P : ℝ} {M₀ : ℕ} {ρ K : ℕ → ℝ}
    (hpt : PowerTolerantOrbitStep4D A c₁ x θ P M₀ ρ K) :
    ∃ r : ℕ, ∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 := by
  have hdoub_r : ∀ r : ℕ, A x (2 ^ r * M₀) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero => have h := hpt.hcold₀; norm_num at h ⊢; linarith
    | succ r ih =>
      have hle1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 17 / 20 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 17 / 20)
          (by norm_num : (17 / 20 : ℝ) ≤ 1) (Nat.one_le_pow r 2 two_pos)
      have hcold_r : A x (2 ^ r * M₀) ≤ 1 / 80 := by linarith
      have hstep := hpt.hA_doub68 x (2 ^ r * M₀) hcold_r
      have hpow : 2 ^ (r + 1) * M₀ = 2 * (2 ^ r * M₀) := by rw [pow_succ]; ring
      rw [hpow]
      have hsq := pow_le_pow_left₀ (hpt.hA_nn _ _) ih 2
      calc A x (2 * (2 ^ r * M₀)) ≤ 68 * (A x (2 ^ r * M₀)) ^ 2 := hstep
        _ ≤ 68 * ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ (r + 1)) := by
            rw [mul_pow, ← pow_mul, pow_succ]; ring
  set P₁ : ℝ := max P 1
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le zero_lt_one (le_max_right P 1)
  have hP_le : P ≤ P₁ := le_max_left P 1
  set δ : ℝ := (1 / (80 * P₁)) ^ (θ⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hzero : Tendsto (fun r : ℕ ↦ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 68 : ℝ)
  obtain ⟨r, hr⟩ := (hzero.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨r, ?_⟩
  set M : ℕ := 2 ^ r * M₀
  set a₀ : ℝ := A x M
  have ha₀_nn : 0 ≤ a₀ := hpt.hA_nn x M
  have ha₀_le_δ : a₀ ≤ δ := by
    have h1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ (17 / 20 : ℝ) ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self (n := r)).le
    have h2 : a₀ ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ r :=
      (hdoub_r r).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    exact h2.trans hr.le
  have ha₀_le_one : a₀ ≤ 1 := by
    have h1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hdoub_r r]
  have hP_ge1 : 1 ≤ P := by simpa using hpt.hprod_K 0
  have hPa₀_le : P * a₀ ^ θ ≤ 1 / 80 := by
    have hpow : a₀ ^ θ ≤ δ ^ θ := Real.rpow_le_rpow ha₀_nn ha₀_le_δ hpt.hθ.le
    have hδθ : δ ^ θ = 1 / (80 * P₁) := by
      dsimp [δ]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpt.hθ.ne', Real.rpow_one]
    rw [hδθ] at hpow
    have h1 : P * a₀ ^ θ ≤ P₁ * (1 / (80 * P₁)) :=
      mul_le_mul hP_le hpow (Real.rpow_nonneg ha₀_nn θ) hP₁_pos.le
    have h2 : P₁ * (1 / (80 * P₁)) = 1 / 80 := by field_simp [hP₁_pos.ne']
    linarith
  have hprod_K_ge1 : ∀ n : ℕ, 1 ≤ ∏ i ∈ Finset.range n, K i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ]; nlinarith [hpt.hK_ge_one n]
  have hind : ∀ j : ℕ,
      A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤
        (∏ i ∈ Finset.range j, K i) * a₀ ^ (∏ i ∈ Finset.range j, ρ i) ∧
      A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      have h1 : a₀ ^ (1 : ℝ) ≤ a₀ ^ θ := by
        rcases ha₀_nn.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow one_ne_zero, Real.zero_rpow hpt.hθ.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hpos ha₀_le_one (by simpa using hpt.hprod_ρ 0)
      refine ⟨by simp [twoLoopOrbit, a₀], ?_⟩
      simp only [twoLoopOrbit, Function.iterate_zero, id_eq, pow_zero, one_mul]
      have h2 : a₀ ≤ P * a₀ ^ θ := by
        calc a₀ = 1 * a₀ ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
          _ ≤ P * a₀ ^ θ := mul_le_mul hP_ge1 h1 (Real.rpow_nonneg ha₀_nn _) (by linarith)
      exact h2.trans hPa₀_le
    | succ j ih =>
      obtain ⟨hAj_le, hAj_cold⟩ := ih
      have hstep := hpt.hstep r j hAj_cold
      set Pj : ℝ := ∏ i ∈ Finset.range j, K i
      set Rj : ℝ := ∏ i ∈ Finset.range j, ρ i
      have hPj_ge1 : 1 ≤ Pj := hprod_K_ge1 j
      have hpow_step : (A (twoLoopOrbit c₁ x j) (2 ^ j * M)) ^ (ρ j) ≤ Pj * a₀ ^ (Rj * ρ j) := by
        have h1 : (A (twoLoopOrbit c₁ x j) (2 ^ j * M)) ^ (ρ j) ≤ (Pj * a₀ ^ Rj) ^ (ρ j) :=
          Real.rpow_le_rpow (hpt.hA_nn _ _) hAj_le (hpt.hρ_bounds j).1.le
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg ha₀_nn Rj), ← Real.rpow_mul ha₀_nn] at h1
        have hPj_pow : Pj ^ (ρ j) ≤ Pj := by
          have h := Real.rpow_le_rpow_of_exponent_le hPj_ge1 (hpt.hρ_bounds j).2
          rwa [Real.rpow_one] at h
        exact h1.trans (mul_le_mul_of_nonneg_right hPj_pow (Real.rpow_nonneg ha₀_nn _))
      have hbound : A (twoLoopOrbit c₁ x (j + 1)) (2 ^ (j + 1) * M) ≤
          (∏ i ∈ Finset.range (j + 1), K i) * a₀ ^ (∏ i ∈ Finset.range (j + 1), ρ i) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hKj_nn : 0 ≤ K j := by linarith [hpt.hK_ge_one j]
        have hmul := mul_le_mul_of_nonneg_left hpow_step hKj_nn
        have heq : K j * (Pj * a₀ ^ (Rj * ρ j)) = Pj * K j * a₀ ^ (Rj * ρ j) := by ring
        exact hstep.trans (hmul.trans_eq heq)
      have ha₀_pow_le : a₀ ^ (∏ i ∈ Finset.range (j + 1), ρ i) ≤ a₀ ^ θ := by
        rcases ha₀_nn.eq_or_lt with h0 | hpos
        · have hR1_pos : 0 < ∏ i ∈ Finset.range (j + 1), ρ i :=
            Finset.prod_pos fun i _ ↦ (hpt.hρ_bounds i).1
          rw [← h0, Real.zero_rpow hR1_pos.ne', Real.zero_rpow hpt.hθ.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hpos ha₀_le_one (hpt.hprod_ρ (j + 1))
      have hcold1 : A (twoLoopOrbit c₁ x (j + 1)) (2 ^ (j + 1) * M) ≤ 1 / 80 := by
        have h1 : (∏ i ∈ Finset.range (j + 1), K i) * a₀ ^ (∏ i ∈ Finset.range (j + 1), ρ i) ≤
            P * a₀ ^ θ :=
          mul_le_mul (hpt.hprod_K (j + 1)) ha₀_pow_le (Real.rpow_nonneg ha₀_nn _) (by linarith)
        exact hbound.trans (h1.trans hPa₀_le)
      exact ⟨hbound, hcold1⟩
  exact fun j ↦ (hind j).2
/-- **`W1b`.** FROM a `Section5RGPolymerStep4D` and one cold box `(y₀, M₀)`, `M₀ ≥ 1`, with
    `y₀ ≥ section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP`: a `SummableTwoLoopColdChain A c₁` on the
    base side `2 M₀`. The box `(y₀, 2 M₀)` reads at most `17 / 1600` by the doubling, the steps
    add at most `3 / 1600` in all, and `2 C₂ / y ^ (3 / 2) < κ_KP` holds at every coupling of
    the chain. -/
theorem coldChain_of_single_anchor_and_rgStep
    {A : ℝ → ℕ → ℝ} {c₁ β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ} {M₀ : ℕ}
    (hc₁ : 0 < c₁)
    (hsec5 : Section5RGPolymerStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
    (hM₀ : 1 ≤ M₀) (hcold₀ : A y₀ M₀ ≤ 1 / 80)
    (hy₀_ge : section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP ≤ y₀) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set a : ℝ := c₁ * Real.log 2
  have ha : 0 < a := mul_pos hc₁ hlog2
  set b : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hb : 0 < b := by positivity
  set B₀ : ℝ := section5Threshold c₁ β_uv₀ C_β C₂ C_bd κ_KP
  have hB₀_uv : β_uv₀ ≤ B₀ := ((le_max_left β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB₀_c₁ : c₁ ≤ B₀ := ((le_max_right β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB₀_one : 1 ≤ B₀ := ((le_max_left 1 (a / 2)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB₀_a2 : a / 2 ≤ B₀ := ((le_max_right 1 (a / 2)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB₀_sq : Real.sqrt (2 * C_β / a) < B₀ := by
    have h1 : Real.sqrt (2 * C_β / a) + 1 ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hB₀_kp : 2 * C₂ / κ_KP < B₀ := by
    have h1 : 2 * C₂ / κ_KP + 1 ≤ B₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have hB₀_tail : (12800 * C_bd * C₂ / a) ^ 2 < B₀ := by
    have h1 : (12800 * C_bd * C₂ / a) ^ 2 + 1 ≤ B₀ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_one
  have hsqrt_B₀ : 12800 * C_bd * C₂ / a ≤ Real.sqrt B₀ := by
    rw [Real.le_sqrt (by have := hsec5.hCbd; have := hsec5.hC₂; positivity) hB₀_pos.le]
    exact hB₀_tail.le
  have hkp_ok : ∀ y : ℝ, B₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP := fun y hy ↦ by
    have hy_one : 1 ≤ y := hB₀_one.trans hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_one
    have hy_le_rpow : y ≤ y ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hy_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rwa [Real.rpow_one] at h1
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith [hsec5.hC₂]) hy_pos hy_le_rpow
    have h2 : (2 * C₂) / y < κ_KP := by
      rw [div_lt_iff₀ hy_pos]
      have h3 : 2 * C₂ / κ_KP < y := lt_of_lt_of_le hB₀_kp hy
      have h4 := (div_lt_iff₀ hsec5.hκ).mp h3
      linarith
    exact lt_of_le_of_lt h1 h2
  have hrem_half : ∀ y : ℝ, B₀ ≤ y → C_β / y ^ 2 ≤ a / 2 := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hB₀_one.trans hy)
    have hsq_lt : 2 * C_β / a < y ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * C_β / a)]) (lt_of_lt_of_le hB₀_sq hy)
      rwa [Real.sq_sqrt (by have := hsec5.hCβ; positivity)] at h1
    have hmul : 2 * C_β < y ^ 2 * a := (div_lt_iff₀ ha).mp hsq_lt
    rw [div_le_div_iff₀ (sq_pos_of_pos hy_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htail_le : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) ≤ 3 / 1600 := by
    intro m
    have hfact :
        ∑ j ∈ Finset.range m, C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) =
        (2 * C_bd * C₂) * ∑ j ∈ Finset.range m, (1 : ℝ) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hfact]
    have hsum := sum_rpow_neg_three_halves_le (by positivity : (0 : ℝ) < a / 2) hB₀_a2 m
    have h1 : (2 * C_bd * C₂) * (6 / ((a / 2) * Real.sqrt B₀)) ≤ 3 / 1600 := by
      have heq : (2 * C_bd * C₂) * (6 / ((a / 2) * Real.sqrt B₀)) =
          (24 * C_bd * C₂) / (a * Real.sqrt B₀) := by
        field_simp [ha.ne', (Real.sqrt_pos.mpr hB₀_pos).ne']; ring
      rw [heq, div_le_iff₀ (mul_pos ha (Real.sqrt_pos.mpr hB₀_pos))]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_B₀ ha.le
      have hcancel : a * (12800 * C_bd * C₂ / a) = 12800 * C_bd * C₂ := mul_div_cancel₀ _ ha.ne'
      rw [hcancel] at hmul
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (by have := hsec5.hCbd; have := hsec5.hC₂; positivity)).trans h1
  set M : ℕ := 2 * M₀
  have hM1 : 1 ≤ M := by omega
  have hcold_init : A y₀ M ≤ 17 / 1600 := by
    have hdoub := hsec5.hA_doub68 y₀ M₀ hcold₀
    have hsq : (A y₀ M₀) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ (hsec5.hA_nn y₀ M₀) hcold₀ 2
    nlinarith
  let State : ℕ → Type := fun m ↦
    { y : ℝ // B₀ + (m : ℝ) * (a / 2) ≤ y ∧
        A y (2 ^ m * M) ≤
          17 / 1600 + ∑ j ∈ Finset.range m, C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) }
  have hnext : ∀ (m : ℕ) (st : State m),
      { st' : State (m + 1) // |st'.1 - twoLoopStep c₁ st.1| ≤ C_β / st.1 ^ 2 } := by
    intro m st
    have hm_nn : 0 ≤ (m : ℝ) * (a / 2) := mul_nonneg (Nat.cast_nonneg m) (by positivity)
    have hy_B₀ : B₀ ≤ st.1 := by linarith [st.2.1]
    have hy_pos : 0 < st.1 := lt_of_lt_of_le zero_lt_one (hB₀_one.trans hy_B₀)
    have hcold_m : A st.1 (2 ^ m * M) ≤ 1 / 80 := by linarith [st.2.2, htail_le m]
    have hside : 1 ≤ 2 ^ m * M :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos m) (by omega)).ne'
    have hex := hsec5.hstep (2 ^ m * M) st.1 hside (hB₀_uv.trans hy_B₀) (hkp_ok st.1 hy_B₀) hcold_m
    let y' : ℝ := Classical.choose hex
    have hy'_spec := Classical.choose_spec hex
    have hlo : twoLoopStep c₁ st.1 - C_β / st.1 ^ 2 ≤ y' := by linarith [(abs_le.mp hy'_spec.1).1]
    have hT_eq : twoLoopStep c₁ st.1 = st.1 + a + b / st.1 := rfl
    have hy'_ge : B₀ + ((m + 1 : ℕ) : ℝ) * (a / 2) ≤ y' := by
      push_cast; linarith [st.2.1, hT_eq, hrem_half st.1 hy_B₀, hlo, div_pos hb hy_pos]
    have hcold' : A y' (2 ^ (m + 1) * M) ≤
        17 / 1600 + ∑ j ∈ Finset.range (m + 1),
          C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) := by
      have hpow : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
      rw [hpow, Finset.sum_range_succ]
      have hbase_pos : 0 < B₀ + (m : ℝ) * (a / 2) := by linarith
      have hrpow_le : (B₀ + (m : ℝ) * (a / 2)) ^ (3 / 2 : ℝ) ≤ st.1 ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hbase_pos.le st.2.1 (by norm_num)
      have hterm_le : C_bd * ((2 * C₂) / st.1 ^ (3 / 2 : ℝ)) ≤
          C_bd * ((2 * C₂) / (B₀ + (m : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by linarith [hsec5.hC₂])
            (Real.rpow_pos_of_pos hbase_pos _) hrpow_le) hsec5.hCbd
      linarith [hy'_spec.2, st.2.2, hterm_le]
    exact ⟨⟨y', hy'_ge, hcold'⟩, hy'_spec.1⟩
  let seq : (m : ℕ) → State m :=
    Nat.rec ⟨y₀, by simpa [B₀] using hy₀_ge, by simpa using hcold_init⟩
      (fun m st ↦ (hnext m st).1)
  have herr_sum : Summable (fun m : ℕ ↦ C_β / (seq m).1 ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)
    have hp_sh : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hp
    refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg hsec5.hCβ (sq_nonneg _)) (fun m ↦ ?_)
      (hp_sh.mul_left (C_β / (a / 2) ^ 2))
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlin_pos : (0 : ℝ) < (a / 2) * ((m : ℝ) + 1) := by positivity
    have hlin_le : (a / 2) * ((m : ℝ) + 1) ≤ (seq m).1 := by linarith [(seq m).2.1, hB₀_a2]
    have hdiv := div_le_div_of_nonneg_left hsec5.hCβ (sq_pos_of_pos hlin_pos)
      (pow_le_pow_left₀ hlin_pos.le hlin_le 2)
    have heq : C_β / ((a / 2) * ((m : ℝ) + 1)) ^ 2 =
        (C_β / (a / 2) ^ 2) * (1 / ((m : ℝ) + 1) ^ 2) := by
      rw [mul_pow]; field_simp [(by positivity : (a / 2) ≠ 0), hm1_pos.ne']
    rwa [heq] at hdiv
  exact ⟨{
    M := M
    hM := hM1
    y := fun m ↦ (seq m).1
    err := fun m ↦ C_β / (seq m).1 ^ 2
    herr_nn := fun m ↦ div_nonneg hsec5.hCβ (sq_nonneg _)
    herr_sum := herr_sum
    hy_ge := fun m ↦ by
      have hm_nn : 0 ≤ (m : ℝ) * (a / 2) := mul_nonneg (Nat.cast_nonneg m) (by positivity)
      linarith [(seq m).2.1, hB₀_c₁]
    hcold := fun m ↦ by linarith [(seq m).2.2, htail_le m]
    hstep := fun m ↦ (hnext m (seq m)).2
    hy_top := tendsto_atTop_mono (fun m ↦ (seq m).2.1)
      (Filter.tendsto_atTop_add_const_left _ B₀
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < a / 2)))
  }⟩
/-- Theorem W1c: every constructor of `Wall1ColdRoute4D` yields a `SummableTwoLoopColdChain A c₁`. -/
theorem coldChain_of_wall1 {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (hW1 : Wall1ColdRoute4D A c₁) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set a : ℝ := c₁ * Real.log 2
  have ha : 0 < a := mul_pos hc₁ hlog2
  have hchain_of_orbit : ∀ {M : ℕ} {x : ℝ}, 1 ≤ M → 0 < x →
      (∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80) →
      Nonempty (SummableTwoLoopColdChain A c₁) := by
    intro M x hM hx horb
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (c₁ / a)
    have hy0_ge : c₁ ≤ twoLoopOrbit c₁ x j₀ := by
      linarith [(div_lt_iff₀ ha).mp hj₀, twoLoopOrbit_ge_linear_w1 hc₁ hx j₀]
    refine ⟨{
      M := 2 ^ j₀ * M
      hM := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos j₀) (by omega)).ne'
      y := fun m ↦ twoLoopOrbit c₁ x (j₀ + m)
      err := fun _ ↦ 0
      herr_nn := fun _ ↦ le_rfl
      herr_sum := summable_zero
      hy_ge := fun m ↦ by
        have hiter : twoLoopOrbit c₁ x (j₀ + m) = twoLoopOrbit c₁ (twoLoopOrbit c₁ x j₀) m := by
          simp only [twoLoopOrbit, Nat.add_comm j₀ m, Function.iterate_add_apply]
        rw [hiter]
        linarith [twoLoopOrbit_ge_linear_w1 hc₁ (twoLoopOrbit_pos_w1 hc₁ hx j₀) m,
          mul_nonneg (Nat.cast_nonneg m) ha.le]
      hcold := fun m ↦ by
        have hpow : 2 ^ m * (2 ^ j₀ * M) = 2 ^ (j₀ + m) * M := by rw [pow_add]; ring
        rw [hpow]; exact horb (j₀ + m)
      hstep := fun m ↦ by
        rw [← Nat.add_assoc, twoLoopOrbit_succ_w1, sub_self, abs_zero]
      hy_top := tendsto_atTop_mono (fun m ↦ twoLoopOrbit_ge_linear_w1 hc₁ hx (j₀ + m))
        (Filter.tendsto_atTop_add_const_left _ x
          ((tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat j₀).congr fun m ↦ Nat.add_comm m j₀)).atTop_mul_const ha))
    }⟩
  rcases hW1 with
    ⟨β_uv₀, C_β, C₂, C_bd, κ_KP, y₀, M₀, hM₀, hcold₀, hanchor, hsec5⟩ |
    ⟨β_uv₀, C_β, C₂, C_bd, κ_KP, β, M₀, k_cross, hM₀, hcold₀, hwin, hcross, hsec5⟩ |
    ⟨x, θ, P, M₀, ρ, K, hpt⟩ |
    ⟨M, x, hM, hx, horb⟩ |
    hch
  · exact coldChain_of_single_anchor_and_rgStep hc₁ hsec5 hM₀ hcold₀ hanchor
  · have hwalk : ∀ j ≤ k_cross, A (β j) (2 ^ j * M₀) ≤ 1 / 80 := by
      intro j
      induction j with
      | zero => intro _; simpa using hcold₀
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hdoub := hsec5.hA_doub68 (β j) (2 ^ j * M₀) hprev
        have hsq : (A (β j) (2 ^ j * M₀)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (hsec5.hA_nn _ _) hprev 2
        have hpow : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by rw [pow_succ]; ring
        have h17 : A (β j) (2 ^ (j + 1) * M₀) ≤ 17 / 1600 := by rw [hpow]; nlinarith [hdoub, hsq]
        have hinc := (abs_le.mp (hwin j (Nat.lt_of_succ_le hj))).2
        linarith
    exact coldChain_of_single_anchor_and_rgStep hc₁ hsec5
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos k_cross) (by omega)).ne')
      (hwalk k_cross le_rfl) hcross
  · obtain ⟨r, hr⟩ := coldOrbit_of_power_tolerant_step hpt
    exact hchain_of_orbit
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos r) hpt.hM₀).ne')
      hpt.hx hr
  · exact hchain_of_orbit hM hx horb
  · exact hch

lemma sum_inv_le_three_sqrt_w1 (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ≤ 3 * Real.sqrt ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff :
        (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
        (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) = 1 := by
      calc (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
           (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1))
          = (Real.sqrt ((k : ℝ) + 2)) ^ 2 - (Real.sqrt ((k : ℝ) + 1)) ^ 2 := by ring
        _ = ((k : ℝ) + 2) - ((k : ℝ) + 1) := by rw [Real.sq_sqrt hk2.le, Real.sq_sqrt hk1.le]
        _ = 1 := by ring
    have hb1 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]; exact ⟨hk1.le, by nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hb2 : Real.sqrt ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hpos_diff : 0 ≤ Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hstep : 1 / ((k : ℝ) + 1) ≤ 3 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) := by
      rw [div_le_iff₀ hk1]
      nlinarith [mul_le_mul_of_nonneg_right
        (show Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1) ≤ 3 * ((k : ℝ) + 1) by linarith)
        hpos_diff]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]; linarith

lemma sub_log_one_add_le_half_sq_w1 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)]
  · let f : ℝ → ℝ := fun t ↦ t - Real.log (1 + t) - t ^ 2 / 2
    have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (-(t ^ 2) / (1 + t)) t := fun t ht ↦ by
      have ht1 : (0 : ℝ) < 1 + t := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1.ne'
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      refine (((hasDerivAt_id t).sub h1).sub h2).congr_deriv ?_
      field_simp [ht1.ne']; ring
    have hanti : AntitoneOn f (Set.Icc 0 x) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht0 : 0 ≤ t := (interior_subset ht).1
          rw [(hd t ht0).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by linarith)
    have hle := hanti (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    dsimp [f] at hle; simp at hle; linarith

lemma summable_sqrt_div_sq_w1 :
    Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hshift : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) 1).mpr hp
  refine hshift.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_eq_rpow]
  have h32 : ((k : ℝ) + 1) ^ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) = ((k : ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_add hk]; norm_num
  rw [eq_div_iff (sq_pos_of_pos hk).ne', inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hk _).ne']
  linarith

/-- Theorem W1d (`wall1_gives_coldChain_and_two_scales`):
Every Wall-1 proof yields a `SummableTwoLoopColdChain A c₁`, a strictly positive continuum cold-block
length `ℓ_* > 0`, `ColdAlong`/`ColdScale`/`TunedWithin` for every `ε > 0`, AND for any diverging
doubling schedule `k m → ∞`, a growing infinite-volume infrared torus `L_IR m * a m → +∞`. -/
theorem wall1_gives_coldChain_and_two_scales {A : ℝ → ℕ → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hW1 : Wall1ColdRoute4D A c₁) :
    ∃ (ch : SummableTwoLoopColdChain A c₁) (ℓ_star : ℝ),
      0 < ℓ_star ∧
      Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m))
        atTop (nhds ℓ_star) ∧
      (∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong A βs Ns ∧ ColdScale A βs Ns ∧ TunedWithin c₁ βs Ns ℓ_star ε) ∧
      (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
        Tendsto (fun m : ℕ ↦
          ((2 ^ (k m) * (2 ^ m * ch.M) : ℕ) : ℝ) * (ℓ_star / ((2 ^ m * ch.M : ℕ) : ℝ)))
          atTop atTop) := by
  obtain ⟨ch⟩ := coldChain_of_wall1 hc₁ hW1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set a : ℝ := c₁ * Real.log 2
  set b : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have ha : 0 < a := mul_pos hc₁ hlog2
  have hb : 0 < b := by positivity
  have hba : b / a = (51 / 121 : ℝ) * c₁ := by dsimp [a, b]; field_simp [hc₁.ne', hlog2.ne']
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
    (ch.herr_sum.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 2)))
  let z : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
  let e : ℕ → ℝ := fun k ↦ ch.err (m₁ + k)
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ ch.herr_nn (m₁ + k)
  have he_sum : Summable e :=
    ((summable_nat_add_iff m₁).mpr ch.herr_sum).congr fun k ↦ by dsimp [e]; rw [Nat.add_comm]
  have hz_ge_c1 : ∀ k, c₁ ≤ z k := fun k ↦ ch.hy_ge (m₁ + k)
  have hz_pos : ∀ k, 0 < z k := fun k ↦ lt_of_lt_of_le hc₁ (hz_ge_c1 k)
  have hz_step : ∀ k, |z (k + 1) - (z k + a + b / z k)| ≤ e k := fun k ↦ by
    simpa [z, e, Nat.add_assoc, twoLoopStep, a, b] using ch.hstep (m₁ + k)
  have hz_lin_lo : ∀ k : ℕ, z 0 + (k : ℝ) * (a / 2) ≤ z k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (abs_le.mp (hz_step k)).1
      have h2 : e k < a / 2 := hm₁ (m₁ + k) (Nat.le_add_right m₁ k)
      push_cast; linarith [div_pos hb (hz_pos k)]
  set c_lo : ℝ := min c₁ (a / 2)
  have hc_lo : 0 < c_lo := lt_min hc₁ (by positivity)
  have hz_clo : ∀ k : ℕ, c_lo * ((k : ℝ) + 1) ≤ z k := fun k ↦ by
    have h1 : c_lo ≤ z 0 := (min_le_left _ _).trans (hz_ge_c1 0)
    have h2 : (k : ℝ) * c_lo ≤ (k : ℝ) * (a / 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k)
    linarith [hz_lin_lo k]
  set Se : ℝ := ∑' j : ℕ, e j
  have hSe_nn : 0 ≤ Se := tsum_nonneg he_nn
  set C_boot : ℝ := 3 * (b / c_lo) + Se
  have hz_boot : ∀ k : ℕ, |z k - (z 0 + (k : ℝ) * a)| ≤ C_boot * Real.sqrt ((k : ℝ) + 1) := by
    intro k
    have htele : z k - (z 0 + (k : ℝ) * a) = ∑ j ∈ Finset.range k, (z (j + 1) - z j - a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub z k]; ring
    rw [htele]
    have hterm : ∀ j : ℕ, |z (j + 1) - z j - a| ≤ (b / c_lo) * (1 / ((j : ℝ) + 1)) + e j := fun j ↦ by
      have hsplit : z (j + 1) - z j - a = (z (j + 1) - (z j + a + b / z j)) + b / z j := by ring
      rw [hsplit]
      have hbz : |b / z j| = b / z j := abs_of_pos (div_pos hb (hz_pos j))
      have hinv : b / z j ≤ (b / c_lo) * (1 / ((j : ℝ) + 1)) := by
        have hd := div_le_div_of_nonneg_left hb.le (by positivity) (hz_clo j)
        have heq : b / (c_lo * ((j : ℝ) + 1)) = (b / c_lo) * (1 / ((j : ℝ) + 1)) := by
          field_simp [hc_lo.ne', (by positivity : (j : ℝ) + 1 ≠ 0)]
        rwa [heq] at hd
      linarith [abs_add_le (z (j + 1) - (z j + a + b / z j)) (b / z j), hz_step j]
    have hsum_le : ∑ j ∈ Finset.range k, |z (j + 1) - z j - a| ≤
        (b / c_lo) * (∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)) + ∑ j ∈ Finset.range k, e j := by
      calc ∑ j ∈ Finset.range k, |z (j + 1) - z j - a|
          ≤ ∑ j ∈ Finset.range k, ((b / c_lo) * (1 / ((j : ℝ) + 1)) + e j) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (b / c_lo) * (∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)) + ∑ j ∈ Finset.range k, e j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hSe_le : ∑ j ∈ Finset.range k, e j ≤ Se :=
      he_sum.sum_le_tsum (Finset.range k) (fun j _ ↦ he_nn j)
    have hmul := mul_le_mul_of_nonneg_left (sum_inv_le_three_sqrt_w1 k) (div_nonneg hb.le hc_lo.le)
    have hSe1 : Se ≤ Se * Real.sqrt ((k : ℝ) + 1) := by nlinarith
    have hfin : (b / c_lo) * (3 * Real.sqrt ((k : ℝ) + 1)) + Se * Real.sqrt ((k : ℝ) + 1) =
        C_boot * Real.sqrt ((k : ℝ) + 1) := by dsimp [C_boot]; ring
    linarith [Finset.abs_sum_le_sum_abs (fun j ↦ z (j + 1) - z j - a) (Finset.range k),
      hsum_le, hmul, hSe_le, hSe1, hfin]
  let u : ℕ → ℝ := fun k ↦ z k - (k : ℝ) * a - (b / a) * Real.log (z 0 / c₁ + (k : ℝ) * Real.log 2)
  have hlin_pos : ∀ k : ℕ, 0 < z 0 + (k : ℝ) * a := fun k ↦ by
    have := hz_pos 0; have := Nat.cast_nonneg (α := ℝ) k; positivity
  have hlin_clo : ∀ k : ℕ, c_lo * ((k : ℝ) + 1) ≤ z 0 + (k : ℝ) * a := fun k ↦ by
    have h1 : c_lo ≤ z 0 := (min_le_left _ _).trans (hz_ge_c1 0)
    have h2 : c_lo ≤ a := (min_le_right _ _).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)]
  have hu_step : ∀ k : ℕ, |u (k + 1) - u k| ≤
      e k + (b * C_boot / c_lo ^ 2) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) +
      (b * a / (2 * c_lo ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have harg1_eq : z 0 / c₁ + (k : ℝ) * Real.log 2 = (z 0 + (k : ℝ) * a) / c₁ := by
      dsimp [a]; field_simp [hc₁.ne']
    have harg1 : 0 < z 0 / c₁ + (k : ℝ) * Real.log 2 := by
      rw [harg1_eq]; exact div_pos (hlin_pos k) hc₁
    have harg2 : z 0 / c₁ + ((k + 1 : ℕ) : ℝ) * Real.log 2 =
        (z 0 / c₁ + (k : ℝ) * Real.log 2) * (1 + a / (z 0 + (k : ℝ) * a)) := by
      rw [harg1_eq]; push_cast
      have hne : z 0 + (k : ℝ) * a ≠ 0 := (hlin_pos k).ne'
      have ha_div : a / c₁ = Real.log 2 := by dsimp [a]; field_simp [hc₁.ne']
      calc z 0 / c₁ + ((k : ℝ) + 1) * Real.log 2
          = (z 0 + (k : ℝ) * a + a) / c₁ := by dsimp [a]; field_simp [hc₁.ne']; ring
        _ = ((z 0 + (k : ℝ) * a) / c₁) * (1 + a / (z 0 + (k : ℝ) * a)) := by
            field_simp [hc₁.ne', hne]
    have hpos_fac : 0 < 1 + a / (z 0 + (k : ℝ) * a) := by
      have := hlin_pos k; positivity
    have hlog_diff :
        Real.log (z 0 / c₁ + ((k + 1 : ℕ) : ℝ) * Real.log 2) -
        Real.log (z 0 / c₁ + (k : ℝ) * Real.log 2) =
        Real.log (1 + a / (z 0 + (k : ℝ) * a)) := by
      rw [harg2, Real.log_mul harg1.ne' hpos_fac.ne']; ring
    have hdu : u (k + 1) - u k =
        (z (k + 1) - (z k + a + b / z k)) + (b / z k - b / (z 0 + (k : ℝ) * a)) +
        (b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a))) := by
      dsimp [u]
      have hcast : ((k + 1 : ℕ) : ℝ) * a = (k : ℝ) * a + a := by push_cast; ring
      have hba_mul : (b / a) * (a / (z 0 + (k : ℝ) * a)) = b / (z 0 + (k : ℝ) * a) := by
        field_simp [ha.ne', (hlin_pos k).ne']
      rw [hcast]
      linear_combination -hba_mul - (b / a) * hlog_diff
    rw [hdu]
    have hA : |b / z k - b / (z 0 + (k : ℝ) * a)| ≤
        (b * C_boot / c_lo ^ 2) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := by
      have hsub : b / z k - b / (z 0 + (k : ℝ) * a) =
          -(b * (z k - (z 0 + (k : ℝ) * a))) / (z k * (z 0 + (k : ℝ) * a)) := by
        field_simp [(hz_pos k).ne', (hlin_pos k).ne']; ring
      rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos hb,
        abs_of_pos (mul_pos (hz_pos k) (hlin_pos k))]
      have hden_le : (c_lo * ((k : ℝ) + 1)) * (c_lo * ((k : ℝ) + 1)) ≤ z k * (z 0 + (k : ℝ) * a) :=
        mul_le_mul (hz_clo k) (hlin_clo k) (by positivity) (hz_pos k).le
      calc b * |z k - (z 0 + (k : ℝ) * a)| / (z k * (z 0 + (k : ℝ) * a))
          ≤ b * (C_boot * Real.sqrt ((k : ℝ) + 1)) / (z k * (z 0 + (k : ℝ) * a)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hz_boot k) hb.le)
              (mul_pos (hz_pos k) (hlin_pos k)).le
        _ ≤ b * (C_boot * Real.sqrt ((k : ℝ) + 1)) /
            ((c_lo * ((k : ℝ) + 1)) * (c_lo * ((k : ℝ) + 1))) :=
            div_le_div_of_nonneg_left
              (by have : 0 ≤ C_boot := by dsimp [C_boot]; positivity
                  positivity) (by positivity) hden_le
        _ = (b * C_boot / c_lo ^ 2) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := by
            field_simp [hc_lo.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    have hB : |(b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a)))| ≤
        (b * a / (2 * c_lo ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
      have hx_nn : 0 ≤ a / (z 0 + (k : ℝ) * a) := div_nonneg ha.le (hlin_pos k).le
      obtain ⟨hl0, hlu⟩ := sub_log_one_add_le_half_sq_w1 hx_nn
      rw [abs_mul, abs_of_pos (div_pos hb ha), abs_of_nonneg hl0]
      have hsq : (a / (z 0 + (k : ℝ) * a)) ^ 2 ≤ (a / (c_lo * ((k : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ hx_nn (div_le_div_of_nonneg_left ha.le (by positivity) (hlin_clo k)) 2
      calc (b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a)))
          ≤ (b / a) * ((a / (z 0 + (k : ℝ) * a)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hlu (div_nonneg hb.le ha.le)
        _ ≤ (b / a) * ((a / (c_lo * ((k : ℝ) + 1))) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num))
              (div_nonneg hb.le ha.le)
        _ = (b * a / (2 * c_lo ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
            field_simp [ha.ne', hc_lo.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    linarith [abs_add_le ((z (k + 1) - (z k + a + b / z k)) + (b / z k - b / (z 0 + (k : ℝ) * a)))
        ((b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a)))),
      abs_add_le (z (k + 1) - (z k + a + b / z k)) (b / z k - b / (z 0 + (k : ℝ) * a)),
      hz_step k, hA, hB]
  have hp2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2))
  have hu_sum : Summable (fun k : ℕ ↦ |u (k + 1) - u k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hu_step
      ((he_sum.add (summable_sqrt_div_sq_w1.mul_left _)).add (hp2.mul_left _))
  have hu_diff_sum : Summable (fun k : ℕ ↦ u (k + 1) - u k) :=
    Summable.of_norm_bounded hu_sum fun k ↦ by rw [Real.norm_eq_abs]
  set L_lim : ℝ := u 0 + ∑' k : ℕ, (u (k + 1) - u k)
  have hL_lim : Tendsto u atTop (nhds L_lim) := by
    have ht := tendsto_const_nhds (x := u 0) |>.add hu_diff_sum.hasSum.tendsto_sum_nat
    exact ht.congr fun n ↦ by rw [Finset.sum_range_sub]; ring
  set ℓ_star : ℝ := (ch.M : ℝ) * (2 : ℝ) ^ m₁ * Real.exp (-L_lim / c₁)
  have hM_pos : (0 : ℝ) < (ch.M : ℝ) := Nat.cast_pos.mpr ch.hM
  have hℓ_pos : 0 < ℓ_star := by positivity
  let s : ℕ → ℝ := fun k ↦ z 0 / c₁ + (k : ℝ) * Real.log 2
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ by
    dsimp [s]
    have : 0 < z 0 / c₁ := div_pos (hz_pos 0) hc₁
    have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
    linarith
  have hs_top : Tendsto s atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ (z 0 / c₁) (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
  have hlen_shifted :
      Tendsto (fun k : ℕ ↦ ((2 ^ (m₁ + k) * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y (m₁ + k)))
        atTop (nhds ℓ_star) := by
    have hrew : ∀ k : ℕ,
        ((2 ^ (m₁ + k) * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y (m₁ + k)) =
        ℓ_star * ((z k / c₁) / s k) ^ (51 / 121 : ℝ) * Real.exp (-(u k - L_lim) / c₁) := by
      intro k; unfold twoLoopSpacing
      have hzk_eq : z k = L_lim + (k : ℝ) * a + (b / a) * Real.log (s k) + (u k - L_lim) := by
        dsimp [u, s]; ring
      have hzk_pos : 0 < z k / c₁ := div_pos (hz_pos k) hc₁
      have hexp : Real.exp (-(z k) / c₁) =
          Real.exp (-L_lim / c₁) * ((2 : ℝ) ^ k)⁻¹ * (s k) ^ (-(51 / 121 : ℝ)) *
          Real.exp (-(u k - L_lim) / c₁) := by
        rw [hzk_eq, hba]
        have harg :
            -(L_lim + (k : ℝ) * a + (51 / 121 : ℝ) * c₁ * Real.log (s k) + (u k - L_lim)) / c₁ =
            (-L_lim / c₁) + (-((k : ℝ) * Real.log 2)) + (-(51 / 121 : ℝ) * Real.log (s k)) +
            (-(u k - L_lim) / c₁) := by dsimp [a]; field_simp [hc₁.ne']; ring
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_add]
        have h2k : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        have hsr : Real.exp (-(51 / 121 : ℝ) * Real.log (s k)) = (s k) ^ (-(51 / 121 : ℝ)) := by
          rw [Real.rpow_def_of_pos (hs_pos k), mul_comm]
        rw [h2k, hsr]
      change ((2 ^ (m₁ + k) * ch.M : ℕ) : ℝ) * ((z k / c₁) ^ (51 / 121 : ℝ) * Real.exp (-(z k) / c₁)) = _
      rw [hexp, Real.div_rpow hzk_pos.le (hs_pos k).le, Real.rpow_neg (hs_pos k).le, div_eq_mul_inv]
      push_cast; rw [pow_add]
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      dsimp [ℓ_star]; field_simp [h2k_ne]
    simp_rw [hrew]
    have hrat_lim : Tendsto (fun k : ℕ ↦ (z k / c₁) / s k) atTop (nhds 1) := by
      have hreq : ∀ k : ℕ, (z k / c₁) / s k =
          1 + (51 / 121 : ℝ) * (Real.log (s k) / s k) + ((u k - z 0) / c₁) / s k := fun k ↦ by
        have hzk : z k / c₁ = s k + (51 / 121 : ℝ) * Real.log (s k) + (u k - z 0) / c₁ := by
          dsimp [u, s, a]; rw [hba]; field_simp [hc₁.ne']; ring
        rw [hzk]; field_simp [(hs_pos k).ne']
      simp_rw [hreq]
      have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (s k) / s k) atTop (nhds 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs_top
      have hu_div : Tendsto (fun k : ℕ ↦ ((u k - z 0) / c₁) / s k) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          ((hL_lim.sub tendsto_const_nhds).div_const c₁).mul (tendsto_inv_atTop_zero.comp hs_top)
      simpa using (tendsto_const_nhds.add (hlog_div.const_mul (51 / 121 : ℝ))).add hu_div
    have hrpow_lim : Tendsto (fun k : ℕ ↦ ((z k / c₁) / s k) ^ (51 / 121 : ℝ)) atTop (nhds 1) := by
      have h1 := (Real.continuousAt_rpow_const 1 (51 / 121 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hrat_lim
      simpa [Function.comp_def] using h1
    have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-(u k - L_lim) / c₁)) atTop (nhds 1) := by
      have harg0 : Tendsto (fun k : ℕ ↦ -(u k - L_lim) / c₁) atTop (nhds 0) := by
        simpa using ((hL_lim.sub (tendsto_const_nhds (x := L_lim))).neg).div_const c₁
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg0
    simpa using ((tendsto_const_nhds.mul hrpow_lim).mul hexp_lim)
  have hlen_all :
      Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m))
        atTop (nhds ℓ_star) := by
    have hcomm :
        (fun k : ℕ ↦ ((2 ^ (k + m₁) * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y (k + m₁))) =
        fun k : ℕ ↦ ((2 ^ (m₁ + k) * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y (m₁ + k)) :=
      funext fun k ↦ by rw [Nat.add_comm]
    exact (tendsto_add_atTop_iff_nat m₁).mp (hcomm ▸ hlen_shifted)
  refine ⟨ch, ℓ_star, hℓ_pos, hlen_all, fun ε hε ↦ ?_, fun k hk ↦ ?_⟩
  · have hrel : Tendsto (fun m : ℕ ↦
        |(((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m)) / ℓ_star - 1|) atTop (nhds 0) := by
      have h1 := (hlen_all.div_const ℓ_star).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [div_self hℓ_pos.ne', sub_self] at h1
      simpa using h1.abs
    obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hrel.eventually (gt_mem_nhds hε))
    have hshift_m2 : Tendsto (fun k : ℕ ↦ m₂ + k) atTop atTop :=
      (tendsto_add_atTop_nat m₂).congr fun k ↦ Nat.add_comm k m₂
    refine ⟨m₂, fun k ↦ ch.hcold (m₂ + k),
      ⟨fun k ↦ ch.hcold (m₂ + k), ch.hy_top.comp hshift_m2,
        fun k ↦ Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos _) ch.hM).ne',
        (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          hshift_m2).atTop_mul_const hM_pos).congr fun k ↦ by push_cast; rfl⟩,
      hℓ_pos, hε, fun k ↦ (hm₂ (m₂ + k) (Nat.le_add_right m₂ k)).le⟩
  · have hsimp : (fun m : ℕ ↦
        ((2 ^ (k m) * (2 ^ m * ch.M) : ℕ) : ℝ) * (ℓ_star / ((2 ^ m * ch.M : ℕ) : ℝ))) =
        fun m : ℕ ↦ (2 : ℝ) ^ (k m) * ℓ_star := by
      funext m
      have hNne : ((2 ^ m * ch.M : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos m) ch.hM).ne'
      push_cast; field_simp [hNne]
    rw [hsimp]
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hk).atTop_mul_const hℓ_pos

end Wall1

/-! ## Section 3 (`W2`). Statements on the correlators, and the structures of the target -/

section Wall2AndClauses

/-- Theorem W2a (Complex Hilbert Space OS Contraction).
Any symmetric semigroup `P_t` (`t ≥ 0`) on a complex Hilbert space with bounded orbits
is automatically a contraction `‖P t x‖ ≤ ‖x‖`. -/
theorem os_contraction_of_symm_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → (H →L[ℂ] H)}
    (hP_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hP_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℂ (P t x) y = inner ℂ x (P t y))
    (hP_bdd : ∀ x : H, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖P t x‖ ≤ M) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖P t x‖ ≤ ‖x‖ := by
  intro t ht x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hstep : ∀ s : ℝ, 0 ≤ s → ‖P s x‖ ^ 2 ≤ ‖x‖ * ‖P (2 * s) x‖ := by
    intro s hs
    have h2s : P s (P s x) = P (2 * s) x := by
      have h := hP_add s s hs hs
      rw [show s + s = 2 * s by ring] at h
      rw [h]; rfl
    have hsq : ‖P s x‖ ^ 2 = ‖inner ℂ x (P (2 * s) x)‖ := by
      rw [← h2s, ← hP_symm s hs x (P s x), inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [hsq]
    exact norm_inner_le_norm x (P (2 * s) x)
  have hind : ∀ k : ℕ, ‖P t x‖ ^ (2 ^ k) ≤ ‖x‖ ^ (2 ^ k - 1) * ‖P ((2 : ℝ) ^ k * t) x‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
      rw [← pow_mul, mul_pow, ← pow_mul] at hsq
      have h2s := hstep ((2 : ℝ) ^ k * t) (mul_nonneg (by positivity) ht)
      have hcomb := hsq.trans (mul_le_mul_of_nonneg_left h2s (pow_nonneg (norm_nonneg x) _))
      have he1 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
      have he2 : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
      have he3 : 2 * ((2 : ℝ) ^ k * t) = (2 : ℝ) ^ (k + 1) * t := by rw [pow_succ]; ring
      rw [he1, he3] at hcomb
      have hpowx : ‖x‖ ^ ((2 ^ k - 1) * 2) * (‖x‖ * ‖P ((2 : ℝ) ^ (k + 1) * t) x‖) =
          ‖x‖ ^ (2 ^ (k + 1) - 1) * ‖P ((2 : ℝ) ^ (k + 1) * t) x‖ := by
        rw [← mul_assoc, ← pow_succ, he2]
      exact hcomb.trans_eq hpowx
  by_contra hgt
  push Not at hgt
  set r : ℝ := ‖P t x‖ / ‖x‖
  have hr : 1 < r := (one_lt_div hx_pos).mpr hgt
  obtain ⟨Mx, _, hMx⟩ := hP_bdd x
  have hbd : ∀ k : ℕ, r ^ (2 ^ k) ≤ Mx / ‖x‖ := by
    intro k
    have h1 := (hind k).trans (mul_le_mul_of_nonneg_left (hMx _ (by positivity))
      (pow_nonneg (norm_nonneg x) _))
    have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
    have h3 : ‖x‖ * (‖x‖ ^ (2 ^ k - 1) * Mx) = ‖x‖ ^ (2 ^ k) * Mx := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [← mul_assoc, ← pow_succ', show 2 ^ k - 1 + 1 = 2 ^ k by omega]
    rw [h3] at h2
    rw [div_pow, div_le_div_iff₀ (pow_pos hx_pos (2 ^ k)) hx_pos]
    linarith
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr) (Mx / ‖x‖ + 1)).exists
  have hmono : r ^ K ≤ r ^ (2 ^ K) := pow_le_pow_right₀ hr.le (Nat.lt_two_pow_self (n := K)).le
  linarith [hK, hmono, hbd K]

/-- Theorem W2b (Off-diagonal `E(4) = ℝ⁴ ⋊ O(4)` invariance from ANY vanishing anisotropy defect,
accommodating Wilson-action `O(a_m² (log(1/a_m))^γ)` anomalous dimensions without over-constraining to `a_m²`). -/
theorem e4_invariance_of_vanishing_defect {n : ℕ}
    {S_lat : ℕ → OffDiagSchwartzSubmodule n → ℂ}
    {S : OffDiagSchwartzSubmodule n → ℂ}
    (hlim : ∀ F, Tendsto (fun m ↦ S_lat m F) atTop (nhds (S F)))
    (hdef : ∀ (g : E4Group) (F F' : OffDiagSchwartzSubmodule n),
      (∀ x, F'.1 x = F.1 (fun i ↦ e4Act g (x i))) →
      Tendsto (fun m ↦ ‖S_lat m F' - S_lat m F‖) atTop (nhds 0)) :
    ∀ (g : E4Group) (F F' : OffDiagSchwartzSubmodule n),
      (∀ x, F'.1 x = F.1 (fun i ↦ e4Act g (x i))) → S F' = S F := by
  intro g F F' hF'
  have h1 : Tendsto (fun m ↦ ‖S_lat m F' - S_lat m F‖) atTop (nhds ‖S F' - S F‖) :=
    ((hlim F').sub (hlim F)).norm
  have h0 : ‖S F' - S F‖ = 0 := tendsto_nhds_unique h1 (hdef g F F' hF')
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Theorem W2c (Complex excited state & finite upper gap bound `Δ ≤ log(B_exc / ε_exc) / t₀`). -/
theorem excited_state_of_lattice_short_distance_floor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ Pψ : H} {Δ t₀ B_exc ε_exc : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε_exc)
    {c0 ct : ℕ → ℝ}
    (hc0_lim : Tendsto c0 atTop (nhds (‖ψ‖ ^ 2)))
    (hct_lim : Tendsto ct atTop (nhds (inner ℂ ψ Pψ).re))
    (hc0_le : ∀ᶠ m in atTop, c0 m ≤ B_exc)
    (hct_ge : ∀ᶠ m in atTop, ε_exc ≤ ct m)
    (hdecay : (inner ℂ ψ Pψ).re ≤ Real.exp (-Δ * t₀) * ‖ψ‖ ^ 2) :
    ‖ψ‖ ^ 2 ≤ B_exc ∧ ε_exc ≤ (inner ℂ ψ Pψ).re ∧ ψ ≠ 0 ∧ Δ ≤ Real.log (B_exc / ε_exc) / t₀ := by
  have hnorm_le : ‖ψ‖ ^ 2 ≤ B_exc := le_of_tendsto hc0_lim hc0_le
  have hsurv : ε_exc ≤ (inner ℂ ψ Pψ).re := ge_of_tendsto hct_lim hct_ge
  have hψ_ne : ψ ≠ 0 := by intro h0; rw [h0, inner_zero_left, Complex.zero_re] at hsurv; linarith
  have h1 : ε_exc ≤ Real.exp (-Δ * t₀) * B_exc :=
    hsurv.trans (hdecay.trans (mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le))
  have h2 : Real.exp (Δ * t₀) ≤ B_exc / ε_exc := by
    rw [le_div_iff₀ hε]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Δ * t₀)).le
    rw [← mul_assoc, ← Real.exp_add, show Δ * t₀ + -Δ * t₀ = 0 by ring, Real.exp_zero, one_mul] at hm
    linarith
  have h3 := Real.log_le_log (Real.exp_pos (Δ * t₀)) h2
  rw [Real.log_exp] at h3
  exact ⟨hnorm_le, hsurv, hψ_ne, (le_div_iff₀ ht₀).mpr h3⟩

/-- Theorem W2d (Off-diagonal 15-term Ursell non-Gaussianity derived directly from Schwinger convergence). -/
theorem nongaussian_of_offdiag_ursell4_floor
    {S_lat : ℕ → ∀ n, OffDiagSchwartzSubmodule n → ℂ}
    {S : ∀ n, OffDiagSchwartzSubmodule n → ℂ}
    (hlim : ∀ n F, Tendsto (fun m ↦ S_lat m n F) atTop (nhds (S n F)))
    (Q : OffDiagQuadruple4D) {c₄ : ℝ} (hc₄ : 0 < c₄)
    (hfloor : ∀ᶠ m in atTop, c₄ ≤ ‖ursellCumulant4 (S_lat m) Q‖) :
    c₄ ≤ ‖ursellCumulant4 S Q‖ ∧ ursellCumulant4 S Q ≠ 0 := by
  have hle : c₄ ≤ ‖ursellCumulant4 S Q‖ :=
    ge_of_tendsto (tendsto_ursellCumulant4 hlim Q).norm hfloor
  refine ⟨hle, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at hle; linarith

/-- **`W2e`.** If `r⁸ (log (1 / r))² S₂_rad r → c_AF > 0` as `r → 0⁺`, no constant `c₀` has
    `S₂_rad r = c₀ / r⁸` for all small `r > 0`. -/
theorem asymptotic_freedom_r8_log2_refutes_free_powerlaw
    {S₂_rad : ℝ → ℝ} {c_AF : ℝ} (hc : 0 < c_AF)
    (hAF : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * S₂_rad r) (𝓝[>] 0) (nhds c_AF)) :
    ¬ ∃ c₀ : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, S₂_rad r = c₀ / r ^ 8 := by
  rintro ⟨c₀, hpow⟩
  have hev : (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * S₂_rad r) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ c₀ * (Real.log (1 / r)) ^ 2 := by
    filter_upwards [hpow, self_mem_nhdsWithin] with r hr hpos
    have hr0 : r ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hpos)
    rw [hr]; field_simp [hr0]
  have hlim : Tendsto (fun r : ℝ ↦ c₀ * (Real.log (1 / r)) ^ 2) (𝓝[>] 0) (nhds c_AF) :=
    hAF.congr' hev
  rcases eq_or_ne c₀ 0 with rfl | hc₀
  · simp only [zero_mul] at hlim
    have : (0 : ℝ) = c_AF := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  · have hlog_top : Tendsto (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2) (𝓝[>] 0) atTop := by
      have hinv : Tendsto (fun r : ℝ ↦ 1 / r) (𝓝[>] 0) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (𝓝[>] 0) atTop :=
        Real.tendsto_log_atTop.comp hinv
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
    have hsq_lim : Tendsto (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2) (𝓝[>] 0) (nhds (c_AF / c₀)) := by
      simpa [mul_div_cancel_left₀ _ hc₀] using hlim.div_const c₀
    exact not_tendsto_atTop_of_tendsto_nhds hsq_lim hlog_top

/-- A family of channels with dimensions `chanDim` that are not bounded, among them a scalar, a
    pseudoscalar different from it, a tensor and channels `curvQuad i j k l`; maps
    `mixedState n γs` from the test functions of `n` points to `H` whose ranges span a dense
    subspace, with `mixedState 1` of the scalar channel equal to `wightmanState1`; a nonzero
    vector in the pseudoscalar channel and in one channel `curvQuad`; and `Δ > 0`. -/
structure JW1MultiChannelCurvature4D
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (U_poincare : PoincareProper4D → (H →L[ℂ] H))
    (wightmanState1 : SchwartzMap (SpacetimeN 1) ℂ →L[ℂ] H) (Δ : ℝ) where
  ChannelIdx : Type
  chanDim : ChannelIdx → ℕ
  hdim_unbounded : ∀ D : ℕ, ∃ γ : ChannelIdx, D ≤ chanDim γ
  scalar0pp : ChannelIdx
  pseudoscalar0mp : ChannelIdx
  tensor2pp : ChannelIdx
  curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ChannelIdx
  hdistinct_parity : pseudoscalar0mp ≠ scalar0pp
  mixedState : ∀ n : ℕ, (Fin n → ChannelIdx) → SchwartzMap (SpacetimeN n) ℂ →L[ℂ] H
  hscalar_weld : mixedState 1 (fun _ ↦ scalar0pp) = wightmanState1
  hmixed_dense : Dense (Submodule.span ℂ (⋃ n, ⋃ γs, Set.range (mixedState n γs)) : Set H)
  hpseudoscalar_nontrivial : ∃ f : SchwartzMap (SpacetimeN 1) ℂ, mixedState 1 (fun _ ↦ pseudoscalar0mp) f ≠ 0
  hcurvQuad_nontrivial : ∃ i j k l f, mixedState 1 (fun _ ↦ curvQuad i j k l) f ≠ 0
  hfull_gap : 0 < Δ

/-- A scale `Λ_YM > 0`, a radial function `S₂_rad` and a number `c_AF > 0` with: the connected
    two-point functional `schwinger 2 fg - schwinger 1 f * schwinger 1 g` of a product test
    function is the integral of `fg` against `S₂_rad` of the distance of the two points, and
    `r⁸ (log (1 / r))² S₂_rad r → c_AF` as `r → 0⁺`. -/
structure JW2AsymptoticFreedom4D (c_R : ℝ)
    (schwinger : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) where
  Λ_YM : ℝ
  hΛ_pos : 0 < Λ_YM
  S₂_rad : ℝ → ℝ
  c_AF : ℝ
  hc_AF : 0 < c_AF
  hS₂_kernel : ∀ (f g : OffDiagSchwartzSubmodule 1) (fg : OffDiagSchwartzSubmodule 2),
    (∀ x, fg.1 x = f.1 (fun _ ↦ x 0) * g.1 (fun _ ↦ x 1)) →
    schwinger 2 fg - schwinger 1 f * schwinger 1 g =
      ∫ x : SpacetimeN 2, fg.1 x * (S₂_rad (Real.sqrt (euclidNormSq4 (x 0 - x 1))) : ℂ)
  hshort_dist_AF :
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * S₂_rad r) (𝓝[>] 0) (nhds c_AF)

/-- Operators `T_op μ ν f` on `H`, symmetric in `μ ν`, with `∑ μ, T_op μ ν (∂_μ g) = 0` for every
    test function `g`, and a test function and a vector on which
    `T_op 0 0 - T_op 1 1 - T_op 2 2 - T_op 3 3` is not zero. -/
structure JW3StressEnergyTensor4D
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (U_poincare : PoincareProper4D → (H →L[ℂ] H)) where
  T_op : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ → (H →L[ℂ] H)
  hsymm : ∀ μ ν f, T_op μ ν f = T_op ν μ f
  hconserved : ∀ (ν : Fin 4) (g : SchwartzMap Spacetime4 ℂ) (dg : Fin 4 → SchwartzMap Spacetime4 ℂ),
    (∀ μ x, (dg μ) x = fderiv ℝ g x (Pi.single μ 1)) →
    (∑ μ : Fin 4, T_op μ ν (dg μ)) = 0
  htrace_anomaly : ∃ (f : SchwartzMap Spacetime4 ℂ) (ψ : H),
    (T_op 0 0 f - T_op 1 1 f - T_op 2 2 f - T_op 3 3 f) ψ ≠ 0

/-- A function `C_id` with `r⁸ (log (1 / r))² C_id r → c_AF` as `r → 0⁺`, and numbers `M_rem m`
    that tend to infinity. -/
structure JW4ShortDistanceOPE4D (ChannelIdx : Type) (chanDim : ChannelIdx → ℕ) (c_AF : ℝ) where
  C_id : ℝ → ℝ
  hC_id_AF : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * C_id r) (𝓝[>] 0) (nhds c_AF)
  M_rem : ℕ → ℕ
  hM_rem_top : Tendsto M_rem atTop atTop

/-- The target structure for a compact group `G` with data `D`. (1) Couplings `β_lat m → ∞`,
    sides `L_IR m`, spacings `a_lat m → 0`, `a_lat m > 0`, with `L_IR m * a_lat m → ∞`, radii
    with `r_loc m * a_lat m → 0`, and local gauge fields `φ_lat m`. (2) Linear functionals
    `schwinger n` on the test functions off the diagonal that are the limits of
    `D.latticeSchwinger`, unchanged under `E4Group` and under permutations of the points, with a
    positive variance on one test function. (3) A separable complex Hilbert space `H` with a
    unit vector `Ω`, maps `U_poincare g` that keep the inner product and fix `Ω`, maps
    `U_tube x y` for `y` in the closed forward cone that compose, are symmetric at `x = 0`, fix
    `Ω`, do not raise the norm, and are continuous in the time at `0`; a map `osState` that
    joins `schwinger 1` and `schwinger 2` to `H`; functionals `wightman n` and maps
    `wightmanState n` with dense span, the inner products of the states given by `wightman`,
    and `wightman` unchanged under the swap of two points at spacelike separation. (4) A number
    `Δ > 0` with `‖U_tube x y ψ‖ ≤ exp (-Δ τ(y)) ‖ψ‖` for `ψ ⟂ Ω`; the vectors fixed by all
    `U_tube 0 (t, 0, 0, 0)`, `t > 0`, are the multiples of `Ω`, and the orbits tend to
    `⟨Ω, ψ⟩ Ω`; a vector `ψ_exc ≠ 0`, `ψ_exc ⟂ Ω`, with `Δ ≤ log (B_exc / ε_exc) / t₀`. (5) A
    quadruple `Q_ng` on which the fourth cumulant of `schwinger` is not zero. (6) The four
    structures `jw1`, `jw2`, `jw3`, `jw4`. -/
structure ClayMillenniumYangMills4D (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (D : CompactSimpleGaugeData4D G) where
  -- (1) couplings, sides, spacings, radii and local fields
  β_lat : ℕ → ℝ
  L_IR : ℕ → ℕ
  a_lat : ℕ → ℝ
  r_loc : ℕ → ℕ
  φ_lat : ∀ m : ℕ, LocalGaugeField4D G (L_IR m) (r_loc m)
  hβ_top : Tendsto β_lat atTop atTop
  ha_pos : ∀ m, 0 < a_lat m
  ha_zero : Tendsto a_lat atTop (nhds 0)
  hIR_top : Tendsto (fun m : ℕ ↦ (L_IR m : ℝ) * a_lat m) atTop atTop
  hr_loc_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (nhds 0)
  -- (2) the functionals off the diagonal, limits of `D.latticeSchwinger`
  schwinger : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    Tendsto (fun m ↦ D.latticeSchwinger (β_lat m) (L_IR m) (a_lat m) (φ_lat m) n F)
      atTop (nhds (schwinger n F))
  hSchwinger_zero : ∀ F : OffDiagSchwartzSubmodule 0, schwinger 0 F = F.1 0
  hSchwinger_E4 : ∀ (n : ℕ) (g : E4Group) (F F' : OffDiagSchwartzSubmodule n),
    (∀ x, F'.1 x = F.1 (fun i ↦ e4Act g (x i))) → schwinger n F' = schwinger n F
  hSchwinger_perm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F F' : OffDiagSchwartzSubmodule n),
    (∀ x, F'.1 x = F.1 (x ∘ σ)) → schwinger n F' = schwinger n F
  f_var : OffDiagSchwartzSubmodule 1
  f_var_pair : OffDiagSchwartzSubmodule 2
  hf_positive : f_var ∈ positiveTimeTests
  hf_var_pair : ∀ x : SpacetimeN 2, f_var_pair.1 x = star (f_var.1 (fun _ ↦ timeRefl4 (x 0))) * f_var.1 (fun _ ↦ x 1)
  hf_var_int : (∫ x, f_var_pair.1 x) = ((‖∫ x, f_var.1 x‖ ^ 2 : ℝ) : ℂ)
  hPos_variance : 0 < (schwinger 2 f_var_pair).re - ‖schwinger 1 f_var‖ ^ 2
  -- (3) the Hilbert space, the vector `Ω`, the maps `U_poincare` and `U_tube`
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℂ H]
  [instComplete : CompleteSpace H]
  [instSep : TopologicalSpace.SeparableSpace H]
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  U_poincare : PoincareProper4D → (H →L[ℂ] H)
  hU_id : U_poincare idPoincare4D = ContinuousLinearMap.id ℂ H
  hU_unitary : ∀ g x y, inner ℂ (U_poincare g x) (U_poincare g y) = inner ℂ x y
  hU_vac : ∀ g, U_poincare g Ω = Ω
  U_tube : Spacetime4 → Spacetime4 → (H →L[ℂ] H)
  hTube_zero : U_tube 0 0 = ContinuousLinearMap.id ℂ H
  hTube_add : ∀ x₁ x₂ y₁ y₂, y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
    U_tube (x₁ + x₂) (y₁ + y₂) = (U_tube x₁ y₁).comp (U_tube x₂ y₂)
  hTube_real : ∀ x, U_tube x 0 = U_poincare (poincareTrans x)
  hTube_symm : ∀ y, y ∈ ClosedForwardCone4D → ∀ u v, inner ℂ (U_tube 0 y u) v = inner ℂ u (U_tube 0 y v)
  hTube_vac : ∀ x y, y ∈ ClosedForwardCone4D → U_tube x y Ω = Ω
  hTube_contr : ∀ x y, y ∈ ClosedForwardCone4D → ∀ ψ, ‖U_tube x y ψ‖ ≤ ‖ψ‖
  hP_strong_cont : ∀ ψ : H, Tendsto (fun t : ℝ ↦ U_tube 0 (timeVec4 t) ψ) (𝓝[≥] 0) (nhds ψ)
  -- the map that joins `schwinger` to `(H, Ω, U_tube)`
  osState : positiveTimeTests →ₗ[ℂ] H
  hOS_vac_inner : ∀ f : positiveTimeTests, inner ℂ Ω (osState f) = schwinger 1 f.1
  hOS_time_bridge : ∀ (f g : positiveTimeTests) (t : ℝ) (fg_t : OffDiagSchwartzSubmodule 2),
    0 ≤ t →
    (∀ x : SpacetimeN 2, fg_t.1 x = star (f.1.1 (fun _ ↦ timeRefl4 (x 0))) * g.1.1 (fun _ ↦ x 1 - timeVec4 t)) →
    inner ℂ (osState f) (U_tube 0 (timeVec4 t) (osState g)) = schwinger 2 fg_t
  -- the functionals `wightman`, their states, and the swap of two points at spacelike separation
  wightman : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ
  wightmanState : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] H
  hState_dense : Dense (Submodule.span ℂ (⋃ n, Set.range (wightmanState n)) : Set H)
  hState_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G_t : SchwartzMap (SpacetimeN s) ℂ)
    (FG : SchwartzMap (SpacetimeN (r + s)) ℂ),
    (∀ x, FG x = star (F (fun i ↦ x ⟨r - 1 - i.1, by omega⟩)) * G_t (fun j ↦ x ⟨r + j.1, by omega⟩)) →
    inner ℂ (wightmanState r F) (wightmanState s G_t) = wightman (r + s) FG
  hWightman_locality : ∀ (n : ℕ) (i j : Fin n) (F F' : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x, F x ≠ 0 → minkowskiSq4 (x i - x j) < 0) →
    (∀ x, F' x = F (x ∘ Equiv.swap i j)) →
    wightman n F' = wightman n F
  -- (4) the number `Δ > 0`, the decay, the fixed vectors, the vector `ψ_exc`
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hTube_massGap : ∀ x y, y ∈ ClosedForwardCone4D → ∀ ψ : H, inner ℂ Ω ψ = 0 →
    ‖U_tube x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖
  hvac_unique : ∀ ψ : H,
    (∀ t : ℝ, 0 < t → U_tube 0 (timeVec4 t) ψ = ψ) ↔ ∃ c : ℂ, ψ = c • Ω
  hvac_ergodic : ∀ ψ : H, Tendsto (fun t : ℝ ↦ U_tube 0 (timeVec4 t) ψ) atTop (nhds (inner ℂ Ω ψ • Ω))
  ψ_exc : H
  t₀ : ℝ
  B_exc : ℝ
  ε_exc : ℝ
  ht₀_pos : 0 < t₀
  hε_pos : 0 < ε_exc
  hψ_orth : inner ℂ Ω ψ_exc = 0
  hψ_ne : ψ_exc ≠ 0
  hψ_norm_le : ‖ψ_exc‖ ^ 2 ≤ B_exc
  hψ_surv : ε_exc ≤ (inner ℂ ψ_exc (U_tube 0 (timeVec4 t₀) ψ_exc)).re
  hΔ_upper : Δ ≤ Real.log (B_exc / ε_exc) / t₀
  -- (5) the fourth cumulant of `schwinger` on one quadruple
  Q_ng : OffDiagQuadruple4D
  hUrsell4_ne_zero : ursellCumulant4 (fun n F ↦ schwinger n F) Q_ng ≠ 0
  -- (6) the four clause structures
  jw1 : JW1MultiChannelCurvature4D H Ω U_poincare (wightmanState 1) Δ
  jw2 : JW2AsymptoticFreedom4D D.c_R schwinger
  jw3 : JW3StressEnergyTensor4D H Ω U_poincare
  jw4 : JW4ShortDistanceOPE4D jw1.ChannelIdx jw1.chanDim jw2.c_AF

attribute [instance] ClayMillenniumYangMills4D.instNormed
attribute [instance] ClayMillenniumYangMills4D.instInner
attribute [instance] ClayMillenniumYangMills4D.instComplete
attribute [instance] ClayMillenniumYangMills4D.instSep

/-- The data along a cold chain `ch` at a length `ℓ`: a strictly increasing `sub`, exponents
    `k_IR m → ∞`, radii with `r_loc m * a m → 0` for `a m = ℓ / (2 ^ (sub m) * ch.M)`, local
    gauge fields, linear functionals `S n` that are the limits of `D.latticeSchwinger` along the
    chain, with the difference under `E4Group` tending to zero on the lattice; the Hilbert
    space, the vector `Ω` and the maps of the target, where of the maps `U_tube` only bounded
    orbits along every ray of the closed forward cone are asked; a number `Δ` with
    `log (20 / 17) / ℓ ≤ Δ` and the decay at the rate `Δ` on the vectors orthogonal to `Ω`; a
    vector `ψ_exc ⟂ Ω` with lattice numbers that tend to `‖ψ_exc‖²` and to
    `Re ⟨ψ_exc, U_tube 0 (t₀, 0, 0, 0) ψ_exc⟩`, a ceiling `B_exc` and a floor `ε_exc > 0` for
    all large `m`; a quadruple `Q_ng` and `c₄ > 0` with the fourth cumulant of the lattice
    functionals at least `c₄` in size for all large `m`; and the four structures `jw1`, …,
    `jw4`. -/
structure Wall2CorrelatorWitness4D (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (D : CompactSimpleGaugeData4D G)
    (ch : SummableTwoLoopColdChain D.swapDefect (oneLoopSlope D.c_R)) (ℓ : ℝ) where
  sub : ℕ → ℕ
  k_IR : ℕ → ℕ
  r_loc : ℕ → ℕ
  hsub_mono : StrictMono sub
  hk_IR_top : Tendsto k_IR atTop atTop
  hr_loc_zero : Tendsto (fun m ↦ (r_loc m : ℝ) * (ℓ / ((2 ^ (sub m) * ch.M : ℕ) : ℝ))) atTop (nhds 0)
  φ_lat : ∀ m : ℕ, LocalGaugeField4D G (2 ^ (k_IR m) * (2 ^ (sub m) * ch.M)) (r_loc m)
  S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  hLat_lim : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    Tendsto (fun m ↦ D.latticeSchwinger (ch.y (sub m))
      (2 ^ (k_IR m) * (2 ^ (sub m) * ch.M))
      (ℓ / ((2 ^ (sub m) * ch.M : ℕ) : ℝ)) (φ_lat m) n F)
      atTop (nhds (S n F))
  hS0 : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0
  hE4_def : ∀ (n : ℕ) (g : E4Group) (F F' : OffDiagSchwartzSubmodule n),
    (∀ x, F'.1 x = F.1 (fun i ↦ e4Act g (x i))) →
    Tendsto (fun m ↦
      ‖D.latticeSchwinger (ch.y (sub m)) (2 ^ (k_IR m) * (2 ^ (sub m) * ch.M))
          (ℓ / ((2 ^ (sub m) * ch.M : ℕ) : ℝ)) (φ_lat m) n F' -
       D.latticeSchwinger (ch.y (sub m)) (2 ^ (k_IR m) * (2 ^ (sub m) * ch.M))
          (ℓ / ((2 ^ (sub m) * ch.M : ℕ) : ℝ)) (φ_lat m) n F‖)
      atTop (nhds 0)
  hS_perm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F F' : OffDiagSchwartzSubmodule n),
    (∀ x, F'.1 x = F.1 (x ∘ σ)) → S n F' = S n F
  f_var : OffDiagSchwartzSubmodule 1
  f_var_pair : OffDiagSchwartzSubmodule 2
  hf_positive : f_var ∈ positiveTimeTests
  hf_pair : ∀ x : SpacetimeN 2, f_var_pair.1 x = star (f_var.1 (fun _ ↦ timeRefl4 (x 0))) * f_var.1 (fun _ ↦ x 1)
  hf_int : (∫ x, f_var_pair.1 x) = ((‖∫ x, f_var.1 x‖ ^ 2 : ℝ) : ℂ)
  hPos_var : 0 < (S 2 f_var_pair).re - ‖S 1 f_var‖ ^ 2
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℂ H]
  [instComplete : CompleteSpace H]
  [instSep : TopologicalSpace.SeparableSpace H]
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  U_poincare : PoincareProper4D → (H →L[ℂ] H)
  hU_id : U_poincare idPoincare4D = ContinuousLinearMap.id ℂ H
  hU_unit : ∀ g x y, inner ℂ (U_poincare g x) (U_poincare g y) = inner ℂ x y
  hU_vac : ∀ g, U_poincare g Ω = Ω
  U_tube : Spacetime4 → Spacetime4 → (H →L[ℂ] H)
  hTube_zero : U_tube 0 0 = ContinuousLinearMap.id ℂ H
  hTube_add : ∀ x₁ x₂ y₁ y₂, y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
    U_tube (x₁ + x₂) (y₁ + y₂) = (U_tube x₁ y₁).comp (U_tube x₂ y₂)
  hTube_real : ∀ x, U_tube x 0 = U_poincare (poincareTrans x)
  hTube_symm : ∀ y, y ∈ ClosedForwardCone4D → ∀ u v, inner ℂ (U_tube 0 y u) v = inner ℂ u (U_tube 0 y v)
  hTube_vac : ∀ x y, y ∈ ClosedForwardCone4D → U_tube x y Ω = Ω
  hTube_bdd : ∀ y, y ∈ ClosedForwardCone4D → ∀ ψ : H, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖U_tube 0 (t • y) ψ‖ ≤ M
  hP_sc : ∀ ψ : H, Tendsto (fun t : ℝ ↦ U_tube 0 (timeVec4 t) ψ) (𝓝[≥] 0) (nhds ψ)
  osState : positiveTimeTests →ₗ[ℂ] H
  hOS_vac : ∀ f : positiveTimeTests, inner ℂ Ω (osState f) = S 1 f.1
  hOS_bridge : ∀ (f g : positiveTimeTests) (t : ℝ) (fg_t : OffDiagSchwartzSubmodule 2),
    0 ≤ t →
    (∀ x : SpacetimeN 2, fg_t.1 x = star (f.1.1 (fun _ ↦ timeRefl4 (x 0))) * g.1.1 (fun _ ↦ x 1 - timeVec4 t)) →
    inner ℂ (osState f) (U_tube 0 (timeVec4 t) (osState g)) = S 2 fg_t
  W : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ
  wState : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] H
  hState_dense : Dense (Submodule.span ℂ (⋃ n, Set.range (wState n)) : Set H)
  hState_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G_t : SchwartzMap (SpacetimeN s) ℂ)
    (FG : SchwartzMap (SpacetimeN (r + s)) ℂ),
    (∀ x, FG x = star (F (fun i ↦ x ⟨r - 1 - i.1, by omega⟩)) * G_t (fun j ↦ x ⟨r + j.1, by omega⟩)) →
    inner ℂ (wState r F) (wState s G_t) = W (r + s) FG
  hW_loc : ∀ (n : ℕ) (i j : Fin n) (F F' : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x, F x ≠ 0 → minkowskiSq4 (x i - x j) < 0) →
    (∀ x, F' x = F (x ∘ Equiv.swap i j)) → W n F' = W n F
  Δ : ℝ
  hΔ_ge : Real.log (20 / 17) / ℓ ≤ Δ
  hTube_gap : ∀ x y, y ∈ ClosedForwardCone4D → ∀ ψ : H, inner ℂ Ω ψ = 0 →
    ‖U_tube x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖
  ψ_exc : H
  t₀ : ℝ
  B_exc : ℝ
  ε_exc : ℝ
  c0_exc : ℕ → ℝ
  ct_exc : ℕ → ℝ
  ht₀_pos : 0 < t₀
  hε_pos : 0 < ε_exc
  hψ_orth : inner ℂ Ω ψ_exc = 0
  hc0_lim : Tendsto c0_exc atTop (nhds (‖ψ_exc‖ ^ 2))
  hct_lim : Tendsto ct_exc atTop (nhds (inner ℂ ψ_exc (U_tube 0 (timeVec4 t₀) ψ_exc)).re)
  hc0_ev : ∀ᶠ m in atTop, c0_exc m ≤ B_exc
  hct_ev : ∀ᶠ m in atTop, ε_exc ≤ ct_exc m
  Q_ng : OffDiagQuadruple4D
  c₄ : ℝ
  hc₄_pos : 0 < c₄
  hu4_ev : ∀ᶠ m in atTop,
    c₄ ≤ ‖ursellCumulant4 (fun n F ↦ D.latticeSchwinger (ch.y (sub m))
      (2 ^ (k_IR m) * (2 ^ (sub m) * ch.M)) (ℓ / ((2 ^ (sub m) * ch.M : ℕ) : ℝ)) (φ_lat m) n F) Q_ng‖
  jw1 : JW1MultiChannelCurvature4D H Ω U_poincare (wState 1) Δ
  jw2 : JW2AsymptoticFreedom4D D.c_R S
  jw3 : JW3StressEnergyTensor4D H Ω U_poincare
  jw4 : JW4ShortDistanceOPE4D jw1.ChannelIdx jw1.chanDim jw2.c_AF

attribute [instance] Wall2CorrelatorWitness4D.instNormed
attribute [instance] Wall2CorrelatorWitness4D.instInner
attribute [instance] Wall2CorrelatorWitness4D.instComplete
attribute [instance] Wall2CorrelatorWitness4D.instSep

/-- For every cold chain `ch` of `D.swapDefect` at `c₁ = oneLoopSlope D.c_R` and every `ℓ > 0`,
    a `Wall2CorrelatorWitness4D G D ch ℓ`. -/
structure Wall2GroundedCorrelatorControl4D (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (D : CompactSimpleGaugeData4D G) where
  build : ∀ (ch : SummableTwoLoopColdChain D.swapDefect (oneLoopSlope D.c_R)) (ℓ : ℝ),
    0 < ℓ → Wall2CorrelatorWitness4D G D ch ℓ

end Wall2AndClauses

/-! ## Section 4 (`W3`). From the two hypotheses to the structure -/

section MasterAssembly

/-- **`W3`.** FROM data `D` on a compact group `G`, a `Wall1ColdRoute4D D.swapDefect
    (oneLoopSlope D.c_R)` and a `Wall2GroundedCorrelatorControl4D G D`: there are a number
    `ℓ_* > 0`, a `ClayMillenniumYangMills4D G D` whose `Δ` has
    `0 < Δ`, `log (20 / 17) / ℓ_* ≤ Δ` and `Δ ≤ log (B_exc / ε_exc) / t₀`, and a cold chain that
    for every `ε > 0` is, from some rung on, `ColdAlong`, `ColdScale` and
    `TunedWithin (oneLoopSlope D.c_R) · · ℓ_* ε`. The contraction of `U_tube` is drawn from its
    bounded orbits (`os_contraction_of_symm_bounded`), the invariance under `E4Group` from the
    vanishing difference on the lattice, the statements on the fixed vectors and on the limits
    of the orbits from the decay, and the fourth cumulant from its floor on the lattice. -/
theorem two_walls_imply_clay_millennium_yang_mills_4D (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (D : CompactSimpleGaugeData4D G)
    (hWall1 : Wall1ColdRoute4D D.swapDefect (oneLoopSlope D.c_R))
    (hWall2 : Wall2GroundedCorrelatorControl4D G D) :
    ∃ (ℓ_star : ℝ) (𝒯 : ClayMillenniumYangMills4D G D)
      (ch : SummableTwoLoopColdChain D.swapDefect (oneLoopSlope D.c_R)),
      0 < ℓ_star ∧
      0 < 𝒯.Δ ∧
      Real.log (20 / 17) / ℓ_star ≤ 𝒯.Δ ∧
      𝒯.Δ ≤ Real.log (𝒯.B_exc / 𝒯.ε_exc) / 𝒯.t₀ ∧
      (∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong D.swapDefect βs Ns ∧ ColdScale D.swapDefect βs Ns ∧
          TunedWithin (oneLoopSlope D.c_R) βs Ns ℓ_star ε) := by
  have hc₁ : 0 < oneLoopSlope D.c_R := oneLoopSlope_pos D.hc_R
  obtain ⟨ch, ℓ_star, hℓ_pos, _, htuned, _⟩ := wall1_gives_coldChain_and_two_scales hc₁ hWall1
  let W2 := hWall2.build ch ℓ_star hℓ_pos
  let a_seq : ℕ → ℝ := fun m ↦ ℓ_star / ((2 ^ (W2.sub m) * ch.M : ℕ) : ℝ)
  let L_seq : ℕ → ℕ := fun m ↦ 2 ^ (W2.k_IR m) * (2 ^ (W2.sub m) * ch.M)
  have hlog_pos : 0 < Real.log (20 / 17) := Real.log_pos (by norm_num : (1 : ℝ) < 20 / 17)
  have hΔ_pos : 0 < W2.Δ := lt_of_lt_of_le (div_pos hlog_pos hℓ_pos) W2.hΔ_ge
  have hM_pos : (0 : ℝ) < (ch.M : ℝ) := Nat.cast_pos.mpr ch.hM
  have ha_pos : ∀ m, 0 < a_seq m := fun m ↦ by
    dsimp [a_seq]; exact div_pos hℓ_pos (by push_cast; positivity)
  have ha_zero : Tendsto a_seq atTop (nhds 0) := by
    have hden : Tendsto (fun m : ℕ ↦ ((2 ^ (W2.sub m) * ch.M : ℕ) : ℝ)) atTop atTop :=
      (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        W2.hsub_mono.tendsto_atTop).atTop_mul_const hM_pos).congr fun m ↦ by push_cast; rfl
    exact tendsto_const_nhds.div_atTop hden
  have hIR_top : Tendsto (fun m : ℕ ↦ (L_seq m : ℝ) * a_seq m) atTop atTop := by
    have hsimp : (fun m : ℕ ↦ (L_seq m : ℝ) * a_seq m) = fun m : ℕ ↦ (2 : ℝ) ^ (W2.k_IR m) * ℓ_star := by
      funext m; dsimp [L_seq, a_seq]
      have hNne : ((2 ^ (W2.sub m) * ch.M : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos _) ch.hM).ne'
      push_cast; field_simp [hNne]
    rw [hsimp]
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp W2.hk_IR_top).atTop_mul_const hℓ_pos
  -- Step 1 (`W2a`): the contraction of `U_tube` from its bounded orbits along the rays of the cone
  have hTube_contr : ∀ x y, y ∈ ClosedForwardCone4D → ∀ ψ : W2.H, ‖W2.U_tube x y ψ‖ ≤ ‖ψ‖ := by
    intro x y hy ψ
    have h0_contr : ‖W2.U_tube 0 y ψ‖ ≤ ‖ψ‖ := by
      have hc := os_contraction_of_symm_bounded (P := fun t : ℝ ↦ W2.U_tube 0 (t • y))
        (fun s t hs ht ↦ by
          rw [add_smul]
          simpa using W2.hTube_add 0 0 (s • y) (t • y)
            (smul_mem_closedForwardCone hs hy) (smul_mem_closedForwardCone ht hy))
        (fun t ht u v ↦ W2.hTube_symm (t • y) (smul_mem_closedForwardCone ht hy) u v)
        (W2.hTube_bdd y hy) 1 zero_le_one ψ
      simpa using hc
    have hsplit : W2.U_tube x y ψ = W2.U_poincare (poincareTrans x) (W2.U_tube 0 y ψ) := by
      have h := congrFun (congrArg DFunLike.coe
        (W2.hTube_add x 0 0 y zero_mem_closedForwardCone hy)) ψ
      simpa [W2.hTube_real x] using h
    have hnorm_unit : ∀ v : W2.H, ‖W2.U_poincare (poincareTrans x) v‖ = ‖v‖ := by
      intro v
      have hsq : ‖W2.U_poincare (poincareTrans x) v‖ ^ 2 = ‖v‖ ^ 2 := by
        have hi := congrArg Complex.re (W2.hU_unit (poincareTrans x) v v)
        simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hi
      nlinarith [norm_nonneg (W2.U_poincare (poincareTrans x) v), norm_nonneg v]
    rw [hsplit, hnorm_unit]
    exact h0_contr
  -- Step 2 (`W2b`): the invariance under `E4Group` from the vanishing difference on the lattice
  have hS_E4 : ∀ (n : ℕ) (g : E4Group) (F F' : OffDiagSchwartzSubmodule n),
      (∀ x, F'.1 x = F.1 (fun i ↦ e4Act g (x i))) → W2.S n F' = W2.S n F :=
    fun n ↦ e4_invariance_of_vanishing_defect (W2.hLat_lim n) (W2.hE4_def n)
  -- Step 3: the decay of the quadratic form along the time, and the vector `ψ_exc`
  have hquad_e0 : ∀ t : ℝ, 0 ≤ t → ∀ ψ : W2.H, inner ℂ W2.Ω ψ = 0 →
      (inner ℂ ψ (W2.U_tube 0 (timeVec4 t) ψ)).re ≤ Real.exp (-W2.Δ * t) * ‖ψ‖ ^ 2 := by
    intro t ht ψ hψ
    have h1 : (inner ℂ ψ (W2.U_tube 0 (timeVec4 t) ψ)).re ≤ ‖inner ℂ ψ (W2.U_tube 0 (timeVec4 t) ψ)‖ :=
      Complex.re_le_norm _
    have h2 : ‖inner ℂ ψ (W2.U_tube 0 (timeVec4 t) ψ)‖ ≤ ‖ψ‖ * ‖W2.U_tube 0 (timeVec4 t) ψ‖ :=
      norm_inner_le_norm _ _
    have h3 : ‖W2.U_tube 0 (timeVec4 t) ψ‖ ≤ Real.exp (-W2.Δ * t) * ‖ψ‖ := by
      have hg := W2.hTube_gap 0 (timeVec4 t) (timeVec4_mem_closedForwardCone ht) ψ hψ
      rwa [properTime4D_timeVec4 ht] at hg
    have h4 : ‖ψ‖ * ‖W2.U_tube 0 (timeVec4 t) ψ‖ ≤ Real.exp (-W2.Δ * t) * ‖ψ‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h3 (norm_nonneg ψ)
      linarith [show ‖ψ‖ * (Real.exp (-W2.Δ * t) * ‖ψ‖) = Real.exp (-W2.Δ * t) * ‖ψ‖ ^ 2 by ring]
    exact h1.trans (h2.trans h4)
  obtain ⟨hψ_norm_le, hψ_surv, hψ_ne, hΔ_upper⟩ :=
    excited_state_of_lattice_short_distance_floor W2.ht₀_pos W2.hε_pos W2.hc0_lim W2.hct_lim
      W2.hc0_ev W2.hct_ev (hquad_e0 W2.t₀ W2.ht₀_pos.le W2.ψ_exc W2.hψ_orth)
  -- Step 4: the fixed vectors and the limits of the orbits
  have hΩ_inner : inner ℂ W2.Ω W2.Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, W2.hΩ_norm]; norm_num
  have hdecomp : ∀ (ψ : W2.H) (t : ℝ), 0 ≤ t →
      ‖W2.U_tube 0 (timeVec4 t) ψ - inner ℂ W2.Ω ψ • W2.Ω‖ ≤
        Real.exp (-W2.Δ * t) * ‖ψ - inner ℂ W2.Ω ψ • W2.Ω‖ := by
    intro ψ t ht
    let φ : W2.H := ψ - inner ℂ W2.Ω ψ • W2.Ω
    have hφ : inner ℂ W2.Ω φ = 0 := by
      dsimp [φ]; rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
    have hsub : W2.U_tube 0 (timeVec4 t) ψ - inner ℂ W2.Ω ψ • W2.Ω = W2.U_tube 0 (timeVec4 t) φ := by
      dsimp [φ]; rw [map_sub, map_smul, W2.hTube_vac 0 (timeVec4 t) (timeVec4_mem_closedForwardCone ht)]
    rw [hsub]
    have hg := W2.hTube_gap 0 (timeVec4 t) (timeVec4_mem_closedForwardCone ht) φ hφ
    rwa [properTime4D_timeVec4 ht] at hg
  have hvac_unique : ∀ ψ : W2.H,
      (∀ t : ℝ, 0 < t → W2.U_tube 0 (timeVec4 t) ψ = ψ) ↔ ∃ c : ℂ, ψ = c • W2.Ω := by
    intro ψ
    constructor
    · intro hfix
      refine ⟨inner ℂ W2.Ω ψ, ?_⟩
      have h1 := hdecomp ψ 1 zero_le_one
      rw [hfix 1 zero_lt_one, mul_one] at h1
      have hexp_lt : Real.exp (-W2.Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h0 : ‖ψ - inner ℂ W2.Ω ψ • W2.Ω‖ = 0 := by nlinarith [norm_nonneg (ψ - inner ℂ W2.Ω ψ • W2.Ω)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · rintro ⟨c, rfl⟩ t ht
      rw [map_smul, W2.hTube_vac 0 (timeVec4 t) (timeVec4_mem_closedForwardCone ht.le)]
  have hvac_ergodic : ∀ ψ : W2.H,
      Tendsto (fun t : ℝ ↦ W2.U_tube 0 (timeVec4 t) ψ) atTop (nhds (inner ℂ W2.Ω ψ • W2.Ω)) := by
    intro ψ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun t : ℝ ↦ Real.exp (-W2.Δ * t) * ‖ψ - inner ℂ W2.Ω ψ • W2.Ω‖) atTop (nhds 0) := by
      have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ_pos))
      simpa using hexp.mul_const ‖ψ - inner ℂ W2.Ω ψ • W2.Ω‖
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hdecomp ψ t ht⟩) hdom
  -- Step 5 (`W2d`): the fourth cumulant of `W2.S` from its floor on the lattice
  have hu4_ne : ursellCumulant4 (fun n F ↦ W2.S n F) W2.Q_ng ≠ 0 :=
    (nongaussian_of_offdiag_ursell4_floor
      (S_lat := fun m n F ↦ D.latticeSchwinger (ch.y (W2.sub m)) (L_seq m) (a_seq m) (W2.φ_lat m) n F)
      (S := fun n F ↦ W2.S n F) W2.hLat_lim W2.Q_ng W2.hc₄_pos W2.hu4_ev).2
  let 𝒯 : ClayMillenniumYangMills4D G D := {
    β_lat := fun m ↦ ch.y (W2.sub m)
    L_IR := L_seq
    a_lat := a_seq
    r_loc := W2.r_loc
    φ_lat := W2.φ_lat
    hβ_top := ch.hy_top.comp W2.hsub_mono.tendsto_atTop
    ha_pos := ha_pos
    ha_zero := ha_zero
    hIR_top := hIR_top
    hr_loc_zero := W2.hr_loc_zero
    schwinger := W2.S
    hLattice_origin := W2.hLat_lim
    hSchwinger_zero := W2.hS0
    hSchwinger_E4 := hS_E4
    hSchwinger_perm := W2.hS_perm
    f_var := W2.f_var
    f_var_pair := W2.f_var_pair
    hf_positive := W2.hf_positive
    hf_var_pair := W2.hf_pair
    hf_var_int := W2.hf_int
    hPos_variance := W2.hPos_var
    H := W2.H
    Ω := W2.Ω
    hΩ_norm := W2.hΩ_norm
    U_poincare := W2.U_poincare
    hU_id := W2.hU_id
    hU_unitary := W2.hU_unit
    hU_vac := W2.hU_vac
    U_tube := W2.U_tube
    hTube_zero := W2.hTube_zero
    hTube_add := W2.hTube_add
    hTube_real := W2.hTube_real
    hTube_symm := W2.hTube_symm
    hTube_vac := W2.hTube_vac
    hTube_contr := hTube_contr
    hP_strong_cont := W2.hP_sc
    osState := W2.osState
    hOS_vac_inner := W2.hOS_vac
    hOS_time_bridge := W2.hOS_bridge
    wightman := W2.W
    wightmanState := W2.wState
    hState_dense := W2.hState_dense
    hState_inner := W2.hState_inner
    hWightman_locality := W2.hW_loc
    Δ := W2.Δ
    hΔ_pos := hΔ_pos
    hTube_massGap := W2.hTube_gap
    hvac_unique := hvac_unique
    hvac_ergodic := hvac_ergodic
    ψ_exc := W2.ψ_exc
    t₀ := W2.t₀
    B_exc := W2.B_exc
    ε_exc := W2.ε_exc
    ht₀_pos := W2.ht₀_pos
    hε_pos := W2.hε_pos
    hψ_orth := W2.hψ_orth
    hψ_ne := hψ_ne
    hψ_norm_le := hψ_norm_le
    hψ_surv := hψ_surv
    hΔ_upper := hΔ_upper
    Q_ng := W2.Q_ng
    hUrsell4_ne_zero := hu4_ne
    jw1 := W2.jw1
    jw2 := W2.jw2
    jw3 := W2.jw3
    jw4 := W2.jw4
  }
  exact ⟨ℓ_star, 𝒯, ch, hℓ_pos, hΔ_pos, W2.hΔ_ge, hΔ_upper, htuned⟩

end MasterAssembly

/-! ## Section 5 (`W4`). Eight statements that exclude -/

section FoilSieveAndAntiStandInControls

/-- **`W4.1`.** If `1 / 80 < A β N` for every `β ≥ β_c` and every `N ≥ 1`, no one of the five
    hypotheses of `Wall1ColdRoute4D A c₁` holds. -/
theorem kill_switch_terminal_hot_refutes_wall1 {A : ℝ → ℕ → ℝ} {c₁ β_c : ℝ}
    (hc₁ : 0 < c₁) (hhot : ∀ β : ℝ, β_c ≤ β → ∀ N : ℕ, 1 ≤ N → 1 / 80 < A β N) :
    ¬ Wall1ColdRoute4D A c₁ := by
  intro hW1
  obtain ⟨ch⟩ := coldChain_of_wall1 hc₁ hW1
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ch.hy_top β_c).exists
  have hN : 1 ≤ 2 ^ m * ch.M :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos m) ch.hM).ne'
  exact not_le.mpr (hhot (ch.y m) hm (2 ^ m * ch.M) hN) (ch.hcold m)

/-- **`W4.2`.** If along every base side `M ≥ 1` and every sequence of couplings that tends to
    infinity some rung reads more than `1 / 80`, no one of the five hypotheses of
    `Wall1ColdRoute4D A c₁` holds. -/
theorem kill_switch_conformal_window_refutes_wall1 {A : ℝ → ℕ → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁)
    (hconf : ∀ (M : ℕ) (y : ℕ → ℝ), 1 ≤ M → Tendsto y atTop atTop → ∃ m : ℕ, 1 / 80 < A (y m) (2 ^ m * M)) :
    ¬ Wall1ColdRoute4D A c₁ := by
  intro hW1
  obtain ⟨ch⟩ := coldChain_of_wall1 hc₁ hW1
  obtain ⟨m, hm⟩ := hconf ch.M ch.y ch.hM ch.hy_top
  exact not_le.mpr hm (ch.hcold m)

/-- **`W4.3a`.** A commutative group has no `CompactSimpleGaugeData4D`. -/
theorem kill_switch_abelian_refutes_gauge_data (G : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    IsEmpty (CompactSimpleGaugeData4D G) :=
  ⟨fun D ↦ by obtain ⟨g, h, hne⟩ := D.hnonabelian; exact hne (mul_comm g h)⟩

/-- **`W4.3b`.** A finite group has no `CompactSimpleGaugeData4D`. -/
theorem kill_switch_finite_refutes_gauge_data (G : Type)
    [Group G] [Finite G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    IsEmpty (CompactSimpleGaugeData4D G) :=
  ⟨fun D ↦ not_finite_iff_infinite.mpr D.hinfinite ‹Finite G›⟩

/-- **`W4.4`.** In a `ClayMillenniumYangMills4D` the numbers `L_IR m * a_lat m` have no bound
    `R`. -/
theorem kill_switch_fixed_torus_refutes_clay_target {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {D : CompactSimpleGaugeData4D G}
    (𝒯 : ClayMillenniumYangMills4D G D) (R : ℝ) :
    ¬ (∀ m : ℕ, (𝒯.L_IR m : ℝ) * 𝒯.a_lat m ≤ R) := by
  intro hbdd
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp 𝒯.hIR_top (R + 1)).exists
  linarith [hbdd m]

/-- **`W4.5`.** The functionals `schwinger 1, …, schwinger 4` of a `ClayMillenniumYangMills4D`
    are not the moments of a Gaussian family: no mean `m` and covariance `v` give them on
    product test functions by the Gaussian formulas (the case `v = 0` is a constant field). -/
theorem kill_switch_wick_gaussian_refutes_clay_target {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {D : CompactSimpleGaugeData4D G}
    (𝒯 : ClayMillenniumYangMills4D G D)
    (m : OffDiagSchwartzSubmodule 1 → ℂ)
    (v : OffDiagSchwartzSubmodule 1 → OffDiagSchwartzSubmodule 1 → ℂ)
    (h1 : ∀ f, 𝒯.schwinger 1 f = m f)
    (h2 : ∀ f g fg, (∀ x, fg.1 x = f.1 (fun _ ↦ x 0) * g.1 (fun _ ↦ x 1)) →
      𝒯.schwinger 2 fg = v f g + m f * m g)
    (h3 : ∀ f g h fgh, (∀ x, fgh.1 x = f.1 (fun _ ↦ x 0) * g.1 (fun _ ↦ x 1) * h.1 (fun _ ↦ x 2)) →
      𝒯.schwinger 3 fgh = m f * v g h + m g * v f h + m h * v f g + m f * m g * m h)
    (h4 : ∀ f g h k fghk,
      (∀ x, fghk.1 x = f.1 (fun _ ↦ x 0) * g.1 (fun _ ↦ x 1) * h.1 (fun _ ↦ x 2) * k.1 (fun _ ↦ x 3)) →
      𝒯.schwinger 4 fghk =
        v f g * v h k + v f h * v g k + v f k * v g h
        + m f * m g * v h k + m f * m h * v g k + m f * m k * v g h
        + m g * m h * v f k + m g * m k * v f h + m h * m k * v f g
        + m f * m g * m h * m k) :
    False := by
  apply 𝒯.hUrsell4_ne_zero
  unfold ursellCumulant4
  dsimp only
  rw [h1, h1, h1, h1,
      h2 _ _ _ 𝒯.Q_ng.h₁₂, h2 _ _ _ 𝒯.Q_ng.h₁₃, h2 _ _ _ 𝒯.Q_ng.h₁₄,
      h2 _ _ _ 𝒯.Q_ng.h₂₃, h2 _ _ _ 𝒯.Q_ng.h₂₄, h2 _ _ _ 𝒯.Q_ng.h₃₄,
      h3 _ _ _ _ 𝒯.Q_ng.h₁₂₃, h3 _ _ _ _ 𝒯.Q_ng.h₁₂₄,
      h3 _ _ _ _ 𝒯.Q_ng.h₁₃₄, h3 _ _ _ _ 𝒯.Q_ng.h₂₃₄,
      h4 _ _ _ _ _ 𝒯.Q_ng.h₁₂₃₄]
  exact ursellPoly4_wick_eq_zero _ _ _ _ _ _ _ _ _ _

/-- **`W4.6`.** In a `ClayMillenniumYangMills4D` the radial function `jw2.S₂_rad` is not
    `c₀ / r⁸` for all small `r > 0`, for any constant `c₀`. -/
theorem kill_switch_free_proca_powerlaw_refutes_clay_target {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {D : CompactSimpleGaugeData4D G}
    (𝒯 : ClayMillenniumYangMills4D G D) :
    ¬ ∃ c₀ : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, 𝒯.jw2.S₂_rad r = c₀ / r ^ 8 :=
  asymptotic_freedom_r8_log2_refutes_free_powerlaw 𝒯.jw2.hc_AF 𝒯.jw2.hshort_dist_AF

/-- **`W4.7`.** For `Δ > 0` there are maps `P t` of `ℂ³` with `P 0 = 1`,
    `P (s + t) = P s ∘ P t`, `P t` symmetric and `‖P t x‖ ≤ ‖x‖` for `s, t ≥ 0`, for which
    `P t ψ → ψ` as `t → 0⁺` fails at one `ψ`: `P t (u, v, w) = (u, e^{-Δ t} v, 0)` for
    `t > 0`. -/
theorem kill_switch_discontinuous_projection_refutes_strong_cont (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ (P : ℝ → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))),
      P 0 = ContinuousLinearMap.id ℂ _ ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x y, inner ℂ (P t x) y = inner ℂ x (P t y)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, ‖P t x‖ ≤ ‖x‖) ∧
      ¬ (∀ ψ, Tendsto (fun t : ℝ ↦ P t ψ) (𝓝[≥] 0) (nhds ψ)) := by
  let e2 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 : ℂ)]
  let Q : ℝ → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) := fun t ↦
    if t = 0 then ContinuousLinearMap.id ℂ _
    else
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![v 0, ((Real.exp (-Δ * t) : ℝ) : ℂ) * v 1, 0]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hQ_pos : ∀ t : ℝ, t ≠ 0 → ∀ v : EuclideanSpace ℂ (Fin 3),
      (Q t v) 0 = v 0 ∧ (Q t v) 1 = ((Real.exp (-Δ * t) : ℝ) : ℂ) * v 1 ∧ (Q t v) 2 = 0 := by
    intro t ht v; simp [Q, ht]
  refine ⟨Q, by simp [Q], ?_, ?_, ?_, ?_⟩
  · intro s t hs ht
    rcases hs.eq_or_lt with rfl | hs'
    · simp [Q]
    · rcases ht.eq_or_lt with rfl | ht'
      · simp [Q]
      · have hst : s + t ≠ 0 := by linarith
        ext v i
        have h1 := hQ_pos (s + t) hst v
        have h2 := hQ_pos s hs'.ne' (Q t v)
        have h3 := hQ_pos t ht'.ne' v
        fin_cases i
        · simp [ContinuousLinearMap.comp_apply, h1.1, h2.1, h3.1]
        · change (Q (s + t) v) 1 = (Q s (Q t v)) 1
          rw [h1.2.1, h2.2.1, h3.2.1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
          congr 2; ring
        · change (Q (s + t) v) 2 = (Q s (Q t v)) 2
          rw [h1.2.2, h2.2.2]
  · intro t ht x y
    rcases ht.eq_or_lt with rfl | ht'
    · simp [Q]
    · have hx := hQ_pos t ht'.ne' x
      have hy := hQ_pos t ht'.ne' y
      simp only [PiLp.inner_apply, Fin.sum_univ_three, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2,
        inner_zero_left, inner_zero_right, add_zero]
      have hmid : inner ℂ (((Real.exp (-Δ * t) : ℝ) : ℂ) * x 1) (y 1) =
          inner ℂ (x 1) (((Real.exp (-Δ * t) : ℝ) : ℂ) * y 1) := by
        change inner ℂ (((Real.exp (-Δ * t) : ℝ) : ℂ) • x 1) (y 1) =
          inner ℂ (x 1) (((Real.exp (-Δ * t) : ℝ) : ℂ) • y 1)
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [hmid]
  · intro t ht x
    rcases ht.eq_or_lt with rfl | ht'
    · simp [Q]
    · have hx := hQ_pos t ht'.ne' x
      have hexp : Real.exp (-Δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsq : ‖Q t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx.1, hx.2.1, hx.2.2,
          norm_zero, zero_pow two_ne_zero, add_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : (Real.exp (-Δ * t) * ‖x 1‖) ^ 2 ≤ ‖x 1‖ ^ 2 := by
          rw [mul_pow]
          have : Real.exp (-Δ * t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-Δ * t)]
          nlinarith [sq_nonneg ‖x 1‖]
        nlinarith [sq_nonneg ‖x 2‖]
      nlinarith [norm_nonneg (Q t x), norm_nonneg x]
  · intro hsc
    have hlim := hsc e2
    have hev : (fun t : ℝ ↦ Q t e2) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : EuclideanSpace ℂ (Fin 3)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h := hQ_pos t (ne_of_gt ht) e2
      ext i; fin_cases i
      · change (Q t e2) 0 = 0; rw [h.1]; rfl
      · change (Q t e2) 1 = 0; rw [h.2.1]; simp [e2]
      · change (Q t e2) 2 = 0; exact h.2.2
    have h0 : Tendsto (fun t : ℝ ↦ Q t e2) (𝓝[>] 0) (nhds 0) := tendsto_const_nhds.congr' hev.symm
    have h1 : Tendsto (fun t : ℝ ↦ Q t e2) (𝓝[>] 0) (nhds e2) :=
      hlim.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have heq : (0 : EuclideanSpace ℂ (Fin 3)) = e2 := tendsto_nhds_unique h0 h1
    have h2 := congrFun (congrArg WithLp.ofLp heq) 2
    simp [e2] at h2

/-- **`W4.8`.** In a `ClayMillenniumYangMills4D` the fields `φ_lat m` are not all independent of
    the site: a local field that is independent of the site on a side `L > 4 r + 1` is a
    constant, and a constant field has no positive variance. -/
theorem kill_switch_site_independent_refutes_grounded_origin {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {D : CompactSimpleGaugeData4D G}
    (𝒯 : ClayMillenniumYangMills4D G D) :
    ¬ (∀ m x y U, (𝒯.φ_lat m).val x U = (𝒯.φ_lat m).val y U) := by
  intro hsite
  have hlarge : ∀ᶠ m : ℕ in atTop, 4 * 𝒯.r_loc m + 1 < 𝒯.L_IR m := by
    have h1 : ∀ᶠ m : ℕ in atTop, (𝒯.r_loc m : ℝ) * 𝒯.a_lat m < 1 :=
      𝒯.hr_loc_zero.eventually (gt_mem_nhds one_pos)
    have h2 : ∀ᶠ m : ℕ in atTop, 𝒯.a_lat m < 1 :=
      𝒯.ha_zero.eventually (gt_mem_nhds one_pos)
    have h3 : ∀ᶠ m : ℕ in atTop, (6 : ℝ) ≤ (𝒯.L_IR m : ℝ) * 𝒯.a_lat m :=
      Filter.tendsto_atTop.mp 𝒯.hIR_top 6
    filter_upwards [h1, h2, h3] with m hm1 hm2 hm3
    have ha := 𝒯.ha_pos m
    have hcast : ((4 * 𝒯.r_loc m + 1 : ℕ) : ℝ) < (𝒯.L_IR m : ℝ) := by
      have hmul : ((4 * 𝒯.r_loc m + 1 : ℕ) : ℝ) * 𝒯.a_lat m < (𝒯.L_IR m : ℝ) * 𝒯.a_lat m := by
        push_cast; nlinarith
      exact lt_of_mul_lt_mul_right hmul ha.le
    exact_mod_cast hcast
  have hbound : ∀ᶠ m : ℕ in atTop,
      (D.latticeSchwinger (𝒯.β_lat m) (𝒯.L_IR m) (𝒯.a_lat m) (𝒯.φ_lat m) 2 𝒯.f_var_pair).re ≤
      ‖D.latticeSchwinger (𝒯.β_lat m) (𝒯.L_IR m) (𝒯.a_lat m) (𝒯.φ_lat m) 1 𝒯.f_var‖ ^ 2 := by
    filter_upwards [hlarge] with m hm
    obtain ⟨c, hc⟩ := local_siteIndependent_const hm (𝒯.φ_lat m) (hsite m)
    rw [D.hlattice_const _ _ _ _ c hc 2 𝒯.f_var_pair,
        D.hlattice_const _ _ _ _ c hc 1 𝒯.f_var,
        𝒯.hf_var_int, pow_one, norm_mul, mul_pow]
    have hre : (c ^ 2 * ((‖∫ x, 𝒯.f_var.1 x‖ ^ 2 : ℝ) : ℂ)).re ≤
        ‖c‖ ^ 2 * ‖∫ x, 𝒯.f_var.1 x‖ ^ 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hc_re : (c ^ 2).re ≤ ‖c‖ ^ 2 := by
        rw [sq, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg c.im]
      exact mul_le_mul_of_nonneg_right hc_re (sq_nonneg _)
    exact hre
  have hlim_re : Tendsto (fun m ↦
      (D.latticeSchwinger (𝒯.β_lat m) (𝒯.L_IR m) (𝒯.a_lat m) (𝒯.φ_lat m) 2 𝒯.f_var_pair).re)
      atTop (nhds (𝒯.schwinger 2 𝒯.f_var_pair).re) :=
    (Complex.continuous_re.tendsto _).comp (𝒯.hLattice_origin 2 𝒯.f_var_pair)
  have hlim_norm : Tendsto (fun m ↦
      ‖D.latticeSchwinger (𝒯.β_lat m) (𝒯.L_IR m) (𝒯.a_lat m) (𝒯.φ_lat m) 1 𝒯.f_var‖ ^ 2)
      atTop (nhds (‖𝒯.schwinger 1 𝒯.f_var‖ ^ 2)) :=
    ((𝒯.hLattice_origin 1 𝒯.f_var).norm).pow 2
  have hle := le_of_tendsto_of_tendsto hlim_re hlim_norm hbound
  linarith [𝒯.hPos_variance]

end FoilSieveAndAntiStandInControls

end

end Aperanton.PositiveTimeMillennium4D
