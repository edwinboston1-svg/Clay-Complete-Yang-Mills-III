/-
  Aperanton/ClaySpecFrozenFields4D.lean -- A LATTICE FIELD THAT IS A BOUNDED FUNCTION OF THE
  PLAQUETTE FIELD, WITH ONE MODULUS OF CONTINUITY AT THE FLAT POINT FOR EVERY RUNG, IS NOT
  GROUNDED.

  The specification `ClayMillenniumSpec4D.GroundedYangMills4D` asks for `β_lat m → ∞`.  Its
  negative control 9 (`barePlaquette_not_grounded`) excludes the plaquette field itself.  This
  module excludes the class around it.

   `frozenPlaquetteFunction_not_grounded`: let `g m : ℝ → ℝ` be continuous, bounded by one `B`
      at every `m`, and such that for every `ε > 0` one `δ > 0` serves every `m`:
      `1 - t < δ → |g m t - g m 1| ≤ ε` for `t ≤ 1`.  Then no term of the structure has
      `φ_lat m x U = g m (plaqSiteField x U)`.

  Such fields are local, continuous, gauge invariant and translation covariant: what excludes
  them is that the plaquettes freeze (lane A6's `Peristrophe.plaqSiteField_deficit_le`: the
  expectation of `1 - plaqSiteField` tends to `0` as `β → ∞`, uniformly in the box and in the
  site), so the lattice Schwinger functions of the orders 1 and 2 are `c_m ∫F` and `c_m² ∫F` up
  to an error that tends to `0`, with `c_m = g m 1`, and the limit has no variance
  (`re_le_normSq_of_tendsto` of the specification).

  In particular `g m t = Z_m (t - c_m)` with `Z_m` and `Z_m c_m` bounded is excluded: an affine
  function of the plaquette field has to carry a normalization that is unbounded in `m`.

   `norm_latticeSchwinger_sub_const_le`: if the lattice `n`-point function is within `ε` of a
      constant `C` at every `n` sites, the lattice Schwinger distribution is within `ε ∫‖F‖` of
      `C ∫F` (lane A6's `norm_latticeSchwinger_sub_integral_le` is the case `C = 1`).
   `abs_ymExpect4D_frozen_one`, `abs_ymExpect4D_frozen_two`: the one-site and the two-site
      expectations of such a field against `g m 1` and `(g m 1)²`.

  What is NOT in this module.  A field outside the class: a field whose modulus at the flat
  point degenerates with `m`, or one that is not a function of the plaquette field alone, is not
  decided here.  No term of the structure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayMillenniumSpec4D
import Aperanton.WilsonTimeSymmetries4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecFrozenFields4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe

noncomputable section

/-! ## Part 1. A function with a modulus at `1`, against an affine majorant -/

lemma abs_sub_le_affine {g : ℕ → ℝ → ℝ} {B ε δ : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hgB : ∀ m t, |g m t| ≤ B)
    (hloc : ∀ m t, t ≤ 1 → 1 - t < δ → |g m t - g m 1| ≤ ε)
    (m : ℕ) {t : ℝ} (ht : t ≤ 1) :
    |g m t - g m 1| ≤ ε + 2 * B / δ * (1 - t) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hgB 0 0)
  have h1t : 0 ≤ 1 - t := by linarith
  have hK : 0 ≤ 2 * B / δ := by positivity
  by_cases hlt : 1 - t < δ
  · have h := hloc m t ht hlt
    have hnn : 0 ≤ 2 * B / δ * (1 - t) := mul_nonneg hK h1t
    linarith
  · rw [not_lt] at hlt
    have h1 : |g m t - g m 1| ≤ 2 * B := by
      calc |g m t - g m 1| ≤ |g m t| + |g m 1| := abs_sub _ _
        _ ≤ B + B := add_le_add (hgB m t) (hgB m 1)
        _ = 2 * B := by ring
    have h2 : 2 * B ≤ 2 * B / δ * (1 - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith
    linarith

/-- A sequence whose norm is eventually below every positive multiple of a fixed bound tends
to `0`. -/
lemma tendsto_zero_of_eventually_le {u : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ κ : ℝ, 0 < κ → ∀ᶠ m in atTop, ‖u m‖ ≤ κ * A) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hκ : 0 < ε / (2 * (A + 1)) := by positivity
  filter_upwards [h _ hκ] with m hm
  have h1 : ε / (2 * (A + 1)) * A ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [dist_zero_right]
  linarith

/-! ## Part 2. The lattice side -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE LATTICE SCHWINGER DISTRIBUTION AGAINST A CONSTANT.** -/
theorem norm_latticeSchwinger_sub_const_le (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) {C ε : ℝ}
    (hG : ∀ x : SpacetimeN n, |siteCorr s β N a φ n x - C| ≤ ε)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖latticeSchwinger s β N a φ n F - (C : ℂ) * ∫ x : SpacetimeN n, F x‖ ≤
      ε * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeSchwinger_apply_siteCorr]
  have hFint : Integrable (fun x : SpacetimeN n ↦ F x) volume := F.integrable
  have hGmeas : AEStronglyMeasurable
      (fun x : SpacetimeN n ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ)) volume :=
    (memLp_siteCorr s β N a φ n).aestronglyMeasurable
  have hGF : Integrable
      (fun x : SpacetimeN n ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ) * F x) volume :=
    hFint.bdd_mul (c := siteCorrBound s β N φ n) hGmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_siteCorr_le s β N a φ n x)
  have hFG : Integrable
      (fun x : SpacetimeN n ↦ F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) volume := by
    have e : (fun x : SpacetimeN n ↦ F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) =
        fun x ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ) * F x := by
      funext x
      ring
    rw [e]
    exact hGF
  have hsub : (∫ x : SpacetimeN n, F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) -
      (C : ℂ) * ∫ x : SpacetimeN n, F x =
      ∫ x : SpacetimeN n, F x * (((siteCorr s β N a φ n x - C : ℝ)) : ℂ) := by
    rw [← integral_const_mul, ← integral_sub hFG (hFint.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring
  rw [hsub, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hFint.norm.const_mul ε)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG x) (norm_nonneg _)

variable {s : G → ℝ} {g : ℕ → ℝ → ℝ} {B ε δ η : ℝ}

/-- The expectation of the affine majorant. -/
lemma ymExpect4D_majorant (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (K : ℝ) (x : Site4D N) :
    ymExpect4D G s β N (fun U ↦ ε + K * (1 - plaqSiteField s x U)) =
      ε + K * ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) := by
  have hd : Continuous (fun U : Link4D N → G ↦ 1 - plaqSiteField s x U) :=
    continuous_const.sub (continuous_plaqSiteField hs x)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (continuous_const (y := ε)) (hd.const_mul K),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N ε,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N K]

/-- **THE ONE-SITE EXPECTATION OF A FROZEN FIELD.** -/
theorem abs_ymExpect4D_frozen_one (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1)
    (hs1 : 0 < s 1) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hgcont : ∀ m, Continuous (g m)) (hgB : ∀ m t, |g m t| ≤ B)
    (hloc : ∀ m t, t ≤ 1 → 1 - t < δ → |g m t - g m 1| ≤ ε)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hη : ∀ x : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤ η)
    (m : ℕ) (x : Site4D N) :
    |ymExpect4D G s β N (fun U ↦ g m (plaqSiteField s x U)) - g m 1| ≤
      ε + 2 * B / δ * η := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hgB 0 0)
  have hK : 0 ≤ 2 * B / δ := by positivity
  have hA : Continuous (fun U : Link4D N → G ↦ g m (plaqSiteField s x U)) :=
    (hgcont m).comp (continuous_plaqSiteField hs x)
  have hH : Continuous (fun U : Link4D N → G ↦ ε + 2 * B / δ * (1 - plaqSiteField s x U)) :=
    continuous_const.add ((continuous_const.sub (continuous_plaqSiteField hs x)).const_mul _)
  have hle1 : ∀ U : Link4D N → G, plaqSiteField s x U ≤ 1 :=
    fun U ↦ (abs_le.mp (abs_plaqSiteField_le_one habs hs1 x U)).2
  have h1 : ymExpect4D G s β N (fun U ↦ g m (plaqSiteField s x U)) - g m 1 =
      ymExpect4D G s β N (fun U ↦ g m (plaqSiteField s x U) - g m 1) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hA continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (g m 1)]
  rw [h1]
  have h2 := Aperanton.Peristrophe.abs_ymExpect4D_le hs β
    (fun U : Link4D N → G ↦ g m (plaqSiteField s x U) - g m 1) hH
    (fun U ↦ abs_sub_le_affine hδ hε hgB hloc m (hle1 U))
  rw [ymExpect4D_majorant hs β N (2 * B / δ) x] at h2
  have h3 : 2 * B / δ * ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤
      2 * B / δ * η := mul_le_mul_of_nonneg_left (hη x) hK
  linarith

/-- **THE TWO-SITE EXPECTATION OF A FROZEN FIELD.** -/
theorem abs_ymExpect4D_frozen_two (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1)
    (hs1 : 0 < s 1) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hgcont : ∀ m, Continuous (g m)) (hgB : ∀ m t, |g m t| ≤ B)
    (hloc : ∀ m t, t ≤ 1 → 1 - t < δ → |g m t - g m 1| ≤ ε)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hη : ∀ x : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤ η)
    (m : ℕ) (x y : Site4D N) :
    |ymExpect4D G s β N (fun U ↦ g m (plaqSiteField s x U) * g m (plaqSiteField s y U)) -
        g m 1 ^ 2| ≤ 2 * B * (ε + 2 * B / δ * η) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hgB 0 0)
  have hK : 0 ≤ 2 * B / δ := by positivity
  have hAx : Continuous (fun U : Link4D N → G ↦ g m (plaqSiteField s x U)) :=
    (hgcont m).comp (continuous_plaqSiteField hs x)
  have hAy : Continuous (fun U : Link4D N → G ↦ g m (plaqSiteField s y U)) :=
    (hgcont m).comp (continuous_plaqSiteField hs y)
  have hHx : Continuous (fun U : Link4D N → G ↦ ε + 2 * B / δ * (1 - plaqSiteField s x U)) :=
    continuous_const.add ((continuous_const.sub (continuous_plaqSiteField hs x)).const_mul _)
  have hHy : Continuous (fun U : Link4D N → G ↦ ε + 2 * B / δ * (1 - plaqSiteField s y U)) :=
    continuous_const.add ((continuous_const.sub (continuous_plaqSiteField hs y)).const_mul _)
  have hAxy : Continuous (fun U : Link4D N → G ↦
      g m (plaqSiteField s x U) * g m (plaqSiteField s y U)) := hAx.mul hAy
  have hBHx : Continuous (fun U : Link4D N → G ↦
      B * (ε + 2 * B / δ * (1 - plaqSiteField s x U))) := hHx.const_mul B
  have hBHy : Continuous (fun U : Link4D N → G ↦
      B * (ε + 2 * B / δ * (1 - plaqSiteField s y U))) := hHy.const_mul B
  have hH2 : Continuous (fun U : Link4D N → G ↦
      B * (ε + 2 * B / δ * (1 - plaqSiteField s x U)) +
        B * (ε + 2 * B / δ * (1 - plaqSiteField s y U))) := hBHx.add hBHy
  have hle1 : ∀ (z : Site4D N) (U : Link4D N → G), plaqSiteField s z U ≤ 1 :=
    fun z U ↦ (abs_le.mp (abs_plaqSiteField_le_one habs hs1 z U)).2
  have h1 : ymExpect4D G s β N
        (fun U ↦ g m (plaqSiteField s x U) * g m (plaqSiteField s y U)) - g m 1 ^ 2 =
      ymExpect4D G s β N
        (fun U ↦ g m (plaqSiteField s x U) * g m (plaqSiteField s y U) - g m 1 ^ 2) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hAxy
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (g m 1 ^ 2)]
  rw [h1]
  have hpt : ∀ U : Link4D N → G,
      |g m (plaqSiteField s x U) * g m (plaqSiteField s y U) - g m 1 ^ 2| ≤
        B * (ε + 2 * B / δ * (1 - plaqSiteField s x U)) +
          B * (ε + 2 * B / δ * (1 - plaqSiteField s y U)) := by
    intro U
    have hx := abs_sub_le_affine hδ hε hgB hloc m (hle1 x U)
    have hy := abs_sub_le_affine hδ hε hgB hloc m (hle1 y U)
    have e : g m (plaqSiteField s x U) * g m (plaqSiteField s y U) - g m 1 ^ 2 =
        (g m (plaqSiteField s x U) - g m 1) * g m (plaqSiteField s y U) +
          g m 1 * (g m (plaqSiteField s y U) - g m 1) := by ring
    rw [e]
    calc |(g m (plaqSiteField s x U) - g m 1) * g m (plaqSiteField s y U) +
          g m 1 * (g m (plaqSiteField s y U) - g m 1)|
        ≤ |(g m (plaqSiteField s x U) - g m 1) * g m (plaqSiteField s y U)| +
            |g m 1 * (g m (plaqSiteField s y U) - g m 1)| := abs_add_le _ _
      _ = |g m (plaqSiteField s x U) - g m 1| * |g m (plaqSiteField s y U)| +
            |g m 1| * |g m (plaqSiteField s y U) - g m 1| := by rw [abs_mul, abs_mul]
      _ ≤ (ε + 2 * B / δ * (1 - plaqSiteField s x U)) * B +
            B * (ε + 2 * B / δ * (1 - plaqSiteField s y U)) :=
          add_le_add (mul_le_mul hx (hgB m _) (abs_nonneg _) (le_trans (abs_nonneg _) hx))
            (mul_le_mul (hgB m 1) hy (abs_nonneg _) hB0)
      _ = B * (ε + 2 * B / δ * (1 - plaqSiteField s x U)) +
            B * (ε + 2 * B / δ * (1 - plaqSiteField s y U)) := by ring
  have h2 := Aperanton.Peristrophe.abs_ymExpect4D_le hs β
    (fun U : Link4D N → G ↦
      g m (plaqSiteField s x U) * g m (plaqSiteField s y U) - g m 1 ^ 2)
    hH2 hpt
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hBHx hBHy,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N B,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N B,
    ymExpect4D_majorant hs β N (2 * B / δ) x, ymExpect4D_majorant hs β N (2 * B / δ) y] at h2
  have h3x : 2 * B / δ * ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤
      2 * B / δ * η := mul_le_mul_of_nonneg_left (hη x) hK
  have h3y : 2 * B / δ * ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s y U) ≤
      2 * B / δ * η := mul_le_mul_of_nonneg_left (hη y) hK
  nlinarith [mul_le_mul_of_nonneg_left h3x hB0, mul_le_mul_of_nonneg_left h3y hB0]

end Lattice

/-! ## Part 3. The theorem -/

/-- **A BOUNDED FUNCTION OF THE PLAQUETTE FIELD WITH ONE MODULUS AT THE FLAT POINT FOR EVERY
RUNG IS NOT GROUNDED.** -/
theorem frozenPlaquetteFunction_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (g : ℕ → ℝ → ℝ) (B : ℝ)
    (hgcont : ∀ m, Continuous (g m)) (hgB : ∀ m t, |g m t| ≤ B)
    (hgequi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m t, t ≤ 1 → 1 - t < δ → |g m t - g m 1| ≤ ε) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ (m : ℕ) (x : Site4D (cube4 (Q.N_lat m))) (U : Link4D (cube4 (Q.N_lat m)) → G),
        Q.φ_lat m x U = g m (plaqSiteField L.carrier.wilsonPlaq x U) := by
  rintro ⟨Q, hfield⟩
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le L.carrier
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  have hmax : ∀ u : G, L.carrier.wilsonPlaq u ≤ L.carrier.wilsonPlaq 1 :=
    fun u ↦ (le_abs_self _).trans (habs u)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hgB 0 0)
  have hNZ : ∀ m : ℕ, NeZero (Q.N_lat m) := fun m ↦ ⟨(Q.hN_pos m).ne'⟩
  have hφ : ∀ m : ℕ, Q.φ_lat m =
      fun x U ↦ g m (plaqSiteField L.carrier.wilsonPlaq x U) :=
    fun m ↦ funext fun x ↦ funext fun U ↦ hfield m x U
  -- for every κ the one-site and the two-site functions are eventually within κ and 2 B κ
  have hev : ∀ κ : ℝ, 0 < κ → ∀ᶠ m in atTop,
      (∀ x : SpacetimeN 1, |siteCorr L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m))
          (Q.a_lat m) (Q.φ_lat m) 1 x - g m 1| ≤ κ) ∧
      (∀ x : SpacetimeN 2, |siteCorr L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m))
          (Q.a_lat m) (Q.φ_lat m) 2 x - g m 1 ^ 2| ≤ 2 * B * κ) := by
    intro κ hκ
    obtain ⟨δ, hδ, hloc⟩ := hgequi (κ / 2) (by positivity)
    have hK : 0 ≤ 2 * B / δ := by positivity
    obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le hs hmax hs1
      (η := κ / (2 * (2 * B / δ + 1))) (by positivity)
    have hκ' : κ / 2 + 2 * B / δ * (κ / (2 * (2 * B / δ + 1))) ≤ κ := by
      have h1 : 2 * B / δ * (κ / (2 * (2 * B / δ + 1))) ≤ κ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    filter_upwards [Q.hβ_tendsto_atTop.eventually_ge_atTop β₀] with m hm
    have hη := hβ₀ (Q.β_lat m) hm (cube4 (Q.N_lat m))
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have h := abs_ymExpect4D_frozen_one hs habs hs1 hδ (by positivity : (0 : ℝ) ≤ κ / 2)
        hgcont hgB hloc (Q.β_lat m) (cube4 (Q.N_lat m)) hη m
        (idxSite (cube4 (Q.N_lat m)) (cellIdx (Q.a_lat m) 1 x 0))
      have e : siteCorr L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.a_lat m)
          (Q.φ_lat m) 1 x =
          ymExpect4D G L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m))
            (fun U ↦ g m (plaqSiteField L.carrier.wilsonPlaq
              (idxSite (cube4 (Q.N_lat m)) (cellIdx (Q.a_lat m) 1 x 0)) U)) := by
        unfold siteCorr siteCorrSites
        rw [hφ m]
        simp only [Fin.prod_univ_one]
      rw [e]
      exact h.trans hκ'
    · have h := abs_ymExpect4D_frozen_two hs habs hs1 hδ (by positivity : (0 : ℝ) ≤ κ / 2)
        hgcont hgB hloc (Q.β_lat m) (cube4 (Q.N_lat m)) hη m
        (idxSite (cube4 (Q.N_lat m)) (cellIdx (Q.a_lat m) 2 x 0))
        (idxSite (cube4 (Q.N_lat m)) (cellIdx (Q.a_lat m) 2 x 1))
      have e : siteCorr L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.a_lat m)
          (Q.φ_lat m) 2 x =
          ymExpect4D G L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m))
            (fun U ↦ g m (plaqSiteField L.carrier.wilsonPlaq
                (idxSite (cube4 (Q.N_lat m)) (cellIdx (Q.a_lat m) 2 x 0)) U) *
              g m (plaqSiteField L.carrier.wilsonPlaq
                (idxSite (cube4 (Q.N_lat m)) (cellIdx (Q.a_lat m) 2 x 1)) U)) := by
        unfold siteCorr siteCorrSites
        rw [hφ m]
        simp only [Fin.prod_univ_two]
      rw [e]
      exact h.trans (mul_le_mul_of_nonneg_left hκ' (by positivity))
  -- the lattice Schwinger functions of the orders 1 and 2 against the constants
  have hlim1 : ∀ F : OffDiagSchwartzSubmodule 1,
      Tendsto (fun m : ℕ ↦ ((g m 1 : ℝ) : ℂ) * ∫ x : SpacetimeN 1, F.1 x) atTop
        (𝓝 (Q.schwinger 1 F)) := by
    intro F
    have hdiff : Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.a_lat m)
          (Q.φ_lat m) 1 F.1 - ((g m 1 : ℝ) : ℂ) * ∫ x : SpacetimeN 1, F.1 x) atTop (𝓝 0) := by
      refine tendsto_zero_of_eventually_le (A := ∫ x : SpacetimeN 1, ‖F.1 x‖)
        (integral_nonneg fun x ↦ norm_nonneg (F.1 x)) fun κ hκ ↦ ?_
      filter_upwards [hev κ hκ] with m hm
      exact norm_latticeSchwinger_sub_const_le _ _ _ _ _ 1 hm.1 F.1
    have h := (Q.hLattice_origin 1 F).sub hdiff
    rw [sub_zero] at h
    refine h.congr fun m ↦ ?_
    ring
  have hlim2 : ∀ F : OffDiagSchwartzSubmodule 2,
      Tendsto (fun m : ℕ ↦ ((g m 1 : ℝ) : ℂ) ^ 2 * ∫ x : SpacetimeN 2, F.1 x) atTop
        (𝓝 (Q.schwinger 2 F)) := by
    intro F
    have hdiff : Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.a_lat m)
          (Q.φ_lat m) 2 F.1 - ((g m 1 ^ 2 : ℝ) : ℂ) * ∫ x : SpacetimeN 2, F.1 x) atTop
        (𝓝 0) := by
      have hJ : 0 ≤ 2 * B * ∫ x : SpacetimeN 2, ‖F.1 x‖ :=
        mul_nonneg (by positivity) (integral_nonneg fun x ↦ norm_nonneg (F.1 x))
      refine tendsto_zero_of_eventually_le hJ fun κ hκ ↦ ?_
      filter_upwards [hev κ hκ] with m hm
      have h := norm_latticeSchwinger_sub_const_le L.carrier.wilsonPlaq (Q.β_lat m)
        (cube4 (Q.N_lat m)) (Q.a_lat m) (Q.φ_lat m) 2 hm.2 F.1
      calc ‖latticeSchwinger L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.a_lat m)
            (Q.φ_lat m) 2 F.1 - ((g m 1 ^ 2 : ℝ) : ℂ) * ∫ x : SpacetimeN 2, F.1 x‖
          ≤ 2 * B * κ * ∫ x : SpacetimeN 2, ‖F.1 x‖ := h
        _ = κ * (2 * B * ∫ x : SpacetimeN 2, ‖F.1 x‖) := by ring
    have h := (Q.hLattice_origin 2 F).sub hdiff
    rw [sub_zero] at h
    refine h.congr fun m ↦ ?_
    push_cast
    ring
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpos⟩ := Q.hPos_variance
  have h1 := hlim1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
    ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
  have h2 := hlim2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)
  rw [integral_reflPair] at h2
  simp only [integral_prodOne] at h1
  have hle := re_le_normSq_of_tendsto h1 h2
  linarith

end

end Aperanton.ClaySpecFrozenFields4D

#print axioms Aperanton.ClaySpecFrozenFields4D.norm_latticeSchwinger_sub_const_le
#print axioms Aperanton.ClaySpecFrozenFields4D.abs_ymExpect4D_frozen_one
#print axioms Aperanton.ClaySpecFrozenFields4D.abs_ymExpect4D_frozen_two
#print axioms Aperanton.ClaySpecFrozenFields4D.frozenPlaquetteFunction_not_grounded
