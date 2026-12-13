/-
  Aperanton/ContinuumRungBridge4D.lean -- Phase IV Continuum-Rung & Reflection-Positivity Bridge.

  Serves: `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` (§1.1, `P2–P4`, `P7–P8`, `P11`),
          `STDLIB/scripts/aperanton_crown_gate.sh`.
  Formalizes in Lean 4.35.0 with zero proof holes, zero custom postulates, zero kernel-bypass
  evaluators, zero stamps, and zero edits to any Wave 1–3 or anchor module (`R4`):
    1. `ColdWithARate`, `coldWithARate_of_exp_cold_side`, and
       `interfaceRungsOrbit2_of_coldWithARate_and_hot_limit` (`W10_007` A2 equivalence via IVT,
       inhabiting `DirectRung0Weld`, `InterfaceRungsOrbit2` with `E = 0, c₀ = 1/80`, and
       `WindowedRungs`, bundled with `W3` / `W9` bars `P2–P3`);
    2. `d2_su2_torus_haar_nonvacuity_r2c` (`R2(c)` concrete non-vacuity on `Link2D N0 N1 → SU2Group`
       product Haar `linkHaar2D`: exact lattice subdivision invariance of `su2TorusPartition2D`,
       `d2CylinderDefectSU2` inhabitation of `W4Bridge.DirectRung0Weld` & `InterfaceRungsOrbit2`,
       and `Mechanism I` fixed-exit pins `P4`);
    3. `ymExpect4D_site_reflection_positive` (`W4` Lemma 1: Osterwalder–Schrader site time-reflection
       positivity across the hyperplane pair `{0, n}` on any periodic 4D torus `Site4D N` with
       `N 0 = 2 * n`, `0 < n`, proved via Fubini factorization and `probHaar_inv` on `linkHaar4D`);
    4. `RepresentationScheme`, `ultrafilter_expectation_cluster_limit`,
       `RepresentationScheme.continuum_bridge_of_cold_rungs` (`W4` Theorem A), and
       `warm_rungs_necessary_for_positive_time_variance` (`W4` Theorem N);
    5. `su2_single_link_boltzmann_sin_sq_floor` (`W4` Lemma 3: exact integration-by-parts identity
       on `[0, π]` proving `su2BoltzmannSinSqExpect x ≥ 3 / (4 + 2 x)` for `x ≥ 0` and `P7`);
    6. `heat_bath_patch_gap_criterion` (`W7` Theorem LP-B / `W10_009` A.7 six-line inner-product
       projection proof for commuting non-overlapping heat-bath operators + `P8`);
    7. `kampyle_four_leg_place_one_reflection` (`KAMPYLE` Stage K1 / K-4: `Γ_1(s)Γ_1(1-s) = 1`,
       `Γ_p(s)Γ_p(1-s) = 1`, Denef 4-leg tree-to-gamma identity, `A_4^{(1)}(a,b,c) = (1-a)(1-b)(1-c)/(abc)`,
       `M̄_{0,n}(𝔽_p)` strata polynomials, and six-leg star-point pins `KA1, KA2, KA8, KA9` / `P11`).
-/
import Aperanton.W3RungsOrbit
import Aperanton.W4RetypedWeld
import Aperanton.W9TheoremW
import Aperanton.AntiphonaMasseySatake
import Aperanton.BufferedCollarRungThreeWeld

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.maxHeartbeats false
set_option linter.unusedVariables false

namespace Aperanton.ContinuumRungBridge4D

open Filter Set Topology MeasureTheory Matrix Finset intervalIntegral
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! ## Section 1. `ColdWithARate` & `W10_007` Item A2 Exact Bar-Hitting IVT Equivalence -/

/-- **COLD WITH A RATE (`ColdWithARate`, `W10_007` A2):**
    Lattice half of the re-typed 4D crossover: there exist a base side `M > 0`, linear coupling
    rate `δ > 0`, and cold witnesses `β_cold m ≥ β_lo + m δ` with `A (β_cold m) (rungN M m) ≤ 1/80`. -/
structure ColdWithARate (A : ℝ → ℕ → ℝ) where
  M : ℕ
  hM : 0 < M
  β_lo : ℝ
  δ : ℝ
  hδ : 0 < δ
  β_cold : ℕ → ℝ
  hβ_lin : ∀ m : ℕ, β_lo + (m : ℝ) * δ ≤ β_cold m
  hcold : ∀ m : ℕ, A (β_cold m) (rungN M m) ≤ 1 / 80

/-- **COLD UNBOUNDED (`ColdUnbounded`, §9.1 `T2`):**
    Rate-free lattice coldness schedule: a base side `M > 0` and cold witnesses `β_cold m` tending
    to `+∞` with `A (β_cold m) (rungN M m) ≤ 1/80` (`ColdWithARate` with linear lower growth
    replaced by `Tendsto β_cold atTop atTop`). -/
structure ColdUnbounded (A : ℝ → ℕ → ℝ) where
  M : ℕ
  hM : 0 < M
  β_cold : ℕ → ℝ
  hβ_tendsto : Tendsto β_cold atTop atTop
  hcold : ∀ m : ℕ, A (β_cold m) (rungN M m) ≤ 1 / 80

/-- Every `ColdWithARate` schedule canonically forgets its rate to yield `ColdUnbounded` (§9.1 `T2`). -/
def ColdWithARate.toColdUnbounded {A : ℝ → ℕ → ℝ} (c : ColdWithARate A) : ColdUnbounded A where
  M := c.M
  hM := c.hM
  β_cold := c.β_cold
  hβ_tendsto := by
    have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * c.δ) atTop atTop := hnat.atTop_mul_const c.hδ
    have hlin : Tendsto (fun m : ℕ ↦ c.β_lo + (m : ℝ) * c.δ) atTop atTop :=
      tendsto_atTop_add_const_left atTop c.β_lo hmul
    exact tendsto_atTop_mono c.hβ_lin hlin
  hcold := c.hcold

/-- **EXPONENTIAL COLD-SIDE ENVELOPE IMPLIES `ColdWithARate` (`coldWithARate_of_exp_cold_side`):**
    If at every `β ≥ β₀` any box of side `N ≥ M · exp(c (β - β₀))` (`c > 0`) lies at or below the
    bar `1/80`, then setting `δ = (ln 13) / c > 0` and `β_cold m = β₀ + m δ` inhabits `ColdWithARate`
    because `M · exp(c · m · (ln 13 / c)) = 13^m M = rungN M m`. -/
def coldWithARate_of_exp_cold_side {A : ℝ → ℕ → ℝ}
    (M : ℕ) (hM : 0 < M) (β₀ c : ℝ) (hc : 0 < c)
    (hNB : ∀ (β : ℝ) (N : ℕ), β₀ ≤ β → (M : ℝ) * Real.exp (c * (β - β₀)) ≤ (N : ℝ) →
      A β N ≤ 1 / 80) :
    ColdWithARate A where
  M := M
  hM := hM
  β_lo := β₀
  δ := Real.log 13 / c
  hδ := div_pos (Real.log_pos (by norm_num)) hc
  β_cold := fun m ↦ β₀ + (m : ℝ) * (Real.log 13 / c)
  hβ_lin := fun _ ↦ le_rfl
  hcold := by
    intro m
    have hlog13_nn : 0 ≤ Real.log 13 := (Real.log_pos (by norm_num)).le
    have hm_nn : 0 ≤ (m : ℝ) * (Real.log 13 / c) :=
      mul_nonneg (Nat.cast_nonneg m) (div_nonneg hlog13_nn hc.le)
    refine hNB (β₀ + (m : ℝ) * (Real.log 13 / c)) (rungN M m) (by linarith) ?_
    have hexp_arg : c * (β₀ + (m : ℝ) * (Real.log 13 / c) - β₀) = (m : ℝ) * Real.log 13 := by
      field_simp [hc.ne']
      ring
    rw [hexp_arg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 13)]
    have hrung : ((rungN M m : ℕ) : ℝ) = (13 : ℝ) ^ m * (M : ℝ) := by simp [rungN]
    rw [hrung]
    linarith

/-- **RATE-FREE `W10_007` ITEM A2 (`interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit`, §9.1 `T3`):**
    Combining `ColdUnbounded A`, continuity in `β`, and a finite-box hot witness above `β_cold m`
    produces via `intermediate_value_Icc` an exact bar-hitting schedule
    `A (β_star m) (rungN M m) = 1/80` above `CU.β_cold m` (hence tending to `+∞`), canonically
    inhabiting `W4Bridge.DirectRung0Weld A`, `W4Bridge.InterfaceRungsOrbit2 A` with `E = 0` and
    `c₀ = 1/80`, and `W4Bridge.WindowedRungs A`, while pinning the `W3` / `W9` rational doubling
    margins (`P2`, `P3`). -/
theorem interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit {A : ℝ → ℕ → ℝ}
    (CU : ColdUnbounded A)
    (hcont : ∀ N : ℕ, 0 < N → Continuous (fun β : ℝ ↦ A β N))
    (hhot : ∀ m : ℕ, ∃ β_hot : ℝ, CU.β_cold m ≤ β_hot ∧ 1 / 80 ≤ A β_hot (rungN CU.M m)) :
    (∃ D : Aperanton.W4Bridge.DirectRung0Weld A,
      D.M = CU.M ∧ (∀ m : ℕ, CU.β_cold m ≤ D.β m) ∧ D.toOrbit2.E = 0 ∧ D.toOrbit2.c₀ = 1 / 80 ∧
      (∀ m : ℕ, A (D.toOrbit2.toWindowedRungs.β m) (rungN D.M m) = 1 / 80)) ∧
    ((1 / 80 : ℝ) - 68 * (17 / 1600) ^ 2 = 3087 / 640000 ∧
      Aperanton.W9Walk.aW 1 = 17 / 1600 ∧
      Aperanton.W9Walk.aW 2 = 4913 / 640000 ∧
      Aperanton.W9Walk.aW 3 = 410338673 / 102400000000 ∧
      1 / 80 - Aperanton.W9Walk.aW 3 = 869661327 / 102400000000) := by
  have hex : ∀ m : ℕ, ∃ b : ℝ, CU.β_cold m ≤ b ∧ A b (rungN CU.M m) = 1 / 80 := by
    intro m
    obtain ⟨β_hot, hle, hhi⟩ := hhot m
    have hN_pos : 0 < rungN CU.M m := rungN_pos CU.hM m
    have hmem : (1 / 80 : ℝ) ∈ Set.Icc (A (CU.β_cold m) (rungN CU.M m)) (A β_hot (rungN CU.M m)) :=
      ⟨CU.hcold m, hhi⟩
    obtain ⟨b, hb_Icc, hb_eq⟩ :=
      intermediate_value_Icc hle (hcont (rungN CU.M m) hN_pos).continuousOn hmem
    exact ⟨b, hb_Icc.1, hb_eq⟩
  choose β_star hβ_star using hex
  let D : Aperanton.W4Bridge.DirectRung0Weld A := {
    β := β_star
    M := CU.M
    hM := CU.hM
    hbar := fun m ↦ (hβ_star m).2
    hβ_tendsto := tendsto_atTop_mono (fun m ↦ (hβ_star m).1) CU.hβ_tendsto
  }
  exact ⟨⟨D, rfl, fun m ↦ (hβ_star m).1, rfl, rfl, fun m ↦ (hβ_star m).2⟩,
    ⟨Aperanton.W3Rungs.budget_two_doublings,
      Aperanton.W9Walk.aW_one,
      Aperanton.W9Walk.aW_two,
      Aperanton.W9Walk.aW_three_exact.1,
      Aperanton.W9Walk.aW_three_exact.2⟩⟩

/-- **`W10_007` ITEM A2 (`interfaceRungsOrbit2_of_coldWithARate_and_hot_limit`, `P2`, `P3`, §9.1 `T4`):**
    Combining `ColdWithARate A`, continuity in `β`, and a finite-box hot witness above `β_cold m`
    produces via `interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit` an exact bar-hitting schedule
    `A (β_star m) (rungN M m) = 1/80` satisfying the linear lower bound
    `∀ m, CWR.β_lo + m · CWR.δ ≤ D.β m`, canonically inhabiting `W4Bridge.DirectRung0Weld A`,
    `W4Bridge.InterfaceRungsOrbit2 A` with `E = 0` and `c₀ = 1/80`, and `W4Bridge.WindowedRungs A`,
    while pinning the `W3` / `W9` rational doubling margins (`P2`, `P3`). -/
theorem interfaceRungsOrbit2_of_coldWithARate_and_hot_limit {A : ℝ → ℕ → ℝ}
    (CWR : ColdWithARate A)
    (hcont : ∀ N : ℕ, 0 < N → Continuous (fun β : ℝ ↦ A β N))
    (hhot : ∀ m : ℕ, ∃ β_hot : ℝ, CWR.β_cold m ≤ β_hot ∧ 1 / 80 ≤ A β_hot (rungN CWR.M m)) :
    (∃ D : Aperanton.W4Bridge.DirectRung0Weld A,
      D.M = CWR.M ∧ (∀ m : ℕ, CWR.β_lo + (m : ℝ) * CWR.δ ≤ D.β m) ∧
      D.toOrbit2.E = 0 ∧ D.toOrbit2.c₀ = 1 / 80 ∧
      (∀ m : ℕ, A (D.toOrbit2.toWindowedRungs.β m) (rungN D.M m) = 1 / 80)) ∧
    ((1 / 80 : ℝ) - 68 * (17 / 1600) ^ 2 = 3087 / 640000 ∧
      Aperanton.W9Walk.aW 1 = 17 / 1600 ∧
      Aperanton.W9Walk.aW 2 = 4913 / 640000 ∧
      Aperanton.W9Walk.aW 3 = 410338673 / 102400000000 ∧
      1 / 80 - Aperanton.W9Walk.aW 3 = 869661327 / 102400000000) := by
  obtain ⟨⟨D, hDM, hge, hDE, hDc0, hbar⟩, hw3w9⟩ :=
    interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit CWR.toColdUnbounded hcont hhot
  exact ⟨⟨D, hDM, fun m ↦ le_trans (CWR.hβ_lin m) (hge m), hDE, hDc0, hbar⟩, hw3w9⟩

/-! ## Section 2. `R2(c)` Concrete 2D `SU(2)` Torus Haar Non-Vacuity & Fixed-Exit Pins (`P4`) -/

/-- **`R2(c)` NON-VACUITY ON `Link2D N0 N1 → SU2Group` (`d2_su2_torus_haar_nonvacuity_r2c`, `P4`):**
    1. On the `2 N0 N1`-link 2D periodic lattice torus carrying product Haar `linkHaar2D SU2Group`,
       `su2TorusPartition2D` satisfies exact `b × b` lattice subdivision invariance
       `su2TorusPartition2D (b * N0) (b * N1) (t / b²) = su2TorusPartition2D N0 N1 t` for every
       `b ≥ 1`, `N0, N1 ≥ 1`, `t > 0` via `su2_2d_lattice_torus_partition_eq_zeta`;
    2. `d2CylinderDefectSU2` inhabits `W4Bridge.InterfaceRungs`, `W4Bridge.InterfaceRungsOrbit2`,
       and `W4Bridge.WindowedRungs` with `E = 0`, `M = 4`, `β 0 = 1`, `0 < c₀ ≤ 1/80`, plus
       `Hyperbaino.DirectRung0Weld`;
    3. Pins `Mechanism I` fixed-exit counts `38416`, `19208`, `28561`, and `derivedPhysicalGap 7`. -/
theorem d2_su2_torus_haar_nonvacuity_r2c :
    (∀ (b N0 N1 : ℕ) [NeZero b] [NeZero N0] [NeZero N1] {t : ℝ}, 0 < t →
      Aperanton.AntiphonaMasseySatake.su2TorusPartition2D (b * N0) (b * N1) (t / (b : ℝ) ^ 2) =
        Aperanton.AntiphonaMasseySatake.su2TorusPartition2D N0 N1 t) ∧
    (∃ I : Aperanton.W4Bridge.InterfaceRungsOrbit2 Aperanton.Hyperbaino.d2CylinderDefectSU2,
      I.M = 4 ∧ I.β 0 = 1 ∧ I.E = 0 ∧ 0 < I.c₀ ∧ I.c₀ ≤ 1 / 80) ∧
    (∃ D : Aperanton.Hyperbaino.DirectRung0Weld Aperanton.Hyperbaino.d2CylinderDefectSU2,
      D.β 0 = 1 ∧ D.M = 4) ∧
    (Fintype.card (Aperanton.LatticeGaugeModel4D.Site4D
        (Aperanton.LatticeGaugeModel4D.boxFull4D 7)) = 38416 ∧
      Fintype.card (Aperanton.LatticeGaugeModel4D.Site4D
        (Aperanton.LatticeGaugeModel4D.boxHalf4D 7)) = 19208 ∧
      (13 : ℕ) ^ 4 = 28561 ∧
      ∀ (a_UV : ℝ), 0 < a_UV →
        Aperanton.AntiphonaMasseySatake.derivedPhysicalGap 7 a_UV = (13 / 1120 : ℝ) / a_UV) := by
  refine ⟨?_, ?_, Aperanton.Hyperbaino.d2_su2_cylinder_inhabits_directRung0Weld_beta1_M4, ?_⟩
  · intro b N0 N1 _ _ _ t ht
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have : NeZero (b * N0) := ⟨Nat.mul_ne_zero (NeZero.ne b) (NeZero.ne N0)⟩
    have : NeZero (b * N1) := ⟨Nat.mul_ne_zero (NeZero.ne b) (NeZero.ne N1)⟩
    have htb : 0 < t / (b : ℝ) ^ 2 := div_pos ht (pow_pos hb_real 2)
    have hs1 := Aperanton.AntiphonaMasseySatake.su2_2d_lattice_torus_partition_eq_zeta
      (b * N0) (b * N1) htb
    have hs2 := Aperanton.AntiphonaMasseySatake.su2_2d_lattice_torus_partition_eq_zeta N0 N1 ht
    have hfun :
        (fun m : ℕ ↦ ((Real.exp (-(((b * N0) * (b * N1) : ℕ) : ℝ) * (t / (b : ℝ) ^ 2) *
            Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ)) =
          (fun m : ℕ ↦ ((Real.exp (-((N0 * N1 : ℕ) : ℝ) * t *
            Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ)) := by
      ext m
      congr 2
      have hb_ne : (b : ℝ) ≠ 0 := hb_real.ne'
      push_cast
      field_simp [hb_ne]
    rw [hfun] at hs1
    exact hs1.unique hs2
  · obtain ⟨D, hβ0, hM⟩ := Aperanton.Hyperbaino.d2_su2_cylinder_inhabits_directRung0Weld_beta1_M4
    have hcold0 : Aperanton.Hyperbaino.d2CylinderDefectSU2 1 4 ≤ 1 / 80 := by
      have hc := D.hbase_cold
      rw [hβ0, hM] at hc
      have hE : 0 ≤ D.E := by simpa using D.hε_sum 0
      linarith
    have hwarm0 : 0 < Aperanton.Hyperbaino.d2CylinderDefectSU2 1 4 := by
      have hw := D.hbase_warm
      have hc0 := D.hc₀
      have hE : 0 ≤ D.E := by simpa using D.hε_sum 0
      rw [hβ0, hM] at hw
      linarith
    refine ⟨{
      β := fun m ↦ (169 : ℝ) ^ m
      M := 4
      hM := by decide
      E := 0
      hE := le_rfl
      hbase_cold := by simpa using hcold0
      hup := by
        intro m _
        have hinv : ∀ k : ℕ,
            Aperanton.Hyperbaino.d2CylinderDefectSU2 ((169 : ℝ) ^ k) (rungN 4 k) =
              Aperanton.Hyperbaino.d2CylinderDefectSU2 1 4 := by
          intro k
          induction k with
          | zero => simp [rungN_zero]
          | succ j ih =>
            have hpow : (169 : ℝ) ^ (j + 1) = 169 * (169 : ℝ) ^ j := by rw [pow_succ]; ring
            rw [hpow, rungN_succ, Aperanton.Hyperbaino.d2CylinderDefectSU2_subdivision_invariant, ih]
        rw [hinv m]
        simp
      c₀ := Aperanton.Hyperbaino.d2CylinderDefectSU2 1 4
      hc₀ := hwarm0
      hbase_warm := by simp
      hdown := by
        intro m _
        have hinv : ∀ k : ℕ,
            Aperanton.Hyperbaino.d2CylinderDefectSU2 ((169 : ℝ) ^ k) (rungN 4 k) =
              Aperanton.Hyperbaino.d2CylinderDefectSU2 1 4 := by
          intro k
          induction k with
          | zero => simp [rungN_zero]
          | succ j ih =>
            have hpow : (169 : ℝ) ^ (j + 1) = 169 * (169 : ℝ) ^ j := by rw [pow_succ]; ring
            rw [hpow, rungN_succ, Aperanton.Hyperbaino.d2CylinderDefectSU2_subdivision_invariant, ih]
        rw [hinv m]
        simp
      hβ_tendsto := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    }, rfl, by simp, rfl, hwarm0, hcold0⟩
  · have hm1 := Aperanton.AntiphonaMasseySatake.mechanism1_fixed_exit_bar_and_bulk_cancellation
      Aperanton.LatticeGaugeModel4D.su2GaugeCarrier 7 1 one_pos
    refine ⟨hm1.2.2.1.2.2, ?_, hm1.2.2.2.2.1, ?_⟩
    · rw [Aperanton.LatticeGaugeModel4D.card_site4D]
      simp [Fin.prod_univ_four, Aperanton.LatticeGaugeModel4D.boxHalf4D]
    · intro a_UV _ha_UV
      unfold Aperanton.AntiphonaMasseySatake.derivedPhysicalGap
      ring

/-! ## Section 3. `W4` Lemma 1: Osterwalder–Schrader Site Time-Reflection Positivity on `Site4D` -/

section SiteReflectionPositivity4D

open Aperanton.LatticeGaugeModel4D

/-- Site time-reflection `θ_0(x_0, x_1, x_2, x_3) = (-x_0, x_1, x_2, x_3)` fixing `x_0 = 0` and
    `x_0 = n` when `N 0 = 2 * n`. -/
def reflSite0 {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N :=
  Function.update x 0 (-x 0)

@[simp]
lemma reflSite0_involutive {N : Fin 4 → ℕ} (x : Site4D N) :
    reflSite0 (reflSite0 x) = x := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp [reflSite0]
  · simp [reflSite0, hμ]

/-- Link involution underlying site time-reflection: timelike links `(x, 0)` map to
    `((-x_0 - 1, \vec{x}), 0)` and spatial links `(x, j)` map to `((-x_0, \vec{x}), j)`. -/
def reflLinkPerm0 {N : Fin 4 → ℕ} : Link4D N ≃ Link4D N where
  toFun e :=
    if e.2 = 0 then (Function.update e.1 0 (-e.1 0 - 1), 0)
    else (reflSite0 e.1, e.2)
  invFun e :=
    if e.2 = 0 then (Function.update e.1 0 (-e.1 0 - 1), 0)
    else (reflSite0 e.1, e.2)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    by_cases hμ : μ = 0
    · subst hμ
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self]
        ring
      · simp [hν]
    · simp [hμ, reflSite0_involutive]
  right_inv e := by
    rcases e with ⟨x, μ⟩
    by_cases hμ : μ = 0
    · subst hμ
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self]
        ring
      · simp [hν]
    · simp [hμ, reflSite0_involutive]

lemma reflLinkPerm0_apply {N : Fin 4 → ℕ} (e : Link4D N) :
    reflLinkPerm0 e =
      if e.2 = 0 then (Function.update e.1 0 (-e.1 0 - 1), 0)
      else (reflSite0 e.1, e.2) := rfl

@[simp]
lemma reflLinkPerm0_snd {N : Fin 4 → ℕ} (e : Link4D N) :
    (reflLinkPerm0 e).2 = e.2 := by
  rw [reflLinkPerm0_apply]
  split_ifs with h
  · exact h.symm
  · rfl

@[simp]
lemma reflLinkPerm0_invol {N : Fin 4 → ℕ} (e : Link4D N) :
    reflLinkPerm0 (reflLinkPerm0 e) = e :=
  reflLinkPerm0.left_inv e

/-- Site time-reflection `(Θ_0 U)` on 4D link configurations `Link4D N → G`: inverts timelike links
    at reflected basepoint `-x_0 - 1` and reflects spatial links without inversion. -/
def reflLinkConfig0 {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (e : Link4D N) : G :=
  if e.2 = 0 then (U (reflLinkPerm0 e))⁻¹ else U (reflLinkPerm0 e)

@[simp]
theorem reflLinkConfig0_involutive {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) :
    reflLinkConfig0 (reflLinkConfig0 U) = U := by
  ext e
  unfold reflLinkConfig0
  by_cases hμ : e.2 = 0 <;> simp [hμ]

/-- Fixed-slice links lying inside the reflection hyperplanes `x_0 = 0` or `x_0 = n`. -/
def isSliceLink {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) : Prop :=
  e.2 ≠ 0 ∧ ((e.1 0).val = 0 ∨ (e.1 0).val = n)

/-- Strictly positive-half links: timelike links `(x, 0)` with `0 ≤ x_0 < n` and spatial links
    `(x, j)` with `0 < x_0 < n`. -/
def isPosHalfLink {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) : Prop :=
  if e.2 = 0 then (e.1 0).val < n else 0 < (e.1 0).val ∧ (e.1 0).val < n

/-- Strictly negative-half links: timelike links `(x, 0)` with `n ≤ x_0 < 2n` and spatial links
    `(x, j)` with `n < x_0 < 2n`. -/
def isNegHalfLink {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) : Prop :=
  if e.2 = 0 then n ≤ (e.1 0).val else n < (e.1 0).val

instance instDecidableIsSliceLink {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) :
    Decidable (isSliceLink n e) := by
  unfold isSliceLink; infer_instance

instance instDecidableIsPosHalfLink {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) :
    Decidable (isPosHalfLink n e) := by
  unfold isPosHalfLink; infer_instance

instance instDecidableIsNegHalfLink {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) :
    Decidable (isNegHalfLink n e) := by
  unfold isNegHalfLink; infer_instance

private lemma zmod_val_neg_sub_one {M n : ℕ} [NeZero M] (hM : M = 2 * n) (hn : 0 < n)
    (z : ZMod M) : (-z - 1).val = 2 * n - 1 - z.val := by
  have hz_lt : z.val < 2 * n := hM ▸ ZMod.val_lt z
  set m : ℕ := 2 * n - 1 - z.val
  have hm_lt : m < M := by omega
  have hsum_nat : z.val + m + 1 = M := by omega
  have hsum_zmod : (z.val : ZMod M) + (m : ZMod M) + 1 = 0 := by
    have hcast : ((z.val + m + 1 : ℕ) : ZMod M) = (M : ZMod M) := congrArg Nat.cast hsum_nat
    simpa using hcast
  rw [ZMod.natCast_zmod_val] at hsum_zmod
  have heq : -z - 1 = (m : ZMod M) := by
    calc -z - 1 = -z - 1 + (z + (m : ZMod M) + 1) := by rw [hsum_zmod, add_zero]
      _ = (m : ZMod M) := by ring
  rw [heq, ZMod.val_natCast_of_lt hm_lt]

private lemma zmod_val_neg_of_pos {M n : ℕ} [NeZero M] (hM : M = 2 * n)
    {z : ZMod M} (hz : 0 < z.val) : (-z).val = 2 * n - z.val := by
  have hz_lt : z.val < 2 * n := hM ▸ ZMod.val_lt z
  set m : ℕ := 2 * n - z.val
  have hm_lt : m < M := by omega
  have hsum_nat : z.val + m = M := by omega
  have hsum_zmod : (z.val : ZMod M) + (m : ZMod M) = 0 := by
    have hcast : ((z.val + m : ℕ) : ZMod M) = (M : ZMod M) := congrArg Nat.cast hsum_nat
    simpa using hcast
  rw [ZMod.natCast_zmod_val] at hsum_zmod
  have heq : -z = (m : ZMod M) := by
    calc -z = -z + (z + (m : ZMod M)) := by rw [hsum_zmod, add_zero]
      _ = (m : ZMod M) := by ring
  rw [heq, ZMod.val_natCast_of_lt hm_lt]

private lemma zmod_val_add_one_of_lt {M n : ℕ} [NeZero M] (hM : M = 2 * n)
    {z : ZMod M} (hz : z.val < n) : (z + 1).val = z.val + 1 := by
  have hlt : z.val + 1 < M := by omega
  have hz_eq : z + 1 = ((z.val + 1 : ℕ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hz_eq, ZMod.val_natCast_of_lt hlt]

private lemma zmod_eq_zero_of_val_eq_zero {M : ℕ} [NeZero M] {z : ZMod M} (hz : z.val = 0) :
    z = 0 := by
  apply ZMod.val_injective
  simpa using hz

private lemma reflSite0_eq_self_of_slice {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) {x : Site4D N}
    (hx : (x 0).val = 0 ∨ (x 0).val = n) : reflSite0 x = x := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [reflSite0, Function.update_self]
    apply ZMod.val_injective
    rcases hx with h0 | hn_eq
    · have hx0 : x 0 = 0 := zmod_eq_zero_of_val_eq_zero h0
      simp [hx0]
    · have hpos : 0 < (x 0).val := by
        by_cases hn0 : n = 0
        · exfalso; exact NeZero.ne (N 0) (by omega)
        · omega
      rw [zmod_val_neg_of_pos hN0 hpos, hn_eq]
      omega
  · simp [reflSite0, hμ]

private lemma link_trichotomy {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) (e : Link4D N) :
    (isSliceLink n e → ¬ isPosHalfLink n e ∧ ¬ isNegHalfLink n e ∧ reflLinkPerm0 e = e) ∧
    (¬ isSliceLink n e → (isPosHalfLink n e ↔ ¬ isNegHalfLink n e)) ∧
    (isNegHalfLink n e ↔ isPosHalfLink n (reflLinkPerm0 e)) := by
  have hv_lt : (e.1 0).val < 2 * n := hN0 ▸ ZMod.val_lt (e.1 0)
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    rcases hs with ⟨hμ, hval⟩
    simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
    unfold isPosHalfLink isNegHalfLink
    simp only [hμ, ↓reduceIte]
    refine ⟨by omega, by omega, ?_⟩
    exact Prod.ext (reflSite0_eq_self_of_slice hN0 hval) rfl
  · intro hns
    by_cases hμ : e.2 = 0
    · unfold isPosHalfLink isNegHalfLink
      simp only [hμ, ↓reduceIte]
      omega
    · have hnot : ¬ ((e.1 0).val = 0 ∨ (e.1 0).val = n) := fun hv ↦ hns ⟨hμ, hv⟩
      unfold isPosHalfLink isNegHalfLink
      simp only [hμ, ↓reduceIte]
      omega
  · by_cases hμ : e.2 = 0
    · simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
      unfold isNegHalfLink isPosHalfLink
      simp only [hμ, ↓reduceIte, Function.update_self]
      rw [zmod_val_neg_sub_one hN0 hn (e.1 0)]
      omega
    · simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
      unfold isNegHalfLink isPosHalfLink
      simp only [hμ, ↓reduceIte, reflSite0, Function.update_self]
      by_cases hv0 : (e.1 0).val = 0
      · have hx0 : e.1 0 = 0 := zmod_eq_zero_of_val_eq_zero hv0
        simp [hx0, hv0]
      · have hpos : 0 < (e.1 0).val := Nat.pos_of_ne_zero hv0
        rw [zmod_val_neg_of_pos hN0 hpos]
        omega

private lemma refl_isPos_of_not_slice_not_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {e : Link4D N}
    (hs : ¬ isSliceLink n e) (hp : ¬ isPosHalfLink n e) :
    isPosHalfLink n (reflLinkPerm0 e) := by
  have ht := link_trichotomy hN0 hn e
  exact ht.2.2.mp (Decidable.byContradiction fun hnn ↦ hp ((ht.2.1 hs).mpr hnn))

/-- Reconstructs `U : Link4D N → G` from `(U₀, U_+, U_-)` on `(SliceLink, PosLink, PosLink)`
    so that `reflLinkConfig0` simply swaps `(U_+, U_-)`. -/
def splitRPConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (P : ({e : Link4D N // isSliceLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G))
    (e : Link4D N) : G :=
  if hs : isSliceLink n e then P.1 ⟨e, hs⟩
  else if hp : isPosHalfLink n e then P.2.1 ⟨e, hp⟩
  else
    if e.2 = 0 then (P.2.2 ⟨reflLinkPerm0 e, refl_isPos_of_not_slice_not_pos hN0 hn hs hp⟩)⁻¹
    else P.2.2 ⟨reflLinkPerm0 e, refl_isPos_of_not_slice_not_pos hN0 hn hs hp⟩

private lemma splitRPConfig_of_slice {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (P : ({e : Link4D N // isSliceLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G))
    {e : Link4D N} (hs : isSliceLink n e) :
    splitRPConfig n hN0 hn P e = P.1 ⟨e, hs⟩ := by
  simp [splitRPConfig, hs]

private lemma splitRPConfig_of_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (P : ({e : Link4D N // isSliceLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G))
    {e : Link4D N} (hp : isPosHalfLink n e) :
    splitRPConfig n hN0 hn P e = P.2.1 ⟨e, hp⟩ := by
  have hs : ¬ isSliceLink n e := fun h ↦ ((link_trichotomy hN0 hn e).1 h).1 hp
  simp [splitRPConfig, hs, hp]

private lemma splitRPConfig_of_not_slice_not_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (P : ({e : Link4D N // isSliceLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G))
    {e : Link4D N} (hs : ¬ isSliceLink n e) (hp : ¬ isPosHalfLink n e)
    (hp_r : isPosHalfLink n (reflLinkPerm0 e)) :
    splitRPConfig n hN0 hn P e =
      if e.2 = 0 then (P.2.2 ⟨reflLinkPerm0 e, hp_r⟩)⁻¹
      else P.2.2 ⟨reflLinkPerm0 e, hp_r⟩ := by
  simp only [splitRPConfig, hs, hp, ↓reduceDIte]

private lemma splitRPConfig_refl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (U₀ : {e : Link4D N // isSliceLink n e} → G)
    (Upos Uneg : {e : Link4D N // isPosHalfLink n e} → G) :
    reflLinkConfig0 (splitRPConfig n hN0 hn (U₀, Upos, Uneg)) =
      splitRPConfig n hN0 hn (U₀, Uneg, Upos) := by
  ext e
  have htri := link_trichotomy hN0 hn e
  by_cases hs : isSliceLink n e
  · obtain ⟨_, _, hfix⟩ := htri.1 hs
    have hμ : e.2 ≠ 0 := hs.1
    simp only [reflLinkConfig0, hμ, ↓reduceIte, hfix, splitRPConfig_of_slice n hN0 hn _ hs]
  · by_cases hp : isPosHalfLink n e
    · have hneg_r : isNegHalfLink n (reflLinkPerm0 e) := by
        rw [(link_trichotomy hN0 hn (reflLinkPerm0 e)).2.2, reflLinkPerm0_invol]
        exact hp
      have htri_r := link_trichotomy hN0 hn (reflLinkPerm0 e)
      have hns_r : ¬ isSliceLink n (reflLinkPerm0 e) :=
        fun hsr ↦ (htri_r.1 hsr).2.1 hneg_r
      have hnp_r : ¬ isPosHalfLink n (reflLinkPerm0 e) :=
        fun hpr ↦ ((htri_r.2.1 hns_r).mp hpr) hneg_r
      have hp_rr : isPosHalfLink n (reflLinkPerm0 (reflLinkPerm0 e)) := by
        simpa using hp
      unfold reflLinkConfig0
      rw [splitRPConfig_of_pos n hN0 hn _ hp,
        splitRPConfig_of_not_slice_not_pos n hN0 hn _ hns_r hnp_r hp_rr]
      have hsub : (⟨reflLinkPerm0 (reflLinkPerm0 e), hp_rr⟩ :
          {x : Link4D N // isPosHalfLink n x}) = ⟨e, hp⟩ :=
        Subtype.ext (reflLinkPerm0_invol e)
      by_cases hμ : e.2 = 0
      · have hμ_r : (reflLinkPerm0 e).2 = 0 := by simp [hμ]
        simp only [hμ, hμ_r, ↓reduceIte, inv_inv, hsub]
      · have hμ_r : (reflLinkPerm0 e).2 ≠ 0 := by simp [hμ]
        simp only [hμ, hμ_r, ↓reduceIte, hsub]
    · have hp_r : isPosHalfLink n (reflLinkPerm0 e) :=
        refl_isPos_of_not_slice_not_pos hN0 hn hs hp
      unfold reflLinkConfig0
      rw [splitRPConfig_of_pos n hN0 hn _ hp_r,
        splitRPConfig_of_not_slice_not_pos n hN0 hn _ hs hp hp_r]

private def unsplitRPConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (n : ℕ) (U : Link4D N → G) :
    ({e : Link4D N // isSliceLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) :=
  (fun e ↦ U e.1, fun e ↦ U e.1, fun e ↦ reflLinkConfig0 U e.1)

private def splitRPHomeomorph {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n) :
    (({e : Link4D N // isSliceLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G) ×
      ({e : Link4D N // isPosHalfLink n e} → G)) ≃ₜ (Link4D N → G) where
  toFun := splitRPConfig n hN0 hn
  invFun := unsplitRPConfig n
  left_inv P := by
    rcases P with ⟨U₀, Upos, Uneg⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨e, hs⟩
      simp [unsplitRPConfig, splitRPConfig_of_slice n hN0 hn _ hs]
    · ext ⟨e, hp⟩
      simp [unsplitRPConfig, splitRPConfig_of_pos n hN0 hn _ hp]
    · ext ⟨e, hp⟩
      change reflLinkConfig0 (splitRPConfig n hN0 hn (U₀, Upos, Uneg)) e = Uneg ⟨e, hp⟩
      rw [splitRPConfig_refl n hN0 hn U₀ Upos Uneg, splitRPConfig_of_pos n hN0 hn _ hp]
  right_inv U := by
    ext e
    by_cases hs : isSliceLink n e
    · simp [unsplitRPConfig, splitRPConfig_of_slice n hN0 hn _ hs]
    · by_cases hp : isPosHalfLink n e
      · simp [unsplitRPConfig, splitRPConfig_of_pos n hN0 hn _ hp]
      · have hp_r := refl_isPos_of_not_slice_not_pos hN0 hn hs hp
        rw [splitRPConfig_of_not_slice_not_pos n hN0 hn _ hs hp hp_r]
        unfold unsplitRPConfig reflLinkConfig0
        dsimp only
        by_cases hμ : e.2 = 0 <;> simp [hμ]
  continuous_toFun := by
    refine continuous_pi fun e ↦ ?_
    by_cases hs : isSliceLink n e
    · have hfn : (fun P ↦ splitRPConfig (G := G) n hN0 hn P e) = fun P ↦ P.1 ⟨e, hs⟩ := by
        ext P; exact splitRPConfig_of_slice n hN0 hn P hs
      rw [hfn]
      exact (continuous_apply (⟨e, hs⟩ : {e : Link4D N // isSliceLink n e})).comp continuous_fst
    · by_cases hp : isPosHalfLink n e
      · have hfn : (fun P ↦ splitRPConfig (G := G) n hN0 hn P e) = fun P ↦ P.2.1 ⟨e, hp⟩ := by
          ext P; exact splitRPConfig_of_pos n hN0 hn P hp
        rw [hfn]
        exact (continuous_apply (⟨e, hp⟩ : {e : Link4D N // isPosHalfLink n e})).comp
          (continuous_fst.comp continuous_snd)
      · have hp_r := refl_isPos_of_not_slice_not_pos hN0 hn hs hp
        by_cases hμ : e.2 = 0
        · have hfn : (fun P ↦ splitRPConfig (G := G) n hN0 hn P e) =
              fun P ↦ (P.2.2 ⟨reflLinkPerm0 e, hp_r⟩)⁻¹ := by
            ext P
            simp only [splitRPConfig_of_not_slice_not_pos n hN0 hn P hs hp hp_r, hμ, ↓reduceIte]
          rw [hfn]
          exact ((continuous_apply (⟨reflLinkPerm0 e, hp_r⟩ :
              {e : Link4D N // isPosHalfLink n e})).comp
            (continuous_snd.comp continuous_snd)).inv
        · have hfn : (fun P ↦ splitRPConfig (G := G) n hN0 hn P e) =
              fun P ↦ P.2.2 ⟨reflLinkPerm0 e, hp_r⟩ := by
            ext P
            simp only [splitRPConfig_of_not_slice_not_pos n hN0 hn P hs hp hp_r, hμ, ↓reduceIte]
          rw [hfn]
          exact (continuous_apply (⟨reflLinkPerm0 e, hp_r⟩ :
              {e : Link4D N // isPosHalfLink n e})).comp
            (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun e ↦ continuous_apply e.1)
      (Continuous.prodMk (continuous_pi fun e ↦ continuous_apply e.1)
        (continuous_pi fun e ↦ ?_))
    by_cases hμ : e.1.2 = 0
    · have hfn : (fun U : Link4D N → G ↦ reflLinkConfig0 U e.1) =
          fun U ↦ (U (reflLinkPerm0 e.1))⁻¹ := by
        ext U; simp only [reflLinkConfig0, hμ, ↓reduceIte]
      rw [hfn]
      exact (continuous_apply (reflLinkPerm0 e.1)).inv
    · have hfn : (fun U : Link4D N → G ↦ reflLinkConfig0 U e.1) =
          fun U ↦ U (reflLinkPerm0 e.1) := by
        ext U; simp only [reflLinkConfig0, hμ, ↓reduceIte]
      rw [hfn]
      exact continuous_apply (reflLinkPerm0 e.1)

private lemma measurePreserving_splitRPConfig
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : ℕ) (hN0 : N 0 = 2 * n) (hn : 0 < n) :
    let μ₀ : Measure ({e : Link4D N // isSliceLink n e} → G) := Measure.pi fun _ ↦ probHaar G
    let μp : Measure ({e : Link4D N // isPosHalfLink n e} → G) := Measure.pi fun _ ↦ probHaar G
    MeasurePreserving (splitRPConfig n hN0 hn) (μ₀.prod (μp.prod μp)) (linkHaar4D G N) := by
  intro μ₀ μp
  have : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have : IsProbabilityMeasure μp := by dsimp [μp]; infer_instance
  have hmeas : Measurable (splitRPConfig (G := G) n hN0 hn) :=
    (splitRPHomeomorph G n hN0 hn).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let s₀ : (e : {e : Link4D N // isSliceLink n e}) → Set G := fun e ↦ s e.1
  let sp : (e : {e : Link4D N // isPosHalfLink n e}) → Set G := fun e ↦ s e.1
  let sn : (e : {e : Link4D N // isPosHalfLink n e}) → Set G := fun e ↦
    if e.1.2 = 0 then Inv.inv ⁻¹' (s (reflLinkPerm0 e.1))
    else s (reflLinkPerm0 e.1)
  have hpre : (splitRPConfig n hN0 hn) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s₀) ×ˢ ((Set.univ.pi sp) ×ˢ (Set.univ.pi sn)) := by
    ext ⟨U₀, Upos, Uneg⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun ⟨e, hse⟩ ↦ ?_, fun ⟨e, hpe⟩ ↦ ?_, fun ⟨e, hpe⟩ ↦ ?_⟩
      · have he := h e
        rwa [splitRPConfig_of_slice n hN0 hn _ hse] at he
      · have he := h e
        rwa [splitRPConfig_of_pos n hN0 hn _ hpe] at he
      · set e' := reflLinkPerm0 e
        have hneg' : isNegHalfLink n e' := by
          rw [(link_trichotomy hN0 hn e').2.2, reflLinkPerm0_invol]
          exact hpe
        have hns' : ¬ isSliceLink n e' :=
          fun hse' ↦ ((link_trichotomy hN0 hn e').1 hse').2.1 hneg'
        have hnp' : ¬ isPosHalfLink n e' :=
          fun hpe' ↦ (((link_trichotomy hN0 hn e').2.1 hns').mp hpe') hneg'
        have hp_rr : isPosHalfLink n (reflLinkPerm0 e') := by
          simpa [e'] using hpe
        have he' := h e'
        rw [splitRPConfig_of_not_slice_not_pos n hN0 hn _ hns' hnp' hp_rr] at he'
        have heq_sub : (⟨reflLinkPerm0 e', hp_rr⟩ :
            {x : Link4D N // isPosHalfLink n x}) = ⟨e, hpe⟩ :=
          Subtype.ext (reflLinkPerm0_invol e)
        rw [heq_sub] at he'
        by_cases hμ : e.2 = 0
        · have hμ' : e'.2 = 0 := by simp [e', hμ]
          simpa [sn, hμ, hμ', e'] using he'
        · have hμ' : e'.2 ≠ 0 := by simp [e', hμ]
          simpa [sn, hμ, hμ', e'] using he'
    · rintro ⟨h0, hp0, hn0⟩ e
      by_cases hse : isSliceLink n e
      · rw [splitRPConfig_of_slice n hN0 hn _ hse]
        exact h0 ⟨e, hse⟩
      · by_cases hpe : isPosHalfLink n e
        · rw [splitRPConfig_of_pos n hN0 hn _ hpe]
          exact hp0 ⟨e, hpe⟩
        · have hp_r := refl_isPos_of_not_slice_not_pos hN0 hn hse hpe
          rw [splitRPConfig_of_not_slice_not_pos n hN0 hn _ hse hpe hp_r]
          have hnr := hn0 ⟨reflLinkPerm0 e, hp_r⟩
          by_cases hμ : e.2 = 0
          · simpa [sn, hμ] using hnr
          · simpa [sn, hμ] using hnr
  rw [hpre, Measure.prod_prod, Measure.prod_prod]
  dsimp only [μ₀, μp]
  rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hsn_prod : (∏ e : {e : Link4D N // isPosHalfLink n e}, probHaar G (sn e)) =
      ∏ e : {e : Link4D N // isNegHalfLink n e}, probHaar G (s e.1) := by
    let eqv : {e : Link4D N // isPosHalfLink n e} ≃ {e : Link4D N // isNegHalfLink n e} := {
      toFun := fun ⟨e, hp⟩ ↦ ⟨reflLinkPerm0 e, by
        rw [(link_trichotomy hN0 hn (reflLinkPerm0 e)).2.2, reflLinkPerm0_invol]; exact hp⟩
      invFun := fun ⟨e, hneg⟩ ↦ ⟨reflLinkPerm0 e, (link_trichotomy hN0 hn e).2.2.mp hneg⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (reflLinkPerm0_invol e)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (reflLinkPerm0_invol e)
    }
    rw [← Equiv.prod_comp eqv (fun e : {e : Link4D N // isNegHalfLink n e} ↦ probHaar G (s e.1))]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases hμ : e.1.2 = 0
    · simp only [sn, hμ, ↓reduceIte, eqv]
      have hinv : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
        ⟨continuous_inv.measurable, probHaar_inv G⟩
      exact hinv.measure_preimage (hs (reflLinkPerm0 e.1)).nullMeasurableSet
    · simp [sn, hμ, eqv]
  rw [hsn_prod]
  have hpart1 : (∏ e : Link4D N, probHaar G (s e)) =
      (∏ e : {e : Link4D N // isSliceLink n e}, probHaar G (s e.1)) *
      (∏ e : {e : Link4D N // ¬ isSliceLink n e}, probHaar G (s e.1)) := by
    rw [← (Equiv.sumCompl (isSliceLink n)).prod_comp (fun e ↦ probHaar G (s e)),
      Fintype.prod_sum_type]
    rfl
  have hpart2 : (∏ e : {e : Link4D N // ¬ isSliceLink n e}, probHaar G (s e.1)) =
      (∏ e : {e : Link4D N // isPosHalfLink n e}, probHaar G (s e.1)) *
      (∏ e : {e : Link4D N // isNegHalfLink n e}, probHaar G (s e.1)) := by
    let pPos : {e : Link4D N // ¬ isSliceLink n e} → Prop := fun a ↦ isPosHalfLink n a.1
    rw [← (Equiv.sumCompl pPos).prod_comp (fun a ↦ probHaar G (s a.1)), Fintype.prod_sum_type]
    congr 1
    · let eqPos : {a : {e : Link4D N // ¬ isSliceLink n e} // pPos a} ≃
          {e : Link4D N // isPosHalfLink n e} := {
        toFun := fun a ↦ ⟨a.1.1, a.2⟩
        invFun := fun b ↦ ⟨⟨b.1, fun hs_e ↦ ((link_trichotomy hN0 hn b.1).1 hs_e).1 b.2⟩, b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
      }
      simp only [Equiv.sumCompl_apply_inl]
      exact eqPos.prod_comp (fun b : {e : Link4D N // isPosHalfLink n e} ↦ probHaar G (s b.1))
    · let eqNeg : {a : {e : Link4D N // ¬ isSliceLink n e} // ¬ pPos a} ≃
          {e : Link4D N // isNegHalfLink n e} := {
        toFun := fun a ↦ ⟨a.1.1,
          Decidable.byContradiction fun hnn ↦
            a.2 (((link_trichotomy hN0 hn a.1.1).2.1 a.1.2).mpr hnn)⟩
        invFun := fun b ↦ ⟨⟨b.1, fun hs_e ↦ ((link_trichotomy hN0 hn b.1).1 hs_e).2.1 b.2⟩,
          fun hp_e ↦ (((link_trichotomy hN0 hn b.1).2.1
            (fun hs_e ↦ ((link_trichotomy hN0 hn b.1).1 hs_e).2.1 b.2)).mp hp_e) b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
      }
      simp only [Equiv.sumCompl_apply_inr]
      exact eqNeg.prod_comp (fun b : {e : Link4D N // isNegHalfLink n e} ↦ probHaar G (s b.1))
  rw [hpart1, hpart2]

/-- Plaquette weight in the positive half `[0, n]`: full weight `1` for timelike plaquettes with
    `x_0 < n` and spatial plaquettes with `0 < x_0 < n`, half weight `1/2` on the reflection
    planes `x_0 = 0` and `x_0 = n`, and `0` in the negative half. -/
def halfPlaqWeight {N : Fin 4 → ℕ} (n : ℕ) (p : Plaquette4D N) : ℝ :=
  if p.2.1.1 = 0 then
    if (p.1 0).val < n then 1 else 0
  else
    if (p.1 0).val = 0 ∨ (p.1 0).val = n then (1 / 2 : ℝ)
    else if (p.1 0).val < n then 1 else 0

/-- Half-torus Wilson action `S_+(U)` supported exclusively on `L_0 ∪ L_+`. -/
def halfAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (n : ℕ) (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ :=
  β * ∑ p : Plaquette4D N, halfPlaqWeight n p * s (plaquetteHolonomy4D U p)

private lemma halfAction4D_indep_neg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) (s : G → ℝ) (β : ℝ)
    {U V : Link4D N → G}
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    halfAction4D n s β U = halfAction4D n s β V := by
  unfold halfAction4D
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  by_cases hw : halfPlaqWeight n (x, ⟨(a, b), hab⟩) = 0
  · simp [hw]
  · congr 1
    by_cases ha : a = 0
    · subst ha
      have hb0 : b ≠ 0 := (ne_of_lt hab).symm
      have hlt_n : (x 0).val < n := by
        by_contra hge
        exact hw (by simp [halfPlaqWeight, hge])
      have h1 : ¬ isNegHalfLink n (x, 0) := by
        unfold isNegHalfLink; simp only [↓reduceIte]; omega
      have h2 : ¬ isNegHalfLink n (shiftSite4D x 0, b) := by
        unfold isNegHalfLink
        simp only [hb0, ↓reduceIte, shiftSite4D, Function.update_self]
        rw [zmod_val_add_one_of_lt hN0 hlt_n]
        omega
      have h3 : ¬ isNegHalfLink n (shiftSite4D x b, 0) := by
        unfold isNegHalfLink
        simp only [↓reduceIte, shiftSite4D, Function.update_of_ne hb0.symm]
        omega
      have h4 : ¬ isNegHalfLink n (x, b) := by
        unfold isNegHalfLink; simp only [hb0, ↓reduceIte]; omega
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
    · have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
      have hle_n : (x 0).val ≤ n := by
        by_contra hgt
        have hne0 : (x 0).val ≠ 0 := by omega
        have hnen : (x 0).val ≠ n := by omega
        have hlt_f : ¬ (x 0).val < n := by omega
        exact hw (by simp [halfPlaqWeight, ha, hne0, hnen, hlt_f])
      have h1 : ¬ isNegHalfLink n (x, a) := by
        unfold isNegHalfLink; simp only [ha, ↓reduceIte]; omega
      have h2 : ¬ isNegHalfLink n (shiftSite4D x a, b) := by
        unfold isNegHalfLink
        simp only [hb0, ↓reduceIte, shiftSite4D, Function.update_of_ne (Ne.symm ha)]
        omega
      have h3 : ¬ isNegHalfLink n (shiftSite4D x b, a) := by
        unfold isNegHalfLink
        simp only [ha, ↓reduceIte, shiftSite4D, Function.update_of_ne hb0.symm]
        omega
      have h4 : ¬ isNegHalfLink n (x, b) := by
        unfold isNegHalfLink; simp only [hb0, ↓reduceIte]; omega
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

private def reflPlaqPerm0 {N : Fin 4 → ℕ} : Plaquette4D N ≃ Plaquette4D N where
  toFun := fun ⟨x, pq⟩ ↦
    if pq.1.1 = 0 then (Function.update x 0 (-x 0 - 1), pq)
    else (reflSite0 x, pq)
  invFun := fun ⟨x, pq⟩ ↦
    if pq.1.1 = 0 then (Function.update x 0 (-x 0 - 1), pq)
    else (reflSite0 x, pq)
  left_inv := fun ⟨x, pq⟩ ↦ by
    by_cases ha : pq.1.1 = 0
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, and_true]
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp only [Function.update_self]; ring
      · simp [hν]
    · simp [ha, reflSite0_involutive]
  right_inv := fun ⟨x, pq⟩ ↦ by
    by_cases ha : pq.1.1 = 0
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, and_true]
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp only [Function.update_self]; ring
      · simp [hν]
    · simp [ha, reflSite0_involutive]

private lemma reflPlaqPerm0_apply {N : Fin 4 → ℕ} (x : Site4D N)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    reflPlaqPerm0 (x, pq) =
      if pq.1.1 = 0 then (Function.update x 0 (-x 0 - 1), pq)
      else (reflSite0 x, pq) := rfl

private lemma wilsonAction4D_eq_add_halfAction4D
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (U : Link4D N → G) :
    wilsonAction4D s β U =
      halfAction4D n s β U + halfAction4D n s β (reflLinkConfig0 U) := by
  unfold wilsonAction4D halfAction4D
  rw [← mul_add]
  congr 1
  have hrefl_sum :
      (∑ p : Plaquette4D N, halfPlaqWeight n p * s (plaquetteHolonomy4D (reflLinkConfig0 U) p)) =
        ∑ p : Plaquette4D N,
          halfPlaqWeight n (reflPlaqPerm0 p) * s (plaquetteHolonomy4D U p) := by
    rw [← Equiv.sum_comp reflPlaqPerm0
      (fun p ↦ halfPlaqWeight n p * s (plaquetteHolonomy4D (reflLinkConfig0 U) p))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
    congr 1
    by_cases ha : a = 0
    · subst ha
      have hb0 : b ≠ 0 := (ne_of_lt hab).symm
      set x : Site4D N := Function.update y 0 (-y 0 - 1)
      have hperm : reflPlaqPerm0 (y, ⟨(0, b), hab⟩) = (x, ⟨(0, b), hab⟩) := by
        simp only [reflPlaqPerm0_apply, ↓reduceIte]; rfl
      rw [hperm]
      have hyx : Function.update x 0 (-x 0 - 1) = y := by
        ext ν
        by_cases hν : ν = 0
        · subst hν; simp only [x, Function.update_self]; ring
        · simp [x, hν]
      have hs1 : reflSite0 (shiftSite4D x 0) = y := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          simp only [reflSite0, shiftSite4D, x, Function.update_self]
          ring
        · simp [reflSite0, shiftSite4D, x, hν]
      have hs2 : Function.update (shiftSite4D x b) 0 (-(shiftSite4D x b 0) - 1) = shiftSite4D y b := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          simp only [shiftSite4D, Function.update_of_ne hb0.symm, Function.update_self, x]
          ring
        · by_cases hνb : ν = b
          · subst hνb
            simp [shiftSite4D, hb0, x]
          · simp [shiftSite4D, hν, hνb, x]
      have hs3 : reflSite0 x = shiftSite4D y 0 := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          simp only [reflSite0, shiftSite4D, x, Function.update_self]
          ring
        · simp [reflSite0, shiftSite4D, x, hν]
      have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (x, ⟨(0, b), hab⟩) =
          (U (y, 0))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(0, b), hab⟩))⁻¹ * (U (y, 0))⁻¹⁻¹ := by
        unfold plaquetteHolonomy4D reflLinkConfig0
        simp only [reflLinkPerm0_apply, hb0, ↓reduceIte, hyx, hs1, hs2, hs3]
        group
      rw [hhol, hs_conj (U (y, 0))⁻¹, hs_inv]
    · have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
      set x : Site4D N := reflSite0 y
      have hperm : reflPlaqPerm0 (y, ⟨(a, b), hab⟩) = (x, ⟨(a, b), hab⟩) := by
        simp only [reflPlaqPerm0_apply, ha, ↓reduceIte]; rfl
      rw [hperm]
      have hsa : reflSite0 (shiftSite4D x a) = shiftSite4D y a := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          simp [reflSite0, shiftSite4D, Ne.symm ha, x]
        · by_cases hνa : ν = a
          · subst hνa; simp [reflSite0, shiftSite4D, hν, x]
          · simp [reflSite0, shiftSite4D, hν, hνa, x]
      have hsb : reflSite0 (shiftSite4D x b) = shiftSite4D y b := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          simp [reflSite0, shiftSite4D, hb0.symm, x]
        · by_cases hνb : ν = b
          · subst hνb; simp [reflSite0, shiftSite4D, hν, x]
          · simp [reflSite0, shiftSite4D, hν, hνb, x]
      have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (x, ⟨(a, b), hab⟩) =
          plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩) := by
        unfold plaquetteHolonomy4D reflLinkConfig0
        simp only [reflLinkPerm0_apply, ha, hb0, ↓reduceIte, hsa, hsb, x, reflSite0_involutive]
      rw [hhol]
  rw [hrefl_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hv_lt : (x 0).val < 2 * n := hN0 ▸ ZMod.val_lt (x 0)
  have hw_sum : halfPlaqWeight n (x, ⟨(a, b), hab⟩) +
      halfPlaqWeight n (reflPlaqPerm0 (x, ⟨(a, b), hab⟩)) = 1 := by
    by_cases ha : a = 0
    · subst ha
      simp only [reflPlaqPerm0_apply, ↓reduceIte]
      simp only [halfPlaqWeight, ↓reduceIte, Function.update_self]
      rw [zmod_val_neg_sub_one hN0 hn (x 0)]
      by_cases hlt : (x 0).val < n
      · have hge : ¬ (2 * n - 1 - (x 0).val < n) := by omega
        simp [hlt, hge]
      · have hlt2 : 2 * n - 1 - (x 0).val < n := by omega
        simp [hlt, hlt2]
    · simp only [reflPlaqPerm0_apply, ha, ↓reduceIte]
      simp only [halfPlaqWeight, ha, ↓reduceIte, reflSite0, Function.update_self]
      by_cases hv0 : (x 0).val = 0
      · have hx0 : x 0 = 0 := zmod_eq_zero_of_val_eq_zero hv0
        simp [hx0, hv0]
        ring
      · have hpos : 0 < (x 0).val := Nat.pos_of_ne_zero hv0
        rw [zmod_val_neg_of_pos hN0 hpos]
        by_cases hvn : (x 0).val = n
        · have h2n : 2 * n - n = n := by omega
          rw [hvn, h2n]
          simp only [or_true, ↓reduceIte]
          norm_num
        · have h2n_ne0 : 2 * n - (x 0).val ≠ 0 := by omega
          have h2n_nen : 2 * n - (x 0).val ≠ n := by omega
          by_cases hlt : (x 0).val < n
          · have hge : ¬ (2 * n - (x 0).val < n) := by omega
            simp [hv0, hvn, h2n_ne0, h2n_nen, hlt, hge]
          · have hlt2 : 2 * n - (x 0).val < n := by omega
            simp [hv0, hvn, h2n_ne0, h2n_nen, hlt, hlt2]
  calc s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩))
      = 1 * s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩)) := (one_mul _).symm
    _ = (halfPlaqWeight n (x, ⟨(a, b), hab⟩) +
          halfPlaqWeight n (reflPlaqPerm0 (x, ⟨(a, b), hab⟩))) *
          s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩)) := by rw [hw_sum]
    _ = _ := add_mul _ _ _

/-- **`W4` LEMMA 1 (`ymExpect4D_site_reflection_positive`):**
    On any periodic 4D lattice torus `Site4D N` with even time period `N 0 = 2 * n` (`0 < n`) and
    any continuous class function `s : G → ℝ` satisfying `s(g u g⁻¹) = s(u)` and `s(u⁻¹) = s(u)`,
    every continuous observable `F : (Link4D N → G) → ℝ` supported on the closed positive time
    half `[0, n]` (independent of negative-half links `isNegHalfLink n`) satisfies Osterwalder–Schrader
    site reflection positivity `0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U)`. -/
theorem ymExpect4D_site_reflection_positive
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → F U = F V) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) := by
  unfold ymExpect4D
  refine div_nonneg ?_ (wilsonPartition4D_pos G hs β N).le
  let SliceT := {e : Link4D N // isSliceLink n e} → G
  let PosT := {e : Link4D N // isPosHalfLink n e} → G
  let μ₀ : Measure SliceT := Measure.pi fun _ ↦ probHaar G
  let μp : Measure PosT := Measure.pi fun _ ↦ probHaar G
  have : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have : IsProbabilityMeasure μp := by dsimp [μp]; infer_instance
  set me := (splitRPHomeomorph G n hN0 hn).toMeasurableEquiv
  have hmp : MeasurePreserving me (μ₀.prod (μp.prod μp)) (linkHaar4D G N) :=
    measurePreserving_splitRPConfig G n hN0 hn
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  obtain ⟨Gpos, hGpos_def, hGpos_cont⟩ :
      ∃ Gpos : SliceT → PosT → ℝ,
        (∀ U₀ Upos, Gpos U₀ Upos =
          Real.exp (halfAction4D n s β (splitRPConfig n hN0 hn (U₀, Upos, fun _ ↦ 1))) *
            F (splitRPConfig n hN0 hn (U₀, Upos, fun _ ↦ 1))) ∧
        Continuous (fun p : SliceT × PosT ↦ Gpos p.1 p.2) := by
    refine ⟨fun U₀ Upos ↦
      Real.exp (halfAction4D n s β (splitRPConfig n hN0 hn (U₀, Upos, fun _ ↦ 1))) *
        F (splitRPConfig n hN0 hn (U₀, Upos, fun _ ↦ 1)),
      fun _ _ ↦ rfl, ?_⟩
    have hsplit_cont : Continuous (fun p : SliceT × PosT ↦
        splitRPConfig n hN0 hn (p.1, p.2, fun _ ↦ (1 : G))) :=
      (splitRPHomeomorph G n hN0 hn).continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hhalf_cont : Continuous (fun U : Link4D N → G ↦ halfAction4D n s β U) := by
      unfold halfAction4D
      refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
      exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
    exact (Real.continuous_exp.comp (hhalf_cont.comp hsplit_cont)).mul (hF.comp hsplit_cont)
  have hfact : ∀ P : SliceT × PosT × PosT,
      wilsonBoltzmann4D s β (me P) * (F (reflLinkConfig0 (me P)) * F (me P)) =
        Gpos P.1 P.2.2 * Gpos P.1 P.2.1 := by
    rintro ⟨U₀, Upos, Uneg⟩
    change wilsonBoltzmann4D s β (splitRPConfig n hN0 hn (U₀, Upos, Uneg)) *
        (F (reflLinkConfig0 (splitRPConfig n hN0 hn (U₀, Upos, Uneg))) *
          F (splitRPConfig n hN0 hn (U₀, Upos, Uneg))) =
      Gpos U₀ Uneg * Gpos U₀ Upos
    rw [splitRPConfig_refl n hN0 hn U₀ Upos Uneg]
    unfold wilsonBoltzmann4D
    rw [wilsonAction4D_eq_add_halfAction4D hN0 hn s hs_conj hs_inv β
      (splitRPConfig n hN0 hn (U₀, Upos, Uneg)),
      splitRPConfig_refl n hN0 hn U₀ Upos Uneg, Real.exp_add]
    have hagree : ∀ (A B : PosT) (e : Link4D N), ¬ isNegHalfLink n e →
        splitRPConfig n hN0 hn (U₀, A, B) e =
          splitRPConfig n hN0 hn (U₀, A, fun _ ↦ 1) e := by
      intro A B e hnn
      by_cases hse : isSliceLink n e
      · rw [splitRPConfig_of_slice n hN0 hn _ hse, splitRPConfig_of_slice n hN0 hn _ hse]
      · have hpe : isPosHalfLink n e := ((link_trichotomy hN0 hn e).2.1 hse).mpr hnn
        rw [splitRPConfig_of_pos n hN0 hn _ hpe, splitRPConfig_of_pos n hN0 hn _ hpe]
    have hh1 := halfAction4D_indep_neg hN0 hn s β (hagree Upos Uneg)
    have hh2 := halfAction4D_indep_neg hN0 hn s β (hagree Uneg Upos)
    have hf1 := hF_supp _ _ (hagree Upos Uneg)
    have hf2 := hF_supp _ _ (hagree Uneg Upos)
    rw [hh1, hh2, hf1, hf2, hGpos_def, hGpos_def]
    ring
  simp_rw [hfact]
  have hint_prod : Integrable (fun P : SliceT × PosT × PosT ↦ Gpos P.1 P.2.2 * Gpos P.1 P.2.1)
      (μ₀.prod (μp.prod μp)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (hGpos_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
      (hGpos_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  rw [MeasureTheory.integral_prod _ hint_prod]
  refine MeasureTheory.integral_nonneg fun U₀ ↦ ?_
  have hint_slice : Integrable (fun Q : PosT × PosT ↦ Gpos U₀ Q.2 * Gpos U₀ Q.1) (μp.prod μp) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (hGpos_cont.comp (continuous_const.prodMk continuous_snd)).mul
      (hGpos_cont.comp (continuous_const.prodMk continuous_fst))
  rw [MeasureTheory.integral_prod _ hint_slice]
  have hinner : ∀ Upos : PosT,
      (∫ Uneg : PosT, Gpos U₀ Uneg * Gpos U₀ Upos ∂μp) =
        (∫ Uneg : PosT, Gpos U₀ Uneg ∂μp) * Gpos U₀ Upos :=
    fun Upos ↦ MeasureTheory.integral_mul_const (Gpos U₀ Upos) (fun Uneg ↦ Gpos U₀ Uneg)
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  exact mul_self_nonneg (∫ Uneg : PosT, Gpos U₀ Uneg ∂μp)

end SiteReflectionPositivity4D

/-! ## Section 4. `W4` Theorem A & Theorem N: Ultrafilter Continuum Bridge & Warm-Rung Necessity -/

/-- **COMPACTNESS ULTRAFILTER LIMIT (`ultrafilter_expectation_cluster_limit`, `W4` Lemma 2):**
    Any pointwise bounded sequence of linear lattice expectations `evLat : ℕ → Obs →ₗ[ℝ] ℝ`
    converges along every non-principal ultrafilter `𝒰 : Ultrafilter ℕ` (`↑𝒰 ≤ atTop`) to a unique
    linear continuum expectation `ev_lim : Obs →ₗ[ℝ] ℝ`. -/
theorem ultrafilter_expectation_cluster_limit {Obs : Type*} [AddCommGroup Obs] [Module ℝ Obs]
    (𝒰 : Ultrafilter ℕ)
    (evLat : ℕ → Obs →ₗ[ℝ] ℝ)
    (hbdd : ∀ a : Obs, ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, |evLat m a| ≤ B) :
    ∃! ev_lim : Obs →ₗ[ℝ] ℝ, ∀ a : Obs,
      Tendsto (fun m : ℕ ↦ evLat m a) (𝒰 : Filter ℕ) (nhds (ev_lim a)) := by
  have hex_pt : ∀ a : Obs, ∃ y : ℝ, Tendsto (fun m : ℕ ↦ evLat m a) (𝒰 : Filter ℕ) (nhds y) := by
    intro a
    obtain ⟨B, _hB, hBa⟩ := hbdd a
    have hmem : (fun m : ℕ ↦ evLat m a) ⁻¹' Set.Icc (-B) B ∈ (𝒰 : Filter ℕ) :=
      Filter.Eventually.of_forall fun m ↦ abs_le.mp (hBa m)
    have hmap_le : Filter.map (fun m : ℕ ↦ evLat m a) (𝒰 : Filter ℕ) ≤ Filter.principal (Set.Icc (-B) B) :=
      Filter.le_principal_iff.mpr hmem
    obtain ⟨y, _hy_mem, hy_lim⟩ :=
      isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (fun m : ℕ ↦ evLat m a))
        (Filter.le_principal_iff.mp hmap_le)
    exact ⟨y, hy_lim⟩
  choose f hf using hex_pt
  let ev_lim : Obs →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun a b ↦ tendsto_nhds_unique (hf (a + b)) (by
      simpa only [map_add] using (hf a).add (hf b))
    map_smul' := fun r a ↦ by
      simp only [RingHom.id_apply, smul_eq_mul]
      exact tendsto_nhds_unique (hf (r • a)) (by
        simpa using Tendsto.const_mul r (hf a))
  }
  refine ⟨ev_lim, hf, fun g hg ↦ ?_⟩
  ext a
  exact tendsto_nhds_unique (hg a) (hf a)

/-- **BLOCKED REPRESENTATION SCHEME (`RepresentationScheme`, `W4` `step19_w4_bridge.md`):**
    Packages a continuum `TimeAxisDatum` with lattice expectations `evLat`, uniform oscillation
    bounds `Ksup`, `InterfaceStateT`, and `InterfaceE1Along l` along a cluster filter `l ≤ atTop`. -/
structure RepresentationScheme (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ) where
  l : Filter ℕ
  hl_neBot : l.NeBot
  hl_atTop : l ≤ atTop
  datum : Aperanton.W4Bridge.TimeAxisDatum
  evLat : ℕ → datum.Obs →ₗ[ℝ] ℝ
  Ksup : datum.Obs → ℕ → ℝ
  state : Aperanton.W4Bridge.InterfaceStateT A a_UV β M datum evLat Ksup
  e1Along : Aperanton.W4Bridge.InterfaceE1Along l a_UV datum evLat Ksup

/-- **`W4` THEOREM A (`RepresentationScheme.continuum_bridge_of_cold_rungs`):**
    Any `RepresentationScheme` along cold rungs `A (β m) (rungN M m) ≤ 1/80` transfers the lattice
    mass gap `(13/80) / (M · a_UV) > 0` to `OSHasMassGap S.datum.toOSData` without requiring full
    `atTop` convergence. -/
theorem RepresentationScheme.continuum_bridge_of_cold_rungs
    {A : ℝ → ℕ → ℝ} {a_UV : ℝ} (ha_UV : 0 < a_UV)
    (hA_nonneg : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N)
    {β : ℕ → ℝ} {M : ℕ} (hM : 0 < M)
    (hcold : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80)
    (S : RepresentationScheme A a_UV β M) :
    Aperanton.W4Bridge.OSHasMassGap S.datum.toOSData ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  have : S.l.NeBot := S.hl_neBot
  exact Aperanton.W4Bridge.TimeAxisDatum.massGap_of_cold_rungs_along S.l S.hl_atTop
    A a_UV ha_UV hA_nonneg β M hM hcold S.datum S.evLat S.Ksup S.state S.e1Along

/-- **`W4` THEOREM N (`warm_rungs_necessary_for_positive_time_variance`):**
    If the rung defect `A (β (u k)) (rungN M (u k))` tends to `0` along any subsequence `u` and
    controls the continuum reflected variance of every positive-time observable `x ∈ 𝔇.Pos`, then
    `𝔇` CANNOT have positive time variance (`¬ HasPositiveTimeVariance 𝔇`), proving the necessity
    of the warm-rung lower bound `c₀ ≤ A (β m) (rungN M m)`. -/
theorem warm_rungs_necessary_for_positive_time_variance
    (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (M : ℕ) (𝔇 : EuclideanDatum)
    (u : ℕ → ℕ)
    (hlim0 : Tendsto (fun k : ℕ ↦ A (β (u k)) (rungN M (u k))) atTop (nhds 0))
    (hdom : ∀ x ∈ 𝔇.Pos, ∃ C_x : ℝ, ∀ k : ℕ,
      𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2 ≤ C_x * A (β (u k)) (rungN M (u k))) :
    ¬ Aperanton.LatticeGaugeModel4D.HasPositiveTimeVariance 𝔇 := by
  rintro ⟨x, hxPos, hvar_pos⟩
  obtain ⟨C_x, hCx⟩ := hdom x hxPos
  have hrhs : Tendsto (fun k : ℕ ↦ C_x * A (β (u k)) (rungN M (u k))) atTop (nhds 0) := by
    simpa using hlim0.const_mul C_x
  have hle0 : 𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Filter.Eventually.of_forall hCx)
  linarith

/-! ## Section 5. `W4` Lemma 3: Single-Link `SU(2)` Boltzmann `sin² t` Floor (`P7`) -/

/-- Unnormalized `SU(2)` Weyl class-angle Boltzmann weight `sin² t · exp(2 x cos t)` on `[0, π]`. -/
def su2ClassWeight (x t : ℝ) : ℝ :=
  (Real.sin t) ^ 2 * Real.exp (2 * x * Real.cos t)

/-- Single-link `SU(2)` Boltzmann partition integral `∫_0^π sin² t · exp(2 x cos t) dt`. -/
def su2ClassNorm (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, su2ClassWeight x t

/-- Single-link `SU(2)` Boltzmann expectation `𝔼_x[sin² t]` on `[0, π]`. -/
def su2BoltzmannSinSqExpect (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.pi, su2ClassWeight x t * (Real.sin t) ^ 2) / su2ClassNorm x

/-- **`W4` LEMMA 3 (`su2_single_link_boltzmann_sin_sq_floor`, `P7`):**
    1. `0 < su2ClassNorm x` for every `x : ℝ`;
    2. Integration by parts on `F(t) = sin³ t cos t exp(2 x cos t)` proves
       `3 · su2ClassNorm x = ∫_0^π su2ClassWeight x t · (4 + 2 x cos t) sin² t dt`;
    3. For every `x ≥ 0`, `3 / (4 + 2 x) ≤ su2BoltzmannSinSqExpect x`, with exact Haar equality
       `su2BoltzmannSinSqExpect 0 = 3 / 4` and rational floor pins `3/4, 1/2, 3/8` at `x = 0, 1, 2`. -/
theorem su2_single_link_boltzmann_sin_sq_floor :
    (∀ x : ℝ, 0 < su2ClassNorm x) ∧
    (∀ x : ℝ, 3 * su2ClassNorm x =
      ∫ t in (0 : ℝ)..Real.pi, su2ClassWeight x t * (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ x → 3 / (4 + 2 * x) ≤ su2BoltzmannSinSqExpect x) ∧
    su2BoltzmannSinSqExpect 0 = 3 / 4 ∧
    (3 : ℚ) / (4 + 2 * 0) = 3 / 4 ∧
    (3 : ℚ) / (4 + 2 * 1) = 1 / 2 ∧
    (3 : ℚ) / (4 + 2 * 2) = 3 / 8 := by
  have hcont_w : ∀ x : ℝ, Continuous (su2ClassWeight x) := fun x ↦
    (Real.continuous_sin.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
  have hpos_norm : ∀ x : ℝ, 0 < su2ClassNorm x := by
    intro x
    unfold su2ClassNorm
    refine intervalIntegral.integral_pos Real.pi_pos (hcont_w x).continuousOn
      (fun t _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    unfold su2ClassWeight
    rw [Real.sin_pi_div_two]
    positivity
  have hibp : ∀ x : ℝ, 3 * su2ClassNorm x =
      ∫ t in (0 : ℝ)..Real.pi,
        su2ClassWeight x t * (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2 := by
    intro x
    let F : ℝ → ℝ := fun t ↦ (Real.sin t) ^ 3 * Real.cos t * Real.exp (2 * x * Real.cos t)
    let f : ℝ → ℝ := fun t ↦
      su2ClassWeight x t * (3 - (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (f t) t := by
      intro t _
      have hd_sin : HasDerivAt (fun s ↦ Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
      have hd_sin3 : HasDerivAt (fun s ↦ (Real.sin s) ^ 3) (3 * (Real.sin t) ^ 2 * Real.cos t) t := by
        rw [show (fun s ↦ (Real.sin s) ^ 3) = (fun s ↦ Real.sin s * Real.sin s * Real.sin s) from
          funext fun s ↦ by ring]
        exact ((hd_sin.mul hd_sin).mul hd_sin).congr_deriv (by simp only [Pi.mul_apply]; ring)
      have hd_cos : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (2 * x * Real.cos s))
          (Real.exp (2 * x * Real.cos t) * (2 * x * (-Real.sin t))) t := by
        have hlin : HasDerivAt (fun s ↦ 2 * x * Real.cos s) (2 * x * (-Real.sin t)) t := by
          simpa using hd_cos.const_mul (2 * x)
        exact hlin.exp
      have hd_prod := (hd_sin3.mul hd_cos).mul hd_exp
      refine hd_prod.congr_deriv ?_
      dsimp [f, su2ClassWeight]
      have hsc : (Real.cos t) ^ 2 = 1 - (Real.sin t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq t]
      calc ((3 * Real.sin t ^ 2 * Real.cos t * Real.cos t + Real.sin t ^ 3 * -Real.sin t) *
              Real.exp (2 * x * Real.cos t) +
            Real.sin t ^ 3 * Real.cos t * (Real.exp (2 * x * Real.cos t) * (2 * x * -Real.sin t)))
          = Real.sin t ^ 2 * Real.exp (2 * x * Real.cos t) *
              (3 * (Real.cos t) ^ 2 - (Real.sin t) ^ 2 - 2 * x * Real.cos t * (Real.sin t) ^ 2) := by ring
        _ = Real.sin t ^ 2 * Real.exp (2 * x * Real.cos t) *
              (3 - (4 + 2 * x * Real.cos t) * Real.sin t ^ 2) := by rw [hsc]; ring
    have hf_cont : Continuous f := by
      refine (hcont_w x).mul (continuous_const.sub ?_)
      exact (continuous_const.add (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.pow 2)
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hf_cont.intervalIntegrable 0 Real.pi)
    have hF0 : F Real.pi - F 0 = 0 := by simp [F]
    rw [hF0] at hint_eq
    have hg1 : IntervalIntegrable (fun t ↦ 3 * su2ClassWeight x t) MeasureTheory.volume 0 Real.pi :=
      ((hcont_w x).const_mul 3).intervalIntegrable 0 Real.pi
    have hg2 : IntervalIntegrable
        (fun t ↦ su2ClassWeight x t * (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2)
        MeasureTheory.volume 0 Real.pi :=
      (((hcont_w x).mul (continuous_const.add (continuous_const.mul Real.continuous_cos))).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    have hsub : (∫ t in (0 : ℝ)..Real.pi, f t) =
        (∫ t in (0 : ℝ)..Real.pi, 3 * su2ClassWeight x t) -
          (∫ t in (0 : ℝ)..Real.pi,
            su2ClassWeight x t * (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2) := by
      rw [← intervalIntegral.integral_sub hg1 hg2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [f]
      ring
    rw [hsub, intervalIntegral.integral_const_mul] at hint_eq
    unfold su2ClassNorm
    linarith
  refine ⟨hpos_norm, hibp, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro x hx
    have hn_pos : 0 < su2ClassNorm x := hpos_norm x
    have hd_pos : 0 < 4 + 2 * x := by linarith
    have hmono :
        (∫ t in (0 : ℝ)..Real.pi,
          su2ClassWeight x t * (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2) ≤
        (∫ t in (0 : ℝ)..Real.pi,
          (4 + 2 * x) * (su2ClassWeight x t * (Real.sin t) ^ 2)) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        ((((hcont_w x).mul (continuous_const.add (continuous_const.mul Real.continuous_cos))).mul
          (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi)
        ((continuous_const.mul ((hcont_w x).mul (Real.continuous_sin.pow 2))).intervalIntegrable 0 Real.pi)
        fun t _ ↦ ?_
      have hw_nn : 0 ≤ su2ClassWeight x t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hs_nn : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
      have hcos : 4 + 2 * x * Real.cos t ≤ 4 + 2 * x := by nlinarith [Real.cos_le_one t]
      calc su2ClassWeight x t * (4 + 2 * x * Real.cos t) * (Real.sin t) ^ 2
          = (4 + 2 * x * Real.cos t) * (su2ClassWeight x t * (Real.sin t) ^ 2) := by ring
        _ ≤ (4 + 2 * x) * (su2ClassWeight x t * (Real.sin t) ^ 2) :=
            mul_le_mul_of_nonneg_right hcos (mul_nonneg hw_nn hs_nn)
    rw [intervalIntegral.integral_const_mul, ← hibp x] at hmono
    unfold su2BoltzmannSinSqExpect
    rw [div_le_div_iff₀ hd_pos hn_pos]
    linarith
  · have h0 := hibp 0
    have hsimp :
        (∫ t in (0 : ℝ)..Real.pi,
          su2ClassWeight 0 t * (4 + 2 * 0 * Real.cos t) * (Real.sin t) ^ 2) =
        4 * (∫ t in (0 : ℝ)..Real.pi, su2ClassWeight 0 t * (Real.sin t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsimp] at h0
    have hn0 : su2ClassNorm 0 ≠ 0 := (hpos_norm 0).ne'
    unfold su2BoltzmannSinSqExpect
    rw [div_eq_iff hn0]
    linarith

/-! ## Section 6. `W7` Theorem LP-B / `W10_009` A.7: Heat-Bath Patch Gap Criterion (`P8`) -/

/-- **`W7` THEOREM LP-B (`heat_bath_patch_gap_criterion`, `W10_009` A.7, `P8`):**
    1. Let `P : Fin n → V →ₗ[ℝ] V` be symmetric idempotents (`P e² = P e`, `⟪P e x, y⟫ = ⟪x, P e y⟫`)
       on any real inner product space `V` with symmetric off-diagonal adjacency `adj : Fin n → Fin n → Bool`
       of degree at most `d_adj`. If every non-adjacent pair commutes (`P e (P e' x) = P e' (P e x)`,
       so `⟪P e x, P e' x⟫ = ‖P e (P e' x)‖² ≥ 0`) and every adjacent pair satisfies the pairwise
       cosine lower bound `2 ⟪P e x, P e' x⟫ ≥ -(1 - Γ) (‖P e x‖² + ‖P e' x‖²)` (`Γ ≤ 1`), then
       `ℒ = ∑ e, P e` satisfies the operator square bound
       `(1 - d_adj * (1 - Γ)) * ⟪x, ℒ x⟫ ≤ ⟪ℒ x, ℒ x⟫`;
    2. At plaquette degree `d_adj = 6`, the threshold is `Γ > 5/6`, whereas frustrated `Z_2` at
       large `β` has `Γ = 1/2` giving `1 - 6 (1 - 1/2) = -2 < 0` (`Z_2` transition refusal), and
       the 1D scalar patch gap `2 - 2 cos(π/(m+2))` equals `2/(m+1)` at `m = 0, 1` (`2` and `1`). -/
theorem heat_bath_patch_gap_criterion :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {n d_adj : ℕ} (P : Fin n → V →ₗ[ℝ] V) (adj : Fin n → Fin n → Bool) (Γ : ℝ),
      Γ ≤ 1 →
      (∀ e x y, ⟪P e x, y⟫ = ⟪x, P e y⟫) →
      (∀ e x, P e (P e x) = P e x) →
      (∀ e, adj e e = false) →
      (∀ e e', adj e e' = adj e' e) →
      (∀ e, (Finset.univ.filter fun e' ↦ adj e e' = true).card ≤ d_adj) →
      (∀ e e', e ≠ e' → adj e e' = false → ∀ x, P e (P e' x) = P e' (P e x)) →
      (∀ e e', adj e e' = true → ∀ x,
        -(1 - Γ) * (‖P e x‖ ^ 2 + ‖P e' x‖ ^ 2) ≤ 2 * ⟪P e x, P e' x⟫) →
      ∀ x : V,
        (1 - (d_adj : ℝ) * (1 - Γ)) * ⟪x, (∑ e : Fin n, P e) x⟫ ≤
          ⟪(∑ e : Fin n, P e) x, (∑ e : Fin n, P e) x⟫) ∧
    ((1 : ℚ) - 6 * (1 - 5 / 6) = 0 ∧
      (1 : ℚ) - 6 * (1 - 1 / 2) = -2 ∧
      2 - 2 * Real.cos (Real.pi / (0 + 2 : ℝ)) = 2 / (0 + 1 : ℝ) ∧
      2 - 2 * Real.cos (Real.pi / (1 + 2 : ℝ)) = 2 / (1 + 1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro V _ _ n d_adj P adj Γ hΓ hsym hidem hirr hadj_sym hdeg hcomm hcos x
    have hdiag_norm : ∀ e : Fin n, ⟪x, P e x⟫ = ‖P e x‖ ^ 2 := fun e ↦ by
      calc ⟪x, P e x⟫ = ⟪x, P e (P e x)⟫ := by rw [hidem e x]
        _ = ⟪P e x, P e x⟫ := (hsym e x (P e x)).symm
        _ = ‖P e x‖ ^ 2 := real_inner_self_eq_norm_sq (P e x)
    have hsum_diag : ⟪x, (∑ e : Fin n, P e) x⟫ = ∑ e : Fin n, ‖P e x‖ ^ 2 := by
      rw [LinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun e _ ↦ hdiag_norm e
    have hnonadj_nn : ∀ e e' : Fin n, adj e e' = false → 0 ≤ ⟪P e x, P e' x⟫ := by
      intro e e' hfalse
      by_cases hee : e = e'
      · subst hee
        rw [real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      · calc (0 : ℝ) ≤ ‖P e (P e' x)‖ ^ 2 := sq_nonneg _
          _ = ⟪P e (P e' x), P e (P e' x)⟫ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪P e' x, P e (P e (P e' x))⟫ := by rw [hsym e (P e' x) (P e (P e' x))]
          _ = ⟪P e' x, P e (P e' x)⟫ := by rw [hidem e (P e' x)]
          _ = ⟪P e' x, P e' (P e x)⟫ := by rw [hcomm e e' hee hfalse x]
          _ = ⟪P e' (P e' x), P e x⟫ := (hsym e' (P e' x) (P e x)).symm
          _ = ⟪P e' x, P e x⟫ := by rw [hidem e' x]
          _ = ⟪P e x, P e' x⟫ := real_inner_comm (P e x) (P e' x)
    have hexpand : ⟪(∑ e : Fin n, P e) x, (∑ e : Fin n, P e) x⟫ =
        (∑ e : Fin n, ‖P e x‖ ^ 2) +
          (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true), ⟪P e x, P e' x⟫) +
          (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ e' ≠ e ∧ adj e e' = false),
            ⟪P e x, P e' x⟫) := by
      rw [LinearMap.sum_apply, sum_inner]
      simp_rw [inner_sum]
      have hrow : ∀ e : Fin n,
          (∑ e' : Fin n, ⟪P e x, P e' x⟫) =
            ‖P e x‖ ^ 2 +
              (∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true), ⟪P e x, P e' x⟫) +
              (∑ e' ∈ Finset.univ.filter (fun e' ↦ e' ≠ e ∧ adj e e' = false), ⟪P e x, P e' x⟫) := by
        intro e
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e' ↦ adj e e' = true)]
        have hnot_split :
            (Finset.univ.filter fun e' : Fin n ↦ ¬ adj e e' = true) =
              insert e (Finset.univ.filter fun e' : Fin n ↦ e' ≠ e ∧ adj e e' = false) := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Bool.not_eq_true]
          by_cases h : e' = e
          · rw [h]; simp [hirr e]
          · simp [h]
        rw [hnot_split, Finset.sum_insert (by simp), real_inner_self_eq_norm_sq]
        ring
      simp_rw [hrow, Finset.sum_add_distrib]
    have hnonadj_sum_nn :
        0 ≤ ∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ e' ≠ e ∧ adj e e' = false),
          ⟪P e x, P e' x⟫ :=
      Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun e' he' ↦
        hnonadj_nn e e' (Finset.mem_filter.mp he').2.2
    have hadj_sum :
        -(d_adj : ℝ) * (1 - Γ) * (∑ e : Fin n, ‖P e x‖ ^ 2) ≤
          ∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true), ⟪P e x, P e' x⟫ := by
      have h2 :
          2 * (-(d_adj : ℝ) * (1 - Γ) * (∑ e : Fin n, ‖P e x‖ ^ 2)) ≤
            ∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
              2 * ⟪P e x, P e' x⟫ := by
        have hpair :
            (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
              -(1 - Γ) * (‖P e x‖ ^ 2 + ‖P e' x‖ ^ 2)) ≤
            (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
              2 * ⟪P e x, P e' x⟫) :=
          Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' he' ↦
            hcos e e' (Finset.mem_filter.mp he').2 x
        have hsym_sum :
            (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true), ‖P e' x‖ ^ 2) =
              ∑ e : Fin n, ((Finset.univ.filter (fun e' ↦ adj e e' = true)).card : ℝ) * ‖P e x‖ ^ 2 := by
          calc (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true), ‖P e' x‖ ^ 2)
              = ∑ e : Fin n, ∑ e' : Fin n, (if adj e e' = true then ‖P e' x‖ ^ 2 else 0) := by
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  rw [Finset.sum_filter]
            _ = ∑ e' : Fin n, ∑ e : Fin n, (if adj e' e = true then ‖P e' x‖ ^ 2 else 0) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun e _ ↦ by
                    rw [hadj_sym e e']
            _ = ∑ e' : Fin n,
                  ((Finset.univ.filter (fun e ↦ adj e' e = true)).card : ℝ) * ‖P e' x‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun e' _ ↦ ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hlhs_eq :
            (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
              -(1 - Γ) * (‖P e x‖ ^ 2 + ‖P e' x‖ ^ 2)) =
            -2 * (1 - Γ) * ∑ e : Fin n,
              ((Finset.univ.filter (fun e' ↦ adj e e' = true)).card : ℝ) * ‖P e x‖ ^ 2 := by
          have hpull1 :
              (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
                -(1 - Γ) * (‖P e x‖ ^ 2 + ‖P e' x‖ ^ 2)) =
              -(1 - Γ) * ∑ e : Fin n,
                ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
                  (‖P e x‖ ^ 2 + ‖P e' x‖ ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
          rw [hpull1]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hsym_sum]
          ring
        have hdeg_le :
            (∑ e : Fin n,
              ((Finset.univ.filter (fun e' ↦ adj e e' = true)).card : ℝ) * ‖P e x‖ ^ 2) ≤
            (d_adj : ℝ) * ∑ e : Fin n, ‖P e x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg e)) (sq_nonneg _)
        have h1mΓ : 0 ≤ 1 - Γ := by linarith
        nlinarith
      have hpull :
          (∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
            2 * ⟪P e x, P e' x⟫) =
          2 * ∑ e : Fin n, ∑ e' ∈ Finset.univ.filter (fun e' ↦ adj e e' = true),
            ⟪P e x, P e' x⟫ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hpull] at h2
      linarith
    rw [hsum_diag, hexpand]
    linarith
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · have hpi2 : (0 + 2 : ℝ) = 2 := by norm_num
      rw [hpi2, Real.cos_pi_div_two]
      norm_num
    · have hpi3 : (1 + 2 : ℝ) = 3 := by norm_num
      rw [hpi3, Real.cos_pi_div_three]
      norm_num

/-! ## Section 7. `KAMPYLE` Stage K1 / K-4: Four-Leg Place-One Reflection & Star-Point Pins (`P11`) -/

/-- Place-one local gamma factor `Γ_1(s) = (1 - s) / s` (`KAMPYLE` §3 `K-4`). -/
def kampyleGamma1 (s : ℚ) : ℚ := (1 - s) / s

/-- Four-leg place-one tree amplitude `A_4^{(1)}(a, b, c) = 1/a + 1/b + 1/c - 1`. -/
def kampyleAmp4Place1 (a b c : ℚ) : ℚ := 1 / a + 1 / b + 1 / c - 1

/-- Local `p`-adic Tate–Gelfand–Graev gamma factor `Γ_p(s) = (1 - p^{s - 1}) / (1 - p^{-s})`
    at integer channel variable `s : ℤ` over `ℚ`. -/
def kampyleGammaP (p : ℚ) (s : ℤ) : ℚ := (1 - p ^ (s - 1)) / (1 - p ^ (-s))

/-- Denef's 4-leg `p`-adic tree sum `p^{-1}[(p - 2) + (p - 1)(1/(p^a - 1) + 1/(p^b - 1) + 1/(p^c - 1))]`. -/
def kampyleTree4P (p : ℚ) (a b c : ℤ) : ℚ :=
  ((p - 2) + (p - 1) * (1 / (p ^ a - 1) + 1 / (p ^ b - 1) + 1 / (p ^ c - 1))) / p

/-- Denef `M̄_{0,6}(𝔽_p)` strata sum (`1 + 25 + 105 + 105` compatible channel trees). -/
def kampyleM06Strata (p : ℤ) : ℤ :=
  (p - 2) * (p - 3) * (p - 4) +
    (15 * (p - 2) * (p - 3) + 10 * (p - 2) ^ 2) +
    105 * (p - 2) + 105

/-- **`KAMPYLE` STAGE K1 / K-4 (`kampyle_four_leg_place_one_reflection`, `P11`):**
    1. Exact Tate reflection `Γ_1(s) Γ_1(1 - s) = 1` (`s ≠ 0, 1`) and `Γ_p(s) Γ_p(1 - s) = 1`;
    2. Exact place-one four-leg factorization `A_4^{(1)}(a, b, c) = (1 - a)(1 - b)(1 - c) / (a b c)`
       whenever `a + b + c = 1` (`a, b, c ≠ 0`);
    3. Exact polynomial identity equating Denef's 4-leg tree sum to the 3-factor Tate gamma product
       whenever `x * y * z = p`;
    4. Exact hand known answers `KA1 = -31/105`, `KA2 = -5/26`, six-leg star-point `KA8 = -1023/25039`,
       `KA9 = -10/81`, and `M̄_{0,6}(𝔽_p)` strata polynomial `p³ + 16 p² + 16 p + 1` (`105, 220, 606`
       at `p = 2, 3, 5`). -/
theorem kampyle_four_leg_place_one_reflection :
    (∀ s : ℚ, s ≠ 0 → s ≠ 1 → kampyleGamma1 s * kampyleGamma1 (1 - s) = 1) ∧
    (∀ (p : ℚ) (s : ℤ), 1 - p ^ (-s) ≠ 0 → 1 - p ^ (s - 1) ≠ 0 →
      kampyleGammaP p s * kampyleGammaP p (1 - s) = 1) ∧
    (∀ a b c : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 1 →
      kampyleAmp4Place1 a b c = (1 - a) * (1 - b) * (1 - c) / (a * b * c)) ∧
    (∀ x y z : ℚ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ 1 → y ≠ 1 → z ≠ 1 →
      let p := x * y * z
      ((p - 2) + (p - 1) * (1 / (x - 1) + 1 / (y - 1) + 1 / (z - 1))) / p =
        ((1 - x / p) / (1 - 1 / x)) * ((1 - y / p) / (1 - 1 / y)) *
          ((1 - z / p) / (1 - 1 / z))) ∧
    kampyleGammaP 2 2 * kampyleGammaP 2 3 * kampyleGammaP 2 (-4) = -31 / 105 ∧
    kampyleTree4P 2 2 3 (-4) = -31 / 105 ∧
    kampyleGammaP 3 2 * kampyleGammaP 3 2 * kampyleGammaP 3 (-3) = -5 / 26 ∧
    (kampyleGammaP 2 2 * kampyleGammaP 2 (-4) * kampyleGammaP 2 3) *
      (kampyleGammaP 2 2 * kampyleGammaP 2 5 * kampyleGammaP 2 (-6)) *
      (kampyleGammaP 2 (-9) * kampyleGammaP 2 3 * kampyleGammaP 2 7) = -1023 / 25039 ∧
    kampyleAmp4Place1 2 (-4) 3 * kampyleAmp4Place1 2 5 (-6) *
      kampyleAmp4Place1 (-9) 3 7 = -10 / 81 ∧
    (∀ p : ℤ, kampyleM06Strata p = p ^ 3 + 16 * p ^ 2 + 16 * p + 1) ∧
    kampyleM06Strata 2 = 105 ∧ kampyleM06Strata 3 = 220 ∧ kampyleM06Strata 5 = 606 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro s hs0 hs1
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    unfold kampyleGamma1
    field_simp [hs0, h1s]
    ring
  · intro p s h1 h2
    unfold kampyleGammaP
    have he1 : (1 - s : ℤ) - 1 = -s := by omega
    have he2 : -(1 - s : ℤ) = s - 1 := by omega
    rw [he1, he2]
    field_simp [h1, h2]
  · intro a b c ha hb hc habc
    unfold kampyleAmp4Place1
    field_simp [ha, hb, hc]
    have hc_eq : c = 1 - a - b := by linarith
    rw [hc_eq]
    ring
  · intro x y z hx hy hz hx1 hy1 hz1
    dsimp only
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have h1x : 1 - 1 / x ≠ 0 := by
      rw [one_sub_div hx]
      exact div_ne_zero hx1' hx
    have h1y : 1 - 1 / y ≠ 0 := by
      rw [one_sub_div hy]
      exact div_ne_zero hy1' hy
    have h1z : 1 - 1 / z ≠ 0 := by
      rw [one_sub_div hz]
      exact div_ne_zero hz1' hz
    have hxyz : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
    field_simp [hx, hy, hz, hx1', hy1', hz1', h1x, h1y, h1z, hxyz]
    ring
  · norm_num [kampyleGammaP]
  · norm_num [kampyleTree4P]
  · norm_num [kampyleGammaP]
  · norm_num [kampyleGammaP]
  · norm_num [kampyleAmp4Place1]
  · intro p
    unfold kampyleM06Strata
    ring

#print axioms coldWithARate_of_exp_cold_side
#print axioms ColdWithARate.toColdUnbounded
#print axioms interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit
#print axioms interfaceRungsOrbit2_of_coldWithARate_and_hot_limit
#print axioms d2_su2_torus_haar_nonvacuity_r2c
#print axioms ymExpect4D_site_reflection_positive
#print axioms ultrafilter_expectation_cluster_limit
#print axioms RepresentationScheme.continuum_bridge_of_cold_rungs
#print axioms warm_rungs_necessary_for_positive_time_variance
#print axioms su2_single_link_boltzmann_sin_sq_floor
#print axioms heat_bath_patch_gap_criterion
#print axioms kampyle_four_leg_place_one_reflection

end

end Aperanton.ContinuumRungBridge4D
