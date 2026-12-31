/-
  TowerStepWilsonMeasure4D: the tower's step on a probability measure, and on the kernel's own
  measure at the block step across one doubling (the page
  DOCS/III-LATTICE-BLOCK-DOBRUSHIN-COLD-WINDOW-4D-PREREGISTRATION.md, section 6; lane A2, a fork
  of seat iii-5e, 2026-11-20).

  W = 0.  Dobrushin 1968/1970; the tower's step is October's `TowerStep.renorm_interaction_le`,
  a statement about a finite spin space, which does not apply to `SU2Group`.  The build is the
  port to `Aperanton.Measure` and its weld to `ymExpect4D` and to the link kernel and the path
  block map of `CovariantSoftBlockStep4D`.

  * TS1 `abs_log_ratio_le_of_cov`: real numbers with `0 < mi ≤ x`, `0 < y`,
    `|z - x y| ≤ y B`, `B / mi ≤ 1/2` have `|log (z / (x y))| ≤ 2 (B / mi)`.
  * TS2 `renorm_interaction_le`, THE PORT: for a `Measure.Weight W` with an interdependence
    matrix of rows at most `α < 1` and range one along `φ`, a bounded factor `gi ≥ mi > 0`
    whose oscillation vanishes above the level `a`, and a `Measure.Weight gj` that reads no
    site of level below `a + R`: `|log (gibbs (gi gj) / (gibbs gi * gibbs gj))| ≤ 2 ε`, with
    `ε = N_j D_i α^R / ((1 - α) mi)`, when `ε ≤ 1/2`.
  * TS3 `rangeOne_oneLinkC_even`: on a box of time extent `2k` the one-link matrix has range
    one along the level `lev k` (the odd extent is DW6 of `OneLinkDobrushinColdWindow4D`).
  * TS4 `abs_log_ymExpect4D_ratio_le_of_cov`: TS1 on `ymExpect4D`, a conditional row.
  * TS5 `abs_log_wilson_ratio_le`, THE TOWER'S STEP ON WILSON'S MEASURE: TS2 at Wilson's weight
    and the one-link matrix, `α = 18 b β`.
  * TS6 `softFactor`, `continuous_softFactor`, `softFactor_bounds`,
    `softFactor_update_of_not_mem`, `softFactor_oscBound`: the factor
    `softLinkKer G s a v (pathBlockConf G U ℓ)` of one coarse link.
  * TS7 `abs_log_softBlock_pair_le`, THE BLOCK STEP AT A PAIR OF COARSE LINKS: on a fine box of
    time extent `2k`, for two coarse links whose fine links are `R` levels apart,
    `|log (E[κi κj] / (E[κi] E[κj]))| ≤ 2 ε` with
    `ε = 4 (exp (2 |a| b) - 1) (18 b β)^R / (1 - 18 b β)`, when `ε ≤ 1/2`.

  WHAT IT IS.  The MARGINAL form of the block step at one pair of coarse links: every other
  coarse link is integrated out.  The form with every other coarse link held fixed is not here,
  and no criterion for the coarse weight is derived.  The rate is the fine one-link rate
  `18 b β`: the step stops where `OneLinkDobrushinColdWindow4D` stops, and it holds for every
  compact group, the circle among them.  A bounded window is not (UNB).  It shortens no open
  statement of the record's 5.1.  (UNB) is not proved.  The four-dimensional continuum gap is
  not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.TowerStep
import Aperanton.OneLinkDobrushinColdWindow4D
import Aperanton.CovariantSoftBlockStep4D

set_option linter.style.header false

open MeasureTheory

namespace Aperanton.TowerStepWilsonMeasure4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.CovariantSoftBlockStep4D

noncomputable section

/-! ## Part 1. TS1 and TS2: the tower's step on a probability measure -/

/-- **TS1.** From a bound of a covariance to a bound of the logarithm of the ratio. -/
theorem abs_log_ratio_le_of_cov {x y z B mi : ℝ} (hmi : 0 < mi) (hx : mi ≤ x) (hy : 0 < y)
    (hcov : |z - x * y| ≤ y * B) (hB : B / mi ≤ 1 / 2) :
    |Real.log (z / (x * y))| ≤ 2 * (B / mi) := by
  have hx0 : 0 < x := lt_of_lt_of_le hmi hx
  have hxy : 0 < x * y := mul_pos hx0 hy
  have hB0 : 0 ≤ B := by
    have h : y * 0 ≤ y * B := by
      rw [mul_zero]
      exact le_trans (abs_nonneg _) hcov
    exact le_of_mul_le_mul_left h hy
  have hid : y * B = B / mi * (mi * y) := by
    have h := div_mul_cancel₀ B hmi.ne'
    calc y * B = y * (B / mi * mi) := by rw [h]
      _ = B / mi * (mi * y) := by ring
  have h1 : |z / (x * y) - 1| ≤ B / mi := by
    have he : z / (x * y) - 1 = (z - x * y) / (x * y) := by
      rw [sub_div, div_self hxy.ne']
    rw [he, abs_div, abs_of_pos hxy, div_le_iff₀ hxy]
    calc |z - x * y| ≤ y * B := hcov
      _ = B / mi * (mi * y) := hid
      _ ≤ B / mi * (x * y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hy.le)
            (div_nonneg hB0 hmi.le)
  have hhalf : 1 / 2 ≤ z / (x * y) := by
    have h := abs_le.mp h1
    linarith [h.1]
  calc |Real.log (z / (x * y))| ≤ 2 * |z / (x * y) - 1| :=
        _root_.TowerStep.abs_log_le_two_abs_sub_one _ hhalf
    _ ≤ 2 * (B / mi) := by linarith

/-- **TS2, THE PORT of `TowerStep.renorm_interaction_le`.** Over a probability measure on the
spins: the logarithm of the ratio of the mean of a product of two positive local factors to the
product of their means is at most `2 ε`, with `ε = N_j D_i α^R / ((1 - α) mi)`, when
`ε ≤ 1/2`. -/
theorem renorm_interaction_le {S : Type*} [Fintype S] [DecidableEq S] {G : Type*}
    [MeasurableSpace G] {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : Measure.Interdep μ W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {gi : (S → G) → ℝ} {K : ℝ} (hgi : Measure.Obs gi K) (di : S → ℝ)
    (hdi : Measure.OscBound gi di) (a R : ℕ) (hd : ∀ t, a < φ t → di t = 0)
    {gj : (S → G) → ℝ} {mg Mg : ℝ} (hgj : Measure.Weight gj mg Mg)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, gj (Function.update ω s x) = gj ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t)
    {mi : ℝ} (hmi : 0 < mi) (hlo : ∀ ω, mi ≤ gi ω)
    (hε : (∑ t, if reads t then (1 : ℝ) else 0) * (∑ t, di t) * α ^ R / (1 - α) / mi ≤
      1 / 2) :
    |Real.log (Measure.gibbs μ W (fun ω ↦ gi ω * gj ω) /
        (Measure.gibbs μ W gi * Measure.gibbs μ W gj))| ≤
      2 * ((∑ t, if reads t then (1 : ℝ) else 0) * (∑ t, di t) * α ^ R / (1 - α) / mi) := by
  have hcov := Measure.cov_le hW C hC hCW α hα0 hα1 hrow φ hφ hgi di hdi a R hd hgj reads
    hfree hreads
  have hx : mi ≤ Measure.gibbs μ W gi := Measure.le_gibbs_of_le hW hgi mi hlo
  have hOj : Measure.Obs gj Mg := ⟨hgj.meas, fun ω ↦ hgj.abs_le ω⟩
  have hy : 0 < Measure.gibbs μ W gj :=
    lt_of_lt_of_le hgj.mpos (Measure.le_gibbs_of_le hW hOj mg hgj.lo)
  exact abs_log_ratio_le_of_cov hmi hx hy hcov hε

/-! ## Part 2. TS3: the level on a box of even time extent -/

/-- Two links of one plaquette, on a box of time extent `2 k`, have levels that differ by at
most one. -/
lemma lev_le_of_common_even {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {k : ℕ} (hN0 : N 0 = 2 * k)
    (hk : 1 ≤ k) {e e' : Link4D N} {p : Plaquette4D N} (he : e ∈ plaqBoundary p)
    (he' : e' ∈ plaqBoundary p) : lev k e' ≤ lev k e + 1 := by
  have h1 := time_of_mem_plaqBoundary he
  have h2 := time_of_mem_plaqBoundary he'
  have hc := val_add_one_cases (n := N 0) (by omega) (p.1 0)
  unfold lev linkTime Nat.dist
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
    rcases hc with hc | ⟨hc, hc'⟩ <;> omega

/-- **TS3.** On a box of time extent `2 k` the one-link matrix has range one along the
level. -/
theorem rangeOne_oneLinkC_even {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {k : ℕ}
    (hN0 : N 0 = 2 * k) (hk : 1 ≤ k) (b β : ℝ) :
    RangeOne (oneLinkC (N := N) b β) (lev k) := by
  intro e e' hlev
  unfold oneLinkC
  split_ifs with h
  · rfl
  · have hzero : commonPlaq e e' = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := lev_le_of_common_even hN0 hk hp.1 hp.2
      omega
    rw [hzero]
    simp

/-! ## Part 3. TS4 and TS5: the tower's step on Wilson's measure -/

/-- A lower bound of a continuous function is a lower bound of its Wilson mean. -/
lemma const_le_ymExpect4D {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {g : (Link4D N → G) → ℝ} (hg : Continuous g) {c : ℝ} (hlo : ∀ U, c ≤ g U) :
    c ≤ ymExpect4D G s β N g := by
  have hc0 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ c) = c :=
    ymExpect4D_const G hs β N c
  have hm0 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ c) ≤ ymExpect4D G s β N g :=
    ymExpect4D_mono G hs β N continuous_const hg hlo
  linarith

/-- **TS4.** A conditional row on `ymExpect4D`: a bound of the covariance of two positive
continuous functions, relative to the mean of the second, bounds the logarithm of the ratio. -/
theorem abs_log_ymExpect4D_ratio_le_of_cov {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {gi gj : (Link4D N → G) → ℝ} (hgi : Continuous gi)
    (hgj : Continuous gj) {mi mj B : ℝ} (hmi : 0 < mi) (hloi : ∀ U, mi ≤ gi U)
    (hmj : 0 < mj) (hloj : ∀ U, mj ≤ gj U)
    (hcov : |ymExpect4D G s β N (fun U ↦ gi U * gj U) -
        ymExpect4D G s β N gi * ymExpect4D G s β N gj| ≤ ymExpect4D G s β N gj * B)
    (hB : B / mi ≤ 1 / 2) :
    |Real.log (ymExpect4D G s β N (fun U ↦ gi U * gj U) /
        (ymExpect4D G s β N gi * ymExpect4D G s β N gj))| ≤ 2 * (B / mi) :=
  abs_log_ratio_le_of_cov hmi (const_le_ymExpect4D hs β hgi hloi)
    (lt_of_lt_of_le hmj (const_le_ymExpect4D hs β hgj hloj)) hcov hB

/-- **TS5, THE TOWER'S STEP ON WILSON'S MEASURE.** On a box with every side at least two, at
`18 b β < 1`, along a level of range one for the one-link matrix: two positive continuous
factors, the first of oscillation `di` vanishing above the level `a`, the second reading no
link of level below `a + R`, have `|log (E[gi gj] / (E[gi] E[gj]))| ≤ 2 ε` with
`ε = N_j D_i (18 b β)^R / ((1 - 18 b β) mi)`, when `ε ≤ 1/2`. -/
theorem abs_log_wilson_ratio_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) {β : ℝ} (hβ : 0 ≤ β)
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (hα : 18 * b * β < 1)
    (φ : Link4D N → ℕ) (hφ : RangeOne (oneLinkC (N := N) b β) φ)
    {gi : (Link4D N → G) → ℝ} (hgi : Continuous gi) {mi Mi : ℝ} (hmi : 0 < mi)
    (hloi : ∀ U, mi ≤ gi U) (hhii : ∀ U, gi U ≤ Mi)
    (di : Link4D N → ℝ) (hdi : Measure.OscBound gi di) (a R : ℕ)
    (hd : ∀ t, a < φ t → di t = 0)
    {gj : (Link4D N → G) → ℝ} (hgj : Continuous gj) {mj Mj : ℝ} (hmj : 0 < mj)
    (hloj : ∀ U, mj ≤ gj U) (hhij : ∀ U, gj U ≤ Mj)
    (reads : Link4D N → Prop) [DecidablePred reads]
    (hfree : ∀ e, ¬ reads e → ∀ ω x, gj (Function.update ω e x) = gj ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t)
    (hε : (∑ t, if reads t then (1 : ℝ) else 0) * (∑ t, di t) * (18 * b * β) ^ R /
        (1 - 18 * b * β) / mi ≤ 1 / 2) :
    |Real.log (ymExpect4D G s β N (fun U ↦ gi U * gj U) /
        (ymExpect4D G s β N gi * ymExpect4D G s β N gj))| ≤
      2 * ((∑ t, if reads t then (1 : ℝ) else 0) * (∑ t, di t) * (18 * b * β) ^ R /
        (1 - 18 * b * β) / mi) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hα0 : 0 ≤ 18 * b * β := by positivity
  have hW := wilson_weight (N := N) hs hb β
  have hOi : Measure.Obs gi Mi :=
    ⟨hgi.measurable, fun U ↦ by
      rw [abs_of_pos (lt_of_lt_of_le hmi (hloi U))]
      exact hhii U⟩
  have hWj : Measure.Weight gj mj Mj := ⟨hgj.measurable, hmj, hloj, hhij⟩
  have h := renorm_interaction_le (μ := probHaar G) hW (oneLinkC b β)
    (fun e e' ↦ oneLinkC_nonneg hb0 hβ e e') (wilson_interdep hs hb hβ) (18 * b * β) hα0 hα
    (fun e ↦ rowsum_oneLinkC_le hN hb0 hβ e) φ hφ hOi di hdi a R hd hWj reads hfree hreads
    hmi hloi hε
  exact h

/-! ## Part 4. TS6: the factor of one coarse link of the soft block step -/

/-- The first fine link of the path of a coarse link. -/
def pathFst {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) : Link4D Nf :=
  (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)

/-- The second fine link of the path of a coarse link. -/
def pathSnd {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) : Link4D Nf :=
  (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)

/-- The two fine links of the path of a coarse link. -/
def pathLinks {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) : Finset (Link4D Nf) :=
  {pathFst ℓ, pathSnd ℓ}

/-- **TS6.** The factor of one coarse link: the link kernel at the path block map. -/
def softFactor {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} (s : G → ℝ)
    (a : ℝ) (v : G) (ℓ : Link4D Nc) (U : Link4D Nf → G) : ℝ :=
  softLinkKer G s a v (pathBlockConf G U ℓ)

/-- The oscillation vector of the factor of one coarse link. -/
def softOsc {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} (s : G → ℝ)
    (b a : ℝ) (ℓ : Link4D Nc) (e : Link4D Nf) : ℝ :=
  if e ∈ pathLinks (Nf := Nf) ℓ then
    (Real.exp (|a| * b) - Real.exp (-(|a| * b))) / softLinkNorm G s a
  else 0

/-- The factor of one coarse link is continuous. -/
lemma continuous_softFactor {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (v : G) (ℓ : Link4D Nc) :
    Continuous (fun U : Link4D Nf → G ↦ softFactor s a v ℓ U) := by
  have h1 : Continuous fun U : Link4D Nf → G ↦ (v, pathBlockConf G U ℓ) :=
    continuous_const.prodMk ((continuous_apply ℓ).comp (continuous_pathBlockConf G))
  have h2 : Continuous ((fun p : G × G ↦ softLinkKer G s a p.1 p.2) ∘
      (fun U : Link4D Nf → G ↦ (v, pathBlockConf G U ℓ))) :=
    (continuous_softLinkKer G hs a).comp h1
  exact h2

/-- The factor of one coarse link lies between `exp (-|a| b) / n` and `exp (|a| b) / n`. -/
lemma softFactor_bounds {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ) (v : G) (ℓ : Link4D Nc)
    (U : Link4D Nf → G) :
    Real.exp (-(|a| * b)) / softLinkNorm G s a ≤ softFactor s a v ℓ U ∧
      softFactor s a v ℓ U ≤ Real.exp (|a| * b) / softLinkNorm G s a := by
  have hn := softLinkNorm_pos G hs a
  have habs : |a * s ((pathBlockConf G U ℓ)⁻¹ * v)| ≤ |a| * b := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg a)
  have h2 := abs_le.mp habs
  change Real.exp (-(|a| * b)) / softLinkNorm G s a ≤
      Real.exp (a * s ((pathBlockConf G U ℓ)⁻¹ * v)) / softLinkNorm G s a ∧
    Real.exp (a * s ((pathBlockConf G U ℓ)⁻¹ * v)) / softLinkNorm G s a ≤
      Real.exp (|a| * b) / softLinkNorm G s a
  exact ⟨(div_le_div_iff_of_pos_right hn).mpr (Real.exp_le_exp.mpr h2.1),
    (div_le_div_iff_of_pos_right hn).mpr (Real.exp_le_exp.mpr h2.2)⟩

/-- The factor of one coarse link does not move with a fine link outside its path. -/
lemma softFactor_update_of_not_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (v : G) (ℓ : Link4D Nc) (U : Link4D Nf → G)
    {e : Link4D Nf} (h : e ∉ pathLinks (Nf := Nf) ℓ) (x : G) :
    softFactor s a v ℓ (Function.update U e x) = softFactor s a v ℓ U := by
  simp only [pathLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have hp : pathBlockConf G (Function.update U e x) ℓ = pathBlockConf G U ℓ := by
    change Function.update U e x (pathFst ℓ) * Function.update U e x (pathSnd ℓ) =
      U (pathFst ℓ) * U (pathSnd ℓ)
    rw [Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]
  unfold softFactor
  rw [hp]

/-- The constant of the oscillation vector is not negative. -/
lemma softOscConst_nonneg {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {b : ℝ} (hb0 : 0 ≤ b) (a : ℝ) :
    0 ≤ (Real.exp (|a| * b) - Real.exp (-(|a| * b))) / softLinkNorm G s a := by
  have h0 : 0 ≤ |a| * b := mul_nonneg (abs_nonneg a) hb0
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (softLinkNorm_pos G hs a).le

/-- The oscillation of the factor of one coarse link. -/
lemma softFactor_oscBound {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ) (v : G) (ℓ : Link4D Nc) :
    Measure.OscBound (fun U : Link4D Nf → G ↦ softFactor s a v ℓ U) (softOsc s b a ℓ) := by
  intro e ω g g'
  change |softFactor s a v ℓ (Function.update ω e g) -
    softFactor s a v ℓ (Function.update ω e g')| ≤ softOsc s b a ℓ e
  unfold softOsc
  by_cases he : e ∈ pathLinks (Nf := Nf) ℓ
  · simp only [he, ↓reduceIte]
    have h1 := softFactor_bounds hs hb a v ℓ (Function.update ω e g)
    have h2 := softFactor_bounds hs hb a v ℓ (Function.update ω e g')
    rw [sub_div, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [softFactor_update_of_not_mem s a v ℓ ω he, softFactor_update_of_not_mem s a v ℓ ω he]
    simp only [he, ↓reduceIte, sub_self, abs_zero, le_refl]

/-- The oscillation vector sums to at most twice its constant. -/
lemma sum_softOsc_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb0 : 0 ≤ b) (a : ℝ)
    (ℓ : Link4D Nc) :
    ∑ e : Link4D Nf, softOsc s b a ℓ e ≤
      2 * ((Real.exp (|a| * b) - Real.exp (-(|a| * b))) / softLinkNorm G s a) := by
  unfold softOsc
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (((pathLinks (Nf := Nf) ℓ).card : ℕ) : ℝ) ≤ 2 := by
    have h : (pathLinks (Nf := Nf) ℓ).card ≤ 2 := by
      unfold pathLinks
      exact Finset.card_le_two
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right h2 (softOscConst_nonneg hs hb0 a)

/-- The path of a coarse link holds at most two fine links. -/
lemma sum_pathLinks_le {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (ℓ : Link4D Nc) :
    (∑ t : Link4D Nf, if t ∈ pathLinks (Nf := Nf) ℓ then (1 : ℝ) else 0) ≤ 2 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : (pathLinks (Nf := Nf) ℓ).card ≤ 2 := by
    unfold pathLinks
    exact Finset.card_le_two
  exact_mod_cast h

/-! ## Part 5. TS7: the block step at a pair of coarse links -/

/-- Real arithmetic of the constant of the block step. -/
private lemma soft_eps_le {Sr Sd Ep Em E2 n P q : ℝ} (hn : 0 < n) (hEm : 0 < Em)
    (hE : (E2 - 1) * Em = Ep - Em) (hSr : Sr ≤ 2) (hSd : Sd ≤ 2 * ((Ep - Em) / n))
    (hSd0 : 0 ≤ Sd) (hP : 0 ≤ P) (hq : 0 < q) :
    Sr * Sd * P / q / (Em / n) ≤ 4 * (E2 - 1) * P / q := by
  have hmi : 0 < Em / n := div_pos hEm hn
  rw [div_le_iff₀ hmi]
  have hrhs : 4 * (E2 - 1) * P / q * (Em / n) = 2 * (2 * ((Ep - Em) / n)) * P / q := by
    rw [← hE]
    ring
  rw [hrhs, div_le_div_iff_of_pos_right hq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hSr hSd hSd0 (by norm_num)) hP

/-- **TS7, THE BLOCK STEP AT A PAIR OF COARSE LINKS.** On a fine box with every side at least
two and time extent `2 k`, at `18 b β < 1`: for the factors of two coarse links whose fine
links are of level at most `a₀` and at least `a₀ + R`, the logarithm of the ratio of the mean
of their product to the product of their means is at most `2 ε`, with
`ε = 4 (exp (2 |a| b) - 1) (18 b β)^R / (1 - 18 b β)`, when `ε ≤ 1/2`. A bounded window is
not (UNB). -/
theorem abs_log_softBlock_pair_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) {β : ℝ} (hβ : 0 ≤ β)
    (hNf : ∀ μ : Fin 4, 2 ≤ Nf μ) {k : ℕ} (hN0 : Nf 0 = 2 * k) (hk : 1 ≤ k)
    (hα : 18 * b * β < 1) (a : ℝ) (ℓi ℓj : Link4D Nc) (vi vj : G) (a₀ R : ℕ)
    (hi : ∀ e ∈ pathLinks (Nf := Nf) ℓi, lev k e ≤ a₀)
    (hj : ∀ e ∈ pathLinks (Nf := Nf) ℓj, a₀ + R ≤ lev k e)
    (hε : 4 * (Real.exp (2 * |a| * b) - 1) * (18 * b * β) ^ R / (1 - 18 * b * β) ≤ 1 / 2) :
    |Real.log (ymExpect4D G s β Nf
          (fun U ↦ softFactor s a vi ℓi U * softFactor s a vj ℓj U) /
        (ymExpect4D G s β Nf (fun U ↦ softFactor s a vi ℓi U) *
          ymExpect4D G s β Nf (fun U ↦ softFactor s a vj ℓj U)))| ≤
      2 * (4 * (Real.exp (2 * |a| * b) - 1) * (18 * b * β) ^ R / (1 - 18 * b * β)) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hα0 : 0 ≤ 18 * b * β := by positivity
  have h1α : 0 < 1 - 18 * b * β := by linarith
  have hn := softLinkNorm_pos G hs a
  have hEm : 0 < Real.exp (-(|a| * b)) := Real.exp_pos _
  have hE : (Real.exp (2 * |a| * b) - 1) * Real.exp (-(|a| * b)) =
      Real.exp (|a| * b) - Real.exp (-(|a| * b)) := by
    have h : Real.exp (2 * |a| * b) * Real.exp (-(|a| * b)) = Real.exp (|a| * b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [sub_mul, h, one_mul]
  have hSr := sum_pathLinks_le (Nf := Nf) ℓj
  have hSd := sum_softOsc_le (Nf := Nf) hs hb0 a ℓi
  have hSd0 : 0 ≤ ∑ e : Link4D Nf, softOsc s b a ℓi e :=
    Finset.sum_nonneg fun e _ ↦ by
      unfold softOsc
      split_ifs
      · exact softOscConst_nonneg hs hb0 a
      · exact le_rfl
  have hX := soft_eps_le hn hEm hE hSr hSd hSd0 (pow_nonneg hα0 R) h1α
  have hd : ∀ t : Link4D Nf, a₀ < lev k t → softOsc s b a ℓi t = 0 := by
    intro t ht
    have hnot : t ∉ pathLinks (Nf := Nf) ℓi := fun hmem ↦ by
      have := hi t hmem
      omega
    unfold softOsc
    simp only [hnot, ↓reduceIte]
  have hfree : ∀ e : Link4D Nf, ¬ e ∈ pathLinks (Nf := Nf) ℓj →
      ∀ ω x, softFactor s a vj ℓj (Function.update ω e x) = softFactor s a vj ℓj ω :=
    fun e he ω x ↦ softFactor_update_of_not_mem s a vj ℓj ω he x
  have hreads : ∀ t : Link4D Nf, lev k t < a₀ + R → ¬ t ∈ pathLinks (Nf := Nf) ℓj :=
    fun t ht hmem ↦ by
      have := hj t hmem
      omega
  have hstep := abs_log_wilson_ratio_le hs hb hβ hNf hα (lev k)
    (rangeOne_oneLinkC_even hN0 hk b β)
    (continuous_softFactor hs a vi ℓi) (div_pos hEm hn)
    (fun U ↦ (softFactor_bounds hs hb a vi ℓi U).1)
    (fun U ↦ (softFactor_bounds hs hb a vi ℓi U).2)
    (softOsc s b a ℓi) (softFactor_oscBound hs hb a vi ℓi) a₀ R hd
    (continuous_softFactor hs a vj ℓj) (div_pos hEm hn)
    (fun U ↦ (softFactor_bounds hs hb a vj ℓj U).1)
    (fun U ↦ (softFactor_bounds hs hb a vj ℓj U).2)
    (fun e ↦ e ∈ pathLinks (Nf := Nf) ℓj) hfree hreads (le_trans hX hε)
  exact le_trans hstep (mul_le_mul_of_nonneg_left hX (by norm_num))

end

end Aperanton.TowerStepWilsonMeasure4D

#print axioms Aperanton.TowerStepWilsonMeasure4D.abs_log_ratio_le_of_cov
#print axioms Aperanton.TowerStepWilsonMeasure4D.renorm_interaction_le
#print axioms Aperanton.TowerStepWilsonMeasure4D.rangeOne_oneLinkC_even
#print axioms Aperanton.TowerStepWilsonMeasure4D.abs_log_ymExpect4D_ratio_le_of_cov
#print axioms Aperanton.TowerStepWilsonMeasure4D.abs_log_wilson_ratio_le
#print axioms Aperanton.TowerStepWilsonMeasure4D.continuous_softFactor
#print axioms Aperanton.TowerStepWilsonMeasure4D.softFactor_bounds
#print axioms Aperanton.TowerStepWilsonMeasure4D.softFactor_update_of_not_mem
#print axioms Aperanton.TowerStepWilsonMeasure4D.softFactor_oscBound
#print axioms Aperanton.TowerStepWilsonMeasure4D.abs_log_softBlock_pair_le
