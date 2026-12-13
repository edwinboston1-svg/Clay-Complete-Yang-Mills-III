import Aperanton.ClayCompleteJaffeWittenTarget4D

/-!
# Asymptotic freedom typed on the theory's own two-point function, and the target that carries it

Proposal P2 of `s4/PROPOSALS_2026-12-03.md` (staked there in section 13.2 before this text).

The clause JW-2 of `ClayCompleteJaffeWittenTarget4D` holds two fields about the approximating
sequence of lattices (`hBeta_log_scaling`, `hBeta_twoLoop_asymptotic`: the two-loop law of the
bare coupling `core.β_lat` in the spacing `core.a_lat`).  This file types the same law on the limit
theory itself.

* `corrBeta4D G L c_AF tp r = c₁ * √(c_AF / (r ^ 8 * tp r))`: the inverse coupling read from a
  radial two-point function `tp` at the distance `r` (`c₁ = oneLoopBetaSlope4D G L`).
* `CorrTwoLoopAsymptotic4D G L c_AF Λ tp`: `corrBeta − c₁ log (1/(Λ r)) − c₁ κ log log (1/(Λ r))`
  tends to `0` as `r ↓ 0` (`κ = twoLoopRatio4D G L = 51 / 121`).

## Rows

* `CAF1` `twoLoop_scale_unique`: for any filter, any sequence `a → 0` through positive values and
  any function `B`, two scales `Λ`, `Λ'` for which `B − c log (1/(Λ a)) − c κ log log (1/(Λ a))`
  tends to `0` are equal (`c ≠ 0`).
* `CAF2` `corrBeta_div_log_tendsto_slope`: from the leading law `r⁸ log²(1/r) tp → c_AF > 0`
  alone, `corrBeta / log (1/r) → c₁`.  The one-loop field retyped on the correlator is a theorem.
* `CAF3` `corrTwoLoop_scale_unique`, `corrTwoLoop_double_scale_refused`: the scale of the two-loop
  law of a two-point function is unique; twice the scale is refused.
* `CAF4` `corrTwoLoopAsymptotic_twoLoopModel`: the explicit function
  `c_AF / (r⁸ (x + κ log x)²)`, `x = log (1/(Λ r))`, meets the law at the scale `Λ`;
  `not_corrTwoLoopAsymptotic_oneLoopModel`: the one-loop model `c_AF / (r⁸ x²)` meets it at no
  scale.
* `CAF5` `CorrelatorAsymptoticFreedomClause4D`, `ShortDistanceWilsonOPEClauseAt4D`,
  `ClayCompleteCorrelatorYangMills4D`: the clause, the operator-product clause typed on the constant
  `c_AF` (all it reads of JW-2), and the target.
* `CAF6` `clayCompleteCorrelator_of_latticeTyped`: a term of `ClayCompleteYangMills4D G L` together
  with the two-loop law of its own two-point function gives a term of the correlator-typed target.
* `CAF7` `clayCompleteCorrelator_gap_and_scale`: in the correlator-typed target the gap `Δ` and
  the scale `Λ_YM` are positive numbers of one theory, the scale is unique, and `corrBeta / log`
  has the one-loop slope.

## Hypotheses taken, by name

`CAF6` takes the two-loop law of the two-point function (`hcorr`) and a term of the lattice-typed
target.  No row of this file constructs a term of either target, and none concerns a cold box.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

noncomputable section

namespace Aperanton.CorrelatorAsymptoticFreedomTarget4D

open Filter Topology MeasureTheory Matrix BigOperators
open scoped InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.BalabanUVMultiscale
open Aperanton.VerticalCurvatureConstruct
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BalabanSeamCancellation4D
open Aperanton.TraceRung
open Aperanton.UVSymanzikConeFlow4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.TraceAmplitude
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SymanzikImprovedPropagator4D
open Aperanton.PuncturedBrillouinSOS4D
open Aperanton.ConstructiveCrossoverAndTreeRG4D
open Aperanton.CliffordOverlapIndex4D
open Aperanton.ThetaVacuumAndPredictiveGlueballs
open Aperanton.Chromodynamics
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.TemperedDistributionConeBridge4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DekastylonClaySynthesis
open Aperanton.ClaySpecVacuumUnique4D
open Aperanton.ClaySpecMeanCluster4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

/-! ## Section 1. The scale of a two-loop law is unique (`CAF1`) -/

section TwoLoopScale

variable {ι : Type*} {l : Filter ι}

/-- `log (1 / (Λ * a))` tends to infinity when `a` tends to `0` through positive values. -/
lemma tendsto_log_inv_scale {a : ι → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (ha_pos : ∀ᶠ i in l, 0 < a i) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i ↦ Real.log (1 / (Λ * a i))) l atTop := by
  have hprod0 : Tendsto (fun i ↦ Λ * a i) l (𝓝 (Λ * 0)) := tendsto_const_nhds.mul ha
  rw [mul_zero] at hprod0
  have hprod_gt : Tendsto (fun i ↦ Λ * a i) l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hprod0, ha_pos.mono fun i hi ↦ mul_pos hΛ hi⟩
  have hinv : Tendsto (fun i ↦ (Λ * a i)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp hprod_gt
  have hcomp : Tendsto (fun i ↦ Real.log ((Λ * a i)⁻¹)) l atTop :=
    Real.tendsto_log_atTop.comp hinv
  exact hcomp.congr fun i ↦ by simp only [one_div]

/-- Two functions that tend to infinity and differ by a constant, each carrying the two-loop law
    of one function `B` with one slope: the constant is `0`. -/
lemma shift_eq_zero_of_twoLoop [l.NeBot] {L₁ L₂ B : ι → ℝ} {c κ D : ℝ} (hc : c ≠ 0)
    (h1 : Tendsto L₁ l atTop) (h2 : Tendsto L₂ l atTop)
    (hd : ∀ᶠ i in l, L₁ i = L₂ i + D)
    (h : Tendsto (fun i ↦ B i - c * L₁ i - c * κ * Real.log (L₁ i)) l (𝓝 0))
    (h' : Tendsto (fun i ↦ B i - c * L₂ i - c * κ * Real.log (L₂ i)) l (𝓝 0)) :
    D = 0 := by
  have hll : Tendsto (fun i ↦ Real.log (L₁ i) - Real.log (L₂ i)) l (𝓝 0) := by
    have hinv2 : Tendsto (fun i ↦ (L₂ i)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp h2
    have harg : Tendsto (fun i ↦ 1 + D * (L₂ i)⁻¹) l (𝓝 (1 + D * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv2)
    rw [mul_zero, add_zero] at harg
    have hlog : Tendsto Real.log (𝓝 1) (𝓝 0) := by
      have hc' := (Real.continuousAt_log one_ne_zero).tendsto
      rw [Real.log_one] at hc'
      exact hc'
    refine (hlog.comp harg).congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0, h2.eventually_gt_atTop 0, hd] with i hm1 hm2 hdi
    change Real.log (1 + D * (L₂ i)⁻¹) = Real.log (L₁ i) - Real.log (L₂ i)
    rw [← Real.log_div hm1.ne' hm2.ne', hdi]
    congr 1
    have hm2_ne : L₂ i ≠ 0 := hm2.ne'
    field_simp
  have hsub_zero : Tendsto (fun i ↦ (B i - c * L₂ i - c * κ * Real.log (L₂ i)) -
      (B i - c * L₁ i - c * κ * Real.log (L₁ i))) l (𝓝 (0 - 0)) := h'.sub h
  rw [sub_zero] at hsub_zero
  have hsub_lim : Tendsto (fun i ↦ (B i - c * L₂ i - c * κ * Real.log (L₂ i)) -
      (B i - c * L₁ i - c * κ * Real.log (L₁ i))) l (𝓝 (c * D)) := by
    have hrhs : Tendsto (fun i ↦ c * D + (c * κ) * (Real.log (L₁ i) - Real.log (L₂ i))) l
        (𝓝 (c * D + (c * κ) * 0)) := tendsto_const_nhds.add (tendsto_const_nhds.mul hll)
    rw [mul_zero, add_zero] at hrhs
    refine hrhs.congr' ?_
    filter_upwards [hd] with i hdi
    rw [hdi]
    ring
  have hcD : c * D = 0 := tendsto_nhds_unique hsub_lim hsub_zero
  exact (mul_eq_zero.mp hcD).resolve_left hc

/-- **`CAF1`.** Two scales that carry the two-loop law of one function along one sequence of
    positive numbers tending to `0` are equal. -/
theorem twoLoop_scale_unique [l.NeBot] {a B : ι → ℝ} {c κ Λ Λ' : ℝ} (hc : c ≠ 0)
    (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (ha_pos : ∀ᶠ i in l, 0 < a i) (ha : Tendsto a l (𝓝 0))
    (h : Tendsto (fun i ↦ B i - c * Real.log (1 / (Λ * a i)) -
      c * κ * Real.log (Real.log (1 / (Λ * a i)))) l (𝓝 0))
    (h' : Tendsto (fun i ↦ B i - c * Real.log (1 / (Λ' * a i)) -
      c * κ * Real.log (Real.log (1 / (Λ' * a i)))) l (𝓝 0)) :
    Λ' = Λ := by
  have hd : ∀ᶠ i in l, Real.log (1 / (Λ * a i)) =
      Real.log (1 / (Λ' * a i)) + Real.log (Λ' / Λ) := by
    filter_upwards [ha_pos] with i hi
    have hu2 : 0 < 1 / (Λ' * a i) := one_div_pos.mpr (mul_pos hΛ' hi)
    rw [← Real.log_mul hu2.ne' (div_pos hΛ' hΛ).ne']
    congr 1
    have hai := hi.ne'
    have h1 := hΛ.ne'
    have h2 := hΛ'.ne'
    field_simp
  have hD : Real.log (Λ' / Λ) = 0 :=
    shift_eq_zero_of_twoLoop hc (tendsto_log_inv_scale hΛ ha_pos ha)
      (tendsto_log_inv_scale hΛ' ha_pos ha) hd h h'
  have hexp := congrArg Real.exp hD
  rw [Real.exp_log (div_pos hΛ' hΛ), Real.exp_zero] at hexp
  calc Λ' = (Λ' / Λ) * Λ := (div_mul_cancel₀ Λ' hΛ.ne').symm
    _ = 1 * Λ := by rw [hexp]
    _ = Λ := one_mul _

end TwoLoopScale

/-! ## Section 2. The coupling read from a two-point function (`CAF2`, `CAF3`, `CAF4`) -/

section CorrelatorCoupling

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- The universal two-loop ratio `b₁ / (2 b₀²)` of the group. -/
def twoLoopRatio4D : ℝ :=
  Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
    (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)

theorem twoLoopRatio4D_eq : twoLoopRatio4D G L = 51 / 121 :=
  twoLoop_exponent_ymBeta L.quotientDatum.root L.quotientDatum.hvalid

theorem oneLoopBetaSlope4D_pos : 0 < oneLoopBetaSlope4D G L :=
  div_pos (connectedLieAsymptoticFreedom_pos G L).2.2.1 (Real.log_pos (by norm_num))

/-- **The inverse coupling read from a radial two-point function at the distance `r`.** -/
def corrBeta4D (c_AF : ℝ) (tp : ℝ → ℝ) (r : ℝ) : ℝ :=
  oneLoopBetaSlope4D G L * Real.sqrt (c_AF / (r ^ 8 * tp r))

/-- **The two-loop short-distance law of a radial two-point function, with its scale `Λ`.** -/
def CorrTwoLoopAsymptotic4D (c_AF Λ : ℝ) (tp : ℝ → ℝ) : Prop :=
  Tendsto
    (fun r : ℝ ↦
      corrBeta4D G L c_AF tp r -
        oneLoopBetaSlope4D G L * Real.log (1 / (Λ * r)) -
        oneLoopBetaSlope4D G L * twoLoopRatio4D G L * Real.log (Real.log (1 / (Λ * r))))
    (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)

lemma eventually_pos_lt_one :
    ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < r ∧ r < 1 := by
  have h1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, h1] with r hr0 hr1
  exact ⟨hr0, hr1⟩

lemma tendsto_log_inv_scale_nhdsGT {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ * r))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  tendsto_log_inv_scale hΛ (a := fun r : ℝ ↦ r) self_mem_nhdsWithin
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

/-- **`CAF2`.** The leading law alone gives the one-loop slope of the correlator coupling. -/
theorem corrBeta_div_log_tendsto_slope {c_AF : ℝ} (hc : 0 < c_AF) {tp : ℝ → ℝ}
    (haf : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)) :
    Tendsto (fun r : ℝ ↦ corrBeta4D G L c_AF tp r / Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (oneLoopBetaSlope4D G L)) := by
  have hq : Tendsto
      (fun r : ℝ ↦ Real.sqrt (c_AF / (r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.sqrt (c_AF / c_AF))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.div haf hc.ne')
  rw [div_self hc.ne', Real.sqrt_one] at hq
  have hmul : Tendsto
      (fun r : ℝ ↦ oneLoopBetaSlope4D G L *
        Real.sqrt (c_AF / (r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (oneLoopBetaSlope4D G L * 1)) :=
    tendsto_const_nhds.mul hq
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_pos_lt_one] with r hr
  have hℓ : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr.1 hr.2)
  have hℓ2 : (Real.log (1 / r)) ^ 2 ≠ 0 := pow_ne_zero 2 hℓ.ne'
  have hy : c_AF / (r ^ 8 * tp r) =
      (Real.log (1 / r)) ^ 2 * (c_AF / (r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r)) := by
    have hden : r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r =
        (Real.log (1 / r)) ^ 2 * (r ^ 8 * tp r) := by ring
    rw [hden, ← mul_div_assoc, mul_div_mul_left _ _ hℓ2]
  change oneLoopBetaSlope4D G L *
      Real.sqrt (c_AF / (r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r)) =
    oneLoopBetaSlope4D G L * Real.sqrt (c_AF / (r ^ 8 * tp r)) / Real.log (1 / r)
  rw [hy, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hℓ.le, eq_div_iff hℓ.ne']
  ring

/-- **`CAF3`.** The scale of the two-loop law of a two-point function is unique. -/
theorem corrTwoLoop_scale_unique {c_AF Λ Λ' : ℝ} {tp : ℝ → ℝ} (hΛ : 0 < Λ) (hΛ' : 0 < Λ')
    (h : CorrTwoLoopAsymptotic4D G L c_AF Λ tp)
    (h' : CorrTwoLoopAsymptotic4D G L c_AF Λ' tp) : Λ' = Λ :=
  twoLoop_scale_unique (l := nhdsWithin (0 : ℝ) (Set.Ioi 0)) (a := fun r : ℝ ↦ r)
    (B := corrBeta4D G L c_AF tp)
    (oneLoopBetaSlope4D_pos G L).ne' hΛ hΛ' self_mem_nhdsWithin
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) h h'

/-- **`CAF3`.** Twice the scale is refused. -/
theorem corrTwoLoop_double_scale_refused {c_AF Λ : ℝ} {tp : ℝ → ℝ} (hΛ : 0 < Λ)
    (h : CorrTwoLoopAsymptotic4D G L c_AF Λ tp) :
    ¬ CorrTwoLoopAsymptotic4D G L c_AF (2 * Λ) tp := fun h2 ↦ by
  have heq := corrTwoLoop_scale_unique G L hΛ (mul_pos (by norm_num) hΛ) h h2
  linarith

/-- The explicit two-loop model of a radial two-point function. -/
def twoLoopModelRadial (c_AF κ Λ : ℝ) (r : ℝ) : ℝ :=
  c_AF / (r ^ 8 * (Real.log (1 / (Λ * r)) + κ * Real.log (Real.log (1 / (Λ * r)))) ^ 2)

/-- The one-loop model of a radial two-point function. -/
def oneLoopModelRadial (c_AF Λ : ℝ) (r : ℝ) : ℝ :=
  c_AF / (r ^ 8 * (Real.log (1 / (Λ * r))) ^ 2)

/-- **`CAF4`, the clause can be met.** The two-loop model meets the law at its own scale. -/
theorem corrTwoLoopAsymptotic_twoLoopModel {c_AF Λ : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ) :
    CorrTwoLoopAsymptotic4D G L c_AF Λ (twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ) := by
  unfold CorrTwoLoopAsymptotic4D
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_log_inv_scale_nhdsGT hΛ).eventually_gt_atTop 1] with r hr hx
  have hr0 : (0 : ℝ) < r := hr
  replace hx : 1 < Real.log (1 / (Λ * r)) := hx
  have hκ : twoLoopRatio4D G L = 51 / 121 := twoLoopRatio4D_eq G L
  change (0 : ℝ) = corrBeta4D G L c_AF (twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ) r -
      oneLoopBetaSlope4D G L * Real.log (1 / (Λ * r)) -
      oneLoopBetaSlope4D G L * twoLoopRatio4D G L * Real.log (Real.log (1 / (Λ * r)))
  unfold corrBeta4D twoLoopModelRadial
  rw [hκ]
  generalize Real.log (1 / (Λ * r)) = x at hx ⊢
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hy : 0 < x + 51 / 121 * Real.log x :=
    add_pos (by linarith) (mul_pos (by norm_num) hlogx)
  have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0.ne'
  have hy2 : (x + 51 / 121 * Real.log x) ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  have hc0 : c_AF ≠ 0 := hc.ne'
  have hy0 : x + 51 / 121 * Real.log x ≠ 0 := hy.ne'
  have hval : c_AF / (r ^ 8 * (c_AF / (r ^ 8 * (x + 51 / 121 * Real.log x) ^ 2))) =
      (x + 51 / 121 * Real.log x) ^ 2 := by
    field_simp
  rw [hval, Real.sqrt_sq hy.le]
  ring

/-- **`CAF4`, the clause sees the two-loop term.** The one-loop model meets the law at no scale. -/
theorem not_corrTwoLoopAsymptotic_oneLoopModel {c_AF Λ Λ' : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ)
    (hΛ' : 0 < Λ') :
    ¬ CorrTwoLoopAsymptotic4D G L c_AF Λ' (oneLoopModelRadial c_AF Λ) := by
  intro h
  unfold CorrTwoLoopAsymptotic4D at h
  have hc₁ : 0 < oneLoopBetaSlope4D G L := oneLoopBetaSlope4D_pos G L
  have hκ : twoLoopRatio4D G L = 51 / 121 := twoLoopRatio4D_eq G L
  have hx' : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ' * r))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale_nhdsGT hΛ'
  have hx : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ * r))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale_nhdsGT hΛ
  -- the expression equals `c₁ log (Λ' / Λ) − c₁ κ log (log (1/(Λ' r)))` near `0`
  have heq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      corrBeta4D G L c_AF (oneLoopModelRadial c_AF Λ) r -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ' * r)) -
          oneLoopBetaSlope4D G L * twoLoopRatio4D G L * Real.log (Real.log (1 / (Λ' * r))) =
        oneLoopBetaSlope4D G L * Real.log (Λ' / Λ) -
          oneLoopBetaSlope4D G L * (51 / 121) * Real.log (Real.log (1 / (Λ' * r))) := by
    filter_upwards [self_mem_nhdsWithin, hx.eventually_gt_atTop 0] with r hr hxr
    have hr0 : (0 : ℝ) < r := hr
    have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0.ne'
    have hc0 : c_AF ≠ 0 := hc.ne'
    replace hxr : 0 < Real.log (1 / (Λ * r)) := hxr
    have hx0 : Real.log (1 / (Λ * r)) ≠ 0 := hxr.ne'
    have hval : c_AF / (r ^ 8 * oneLoopModelRadial c_AF Λ r) = (Real.log (1 / (Λ * r))) ^ 2 := by
      unfold oneLoopModelRadial
      field_simp
    have hlog : Real.log (1 / (Λ * r)) = Real.log (1 / (Λ' * r)) + Real.log (Λ' / Λ) := by
      have hu2 : 0 < 1 / (Λ' * r) := one_div_pos.mpr (mul_pos hΛ' hr0)
      rw [← Real.log_mul hu2.ne' (div_pos hΛ' hΛ).ne']
      congr 1
      have h1 := hΛ.ne'
      have h2 := hΛ'.ne'
      have h3 := hr0.ne'
      field_simp
    unfold corrBeta4D
    rw [hval, Real.sqrt_sq hxr.le, hκ, hlog]
    ring
  have hlim : Tendsto (fun r : ℝ ↦ oneLoopBetaSlope4D G L * Real.log (Λ' / Λ) -
      oneLoopBetaSlope4D G L * (51 / 121) * Real.log (Real.log (1 / (Λ' * r))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := h.congr' heq
  -- so `log (log (1/(Λ' r)))` converges, while it tends to infinity
  have hk : oneLoopBetaSlope4D G L * (51 / 121) ≠ 0 := (mul_pos hc₁ (by norm_num)).ne'
  have hll : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ' * r))))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((oneLoopBetaSlope4D G L * Real.log (Λ' / Λ) - 0) /
        (oneLoopBetaSlope4D G L * (51 / 121)))) := by
    have hsub := (tendsto_const_nhds
      (x := oneLoopBetaSlope4D G L * Real.log (Λ' / Λ))).sub hlim
    have hdiv := hsub.div_const (oneLoopBetaSlope4D G L * (51 / 121))
    refine hdiv.congr fun r ↦ ?_
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hk]
  have htop : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ' * r))))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := Real.tendsto_log_atTop.comp hx'
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hll

end CorrelatorCoupling

/-! ## Section 3. The clause, the operator-product clause on the constant, the target (`CAF5`) -/

/-- **Clause JW-2 typed on the theory's own two-point function
    (`CorrelatorAsymptoticFreedomClause4D`).**  The fields of
    `ShortDistanceAsymptoticFreedomClause4D` that speak of the limit theory, word for word, and in
    place of the two fields on the lattice schedule the two-loop law of the correlator coupling,
    which fixes the scale `Λ_YM` of the theory. -/
structure CorrelatorAsymptoticFreedomClause4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L) where
  Λ_YM : ℝ
  hΛ_YM_pos : 0 < Λ_YM
  c_AF : ℝ
  hc_AF_pos : 0 < c_AF
  vac1 : ℂ
  hSchwinger1_const : ∀ f : OffDiagSchwartzSubmodule 1,
    core.schwinger 1 f = vac1 * (∫ x : SpacetimeN 1, f.1 x)
  twoPointRadial : ℝ → ℝ
  hTwoPointRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0)
  hTwoPoint_conn_schwinger_rep : ∀ F : OffDiagSchwartzSubmodule 2,
    core.schwinger 2 F - vac1 ^ 2 * (∫ x : SpacetimeN 2, F.1 x) =
      ∫ x : SpacetimeN 2, F.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ)
  hShortDistance_af_limit :
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)
  hCorrBeta_twoLoop_asymptotic : CorrTwoLoopAsymptotic4D G L c_AF Λ_YM twoPointRadial

/-- The lattice-typed clause together with the two-loop law of its own two-point function gives
    the correlator-typed clause.  The two fields on the lattice schedule are not used. -/
def CorrelatorAsymptoticFreedomClause4D.ofLatticeTyped
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw2 : ShortDistanceAsymptoticFreedomClause4D G L core) {Λ : ℝ} (hΛ : 0 < Λ)
    (hcorr : CorrTwoLoopAsymptotic4D G L jw2.c_AF Λ jw2.twoPointRadial) :
    CorrelatorAsymptoticFreedomClause4D G L core where
  Λ_YM := Λ
  hΛ_YM_pos := hΛ
  c_AF := jw2.c_AF
  hc_AF_pos := jw2.hc_AF_pos
  vac1 := jw2.vac1
  hSchwinger1_const := jw2.hSchwinger1_const
  twoPointRadial := jw2.twoPointRadial
  hTwoPointRadial_cont := jw2.hTwoPointRadial_cont
  hTwoPoint_conn_schwinger_rep := jw2.hTwoPoint_conn_schwinger_rep
  hShortDistance_af_limit := jw2.hShortDistance_af_limit
  hCorrBeta_twoLoop_asymptotic := hcorr

/-- **Clause JW-4 typed on the constant `c_AF` (`ShortDistanceWilsonOPEClauseAt4D`).**  The fields
    of `ShortDistanceWilsonOPEClause4D`, word for word; the limit of the scalar identity
    coefficient is written with a real number `c_AF`, which is all that clause reads of JW-2. -/
structure ShortDistanceWilsonOPEClauseAt4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (base : GroundedYangMills4D G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore)
    (c_AF : ℝ) where
  r_OPE : ℝ
  hr_OPE_pos : 0 < r_OPE
  M_rem : ℕ → ℝ
  hM_rem_zero_ge : -5 ≤ M_rem 0
  hM_rem_atTop : Tendsto M_rem atTop atTop
  opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → jw1.ChannelIdx
  wilsonIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ
  wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ
  logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ
  ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ
  hWilsonC_power_log_bound :
    ∀ (a b : CurvatureChannelTag4D) (K : ℕ) (k : Fin K) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_OPE →
      ‖wilsonC a b K k z‖ ≤
        ampBound a b K k *
          (euclidNorm4 z) ^
            ((jw1.chanDim (opeBasis a b K k) : ℝ) -
              (jw1.chanDim (jw1.embedTag a) : ℝ) -
              (jw1.chanDim (jw1.embedTag b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K k)
  remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
    (Fin n → jw1.ChannelIdx) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ
  hOPE_asymptotic_remainder :
    ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → jw1.ChannelIdx)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_OPE (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (M_rem K)) + 9) →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
      (∀ y : SpacetimeN (n + 1),
        F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
      ‖jw1.schwinger_mixed (n + 2) (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) F_ab -
        (wilsonIdentityC a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            jw1.schwinger_mixed n γs F_spec +
          ∑ k : Fin K, wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
            jw1.schwinger_mixed (n + 1) (Fin.cons (opeBasis a b K k) γs) F_center)‖ ≤
        remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (M_rem K)
  hIdentity_scalar_ne_zero : ∀ z : Spacetime4,
    0 < euclidNorm4 z → euclidNorm4 z ≤ r_OPE →
    wilsonIdentityC .scalar0pp .scalar0pp z ≠ 0
  hIdentity_scalar_af_limit :
    ∀ u : Spacetime4, euclidNorm4 u = 1 →
      Tendsto
        (fun r : ℝ ↦
          ((r ^ 8 * (Real.log (1 / r)) ^ 2 : ℝ) : ℂ) *
            wilsonIdentityC .scalar0pp .scalar0pp (r • u))
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (c_AF : ℂ))

/-- The operator-product clause of the lattice-typed target is the clause on its constant. -/
def ShortDistanceWilsonOPEClauseAt4D.ofLatticeTyped
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}
    (h : ShortDistanceWilsonOPEClause4D G L base jw1 jw2) :
    ShortDistanceWilsonOPEClauseAt4D G L base jw1 jw2.c_AF where
  r_OPE := h.r_OPE
  hr_OPE_pos := h.hr_OPE_pos
  M_rem := h.M_rem
  hM_rem_zero_ge := h.hM_rem_zero_ge
  hM_rem_atTop := h.hM_rem_atTop
  opeBasis := h.opeBasis
  wilsonIdentityC := h.wilsonIdentityC
  wilsonC := h.wilsonC
  logPower := h.logPower
  ampBound := h.ampBound
  hWilsonC_power_log_bound := h.hWilsonC_power_log_bound
  remConst := h.remConst
  hOPE_asymptotic_remainder := h.hOPE_asymptotic_remainder
  hIdentity_scalar_ne_zero := h.hIdentity_scalar_ne_zero
  hIdentity_scalar_af_limit := h.hIdentity_scalar_af_limit

/-- **THE TARGET WITH ASYMPTOTIC FREEDOM TYPED ON THE THEORY
    (`ClayCompleteCorrelatorYangMills4D G L`).**  `GroundedYangMills4D G L` with the four clauses
    and the tube clause of `ClayCompleteYangMills4D`; clause JW-2 is the correlator-typed clause,
    so no field of the target speaks of the bare coupling of the approximating lattices. -/
structure ClayCompleteCorrelatorYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    extends GroundedYangMills4D G L where
  jw1_local_poly :
    MultiChannelCurvatureFieldSystem4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
  jw2_asymptotic_freedom :
    CorrelatorAsymptoticFreedomClause4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
  jw3_stress_tensor :
    ConservedContinuumStressTensorClause4D G L
      toGroundedYangMills4D.toGroundedYangMills4DCore jw1_local_poly
  jw4_wilson_ope :
    ShortDistanceWilsonOPEClauseAt4D G L toGroundedYangMills4D jw1_local_poly
      jw2_asymptotic_freedom.c_AF
  cp10_tube_holo :
    ForwardTubeHolomorphyClause4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
      jw1_local_poly

/-- **`CAF6`, the bridge.**  A term of the lattice-typed target together with the two-loop law of
    its own two-point function, at a scale `Λ > 0`, gives a term of the correlator-typed target. -/
def clayCompleteCorrelator_of_latticeTyped
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) {Λ : ℝ} (hΛ : 0 < Λ)
    (hcorr : CorrTwoLoopAsymptotic4D G L Q.jw2_asymptotic_freedom.c_AF Λ
      Q.jw2_asymptotic_freedom.twoPointRadial) :
    ClayCompleteCorrelatorYangMills4D G L where
  toGroundedYangMills4D := Q.toGroundedYangMills4D
  jw1_local_poly := Q.jw1_local_poly
  jw2_asymptotic_freedom :=
    CorrelatorAsymptoticFreedomClause4D.ofLatticeTyped Q.jw2_asymptotic_freedom hΛ hcorr
  jw3_stress_tensor := Q.jw3_stress_tensor
  jw4_wilson_ope := ShortDistanceWilsonOPEClauseAt4D.ofLatticeTyped Q.jw4_wilson_ope
  cp10_tube_holo := Q.cp10_tube_holo

/-- **`CAF7`, the gap and the scale are numbers of one theory.**  In the correlator-typed target:
    the gap `Δ` and the scale `Λ_YM` are positive, their ratio is positive, the scale is the only
    one that carries the two-loop law of the two-point function, and the correlator coupling has
    the one-loop slope. -/
theorem clayCompleteCorrelator_gap_and_scale
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteCorrelatorYangMills4D G L) :
    0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM ∧
    0 < Q.Δ / Q.jw2_asymptotic_freedom.Λ_YM ∧
    (∀ Λ' : ℝ, 0 < Λ' →
      CorrTwoLoopAsymptotic4D G L Q.jw2_asymptotic_freedom.c_AF Λ'
        Q.jw2_asymptotic_freedom.twoPointRadial →
      Λ' = Q.jw2_asymptotic_freedom.Λ_YM) ∧
    Tendsto
      (fun r : ℝ ↦
        corrBeta4D G L Q.jw2_asymptotic_freedom.c_AF Q.jw2_asymptotic_freedom.twoPointRadial r /
          Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (oneLoopBetaSlope4D G L)) :=
  ⟨Q.hΔ_pos, Q.jw2_asymptotic_freedom.hΛ_YM_pos,
    div_pos Q.hΔ_pos Q.jw2_asymptotic_freedom.hΛ_YM_pos,
    fun _ hΛ' h' ↦ corrTwoLoop_scale_unique G L Q.jw2_asymptotic_freedom.hΛ_YM_pos hΛ'
      Q.jw2_asymptotic_freedom.hCorrBeta_twoLoop_asymptotic h',
    corrBeta_div_log_tendsto_slope G L Q.jw2_asymptotic_freedom.hc_AF_pos
      Q.jw2_asymptotic_freedom.hShortDistance_af_limit⟩

end Aperanton.CorrelatorAsymptoticFreedomTarget4D

end
