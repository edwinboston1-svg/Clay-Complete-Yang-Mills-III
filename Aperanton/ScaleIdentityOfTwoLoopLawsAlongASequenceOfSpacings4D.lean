/-
  Aperanton.ScaleIdentityOfTwoLoopLawsAlongASequenceOfSpacings4D
  The scale identity: a coupling with the two-loop law along a sequence of spacings and a
  coupling with the two-loop law in the continuous distance that match along the spacings up
  to a constant have their scales in the ratio fixed by that constant; the scale of the typed
  correlator law is unique.
-/
import Aperanton.CorrelatorTwoLoopLawUnderARegularChangeOfTheCoupling4D

set_option linter.style.header false

/-!
# The scale identity of two two-loop laws along a sequence of spacings

## What it binds
The two-loop law of a coupling along a sequence of spacings `a m → 0⁺`,
`x m − b₀ log (1 / (Λ a m)) − b₀ ρ log log (1 / (Λ a m)) → 0` (the form of the law of the
last cold schedule), the two-loop law in the continuous distance of the module of the regular
change, and the typed law `CorrTwoLoopAsymptotic4D` of a radial two-point function with its
coupling `corrBeta4D`.

## What it proves
* `SID1` (`scale_eq_of_twoLoop_laws_along_spacings`). THE SCALE IDENTITY. Let `b₀ > 0`. If a
  sequence `x` has the two-loop law with the scale `Λ₁` along spacings `a m → 0⁺`, a function
  `γ` of the distance has the two-loop law with the scale `Λ₂` as `r → 0⁺`, with the same two
  coefficients, and `γ (a m) − x m → c₀`, then `Λ₂ = Λ₁ exp (−c₀ / b₀)`.
* `SID2` (`corrScale_eq_of_schedule_law_and_matching`). THE SAME FOR THE TYPED CORRELATOR LAW:
  if a radial two-point function has the typed law with the scale `Λ_YM`, a schedule has the
  two-loop law of the group's two coefficients with the scale `Λ` along its spacings, and the
  correlator coupling read at the spacings is the schedule's coupling up to `c₀` in the limit,
  then `Λ_YM = Λ exp (−c₀ / b₀)`, `b₀` the one-loop slope of the group.
* `SID3` (`corrTwoLoopAsymptotic4D_scale_unique`). THE SCALE OF THE TYPED CORRELATOR LAW IS
  UNIQUE: a radial two-point function has the typed law with at most one positive scale.

## How it meets the other roots
The flow of the last cold coupling fixes a scale `Λ` by the law of the schedule in the lattice
spacing. The correlator structure carries a scale `Λ_YM` by the law of the coupling read from
the two-point function in the continuous distance. `SID3` says that the second scale is
determined by the two-point function. `SID2` says what relates the two: ONE number `c₀`, the
limit of the difference between the correlator coupling at the distance of one lattice spacing
and the coupling of the schedule. The two scales are equal exactly when that limit is zero.
The module of the regular change gives the law of the correlator coupling from a reference
coupling in the continuous distance; `SID1` reads a reference given along a sequence only.

## Its strength
`SID1` and `SID3` take no named hypothesis. `SID2` takes the two laws and the limit `c₀` as
hypotheses; no statement of the module derives the limit `c₀` or its value.

## The domain of the theorems
`SID1`: real sequences and functions, `b₀ > 0`, positive scales, positive spacings that tend
to `0`. `SID2`, `SID3`: every compact connected simple Lie group in the library's sense.
-/

set_option autoImplicit false

namespace Aperanton.ScaleIdentityOfTwoLoopLawsAlongASequenceOfSpacings4D

open Filter Topology
open Aperanton
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorTwoLoopLawUnderARegularChangeOfTheCoupling4D

/-- **`SID1` (`scale_eq_of_twoLoop_laws_along_spacings`).** THE SCALE IDENTITY: a law along a
    sequence of spacings and a law in the continuous distance, with the same two coefficients,
    that match along the spacings up to `c₀`, have `Λ₂ = Λ₁ exp (−c₀ / b₀)`. -/
theorem scale_eq_of_twoLoop_laws_along_spacings {b₀ ρ Λ₁ Λ₂ c₀ : ℝ} (hb₀ : 0 < b₀)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂) {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m)
    (ha : Tendsto a atTop (𝓝 0)) {x : ℕ → ℝ} {γ : ℝ → ℝ}
    (hx : Tendsto (fun m => x m - b₀ * Real.log (1 / (Λ₁ * a m)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ₁ * a m)))) atTop (𝓝 0))
    (hγ : Tendsto (fun r => γ r - b₀ * Real.log (1 / (Λ₂ * r)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ₂ * r)))) (𝓝[>] 0) (𝓝 0))
    (hmatch : Tendsto (fun m => γ (a m) - x m) atTop (𝓝 c₀)) :
    Λ₂ = Λ₁ * Real.exp (-(c₀ / b₀)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
      (Filter.Eventually.of_forall fun m => ha_pos m)
  have hγa := hγ.comp ha'
  have hu : Tendsto (fun m => Real.log (1 / (Λ₁ * a m))) atTop atTop :=
    (tendsto_logInv_nhdsGT_zero hΛ₁).comp ha'
  have hlog2 : ∀ m, Real.log (1 / (Λ₂ * a m)) =
      Real.log (1 / (Λ₁ * a m)) + (Real.log Λ₁ - Real.log Λ₂) := fun m => by
    have ham := ha_pos m
    rw [one_div, Real.log_inv, Real.log_mul hΛ₂.ne' ham.ne', one_div, Real.log_inv,
      Real.log_mul hΛ₁.ne' ham.ne']
    ring
  have hdd := ((tendsto_log_add_sub_log (Real.log Λ₁ - Real.log Λ₂)).comp hu).const_mul
    (b₀ * ρ)
  have hsum := ((hγa.sub hx).sub hmatch).add hdd
  have hconst : Tendsto (fun _ : ℕ => -(b₀ * (Real.log Λ₁ - Real.log Λ₂))) atTop
      (𝓝 (0 - 0 - c₀ + b₀ * ρ * 0)) := by
    refine hsum.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [hlog2 m]
    ring
  have hlim := tendsto_nhds_unique hconst tendsto_const_nhds
  have hk : Real.log Λ₁ - Real.log Λ₂ = c₀ / b₀ :=
    eq_div_of_mul_eq hb₀.ne' (by linarith)
  have hlog : Real.log Λ₂ = Real.log (Λ₁ * Real.exp (-(c₀ / b₀))) := by
    rw [Real.log_mul hΛ₁.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hΛ₂)
    (Set.mem_Ioi.mpr (mul_pos hΛ₁ (Real.exp_pos _))) hlog

section Lie

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`SID2` (`corrScale_eq_of_schedule_law_and_matching`).** THE SCALE OF THE TYPED CORRELATOR
    LAW AGAINST THE SCALE OF A SCHEDULE: if the correlator coupling read at the spacings is the
    schedule's coupling up to `c₀` in the limit, then `Λ_YM = Λ exp (−c₀ / b₀)`. -/
theorem corrScale_eq_of_schedule_law_and_matching {c_AF Λ Λ_YM c₀ : ℝ} (hΛ : 0 < Λ)
    (hΛ_YM : 0 < Λ_YM) {tp : ℝ → ℝ} {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m)
    (ha : Tendsto a atTop (𝓝 0)) {x : ℕ → ℝ}
    (hx : Tendsto (fun m => x m - oneLoopBetaSlope4D G L * Real.log (1 / (Λ * a m)) -
      oneLoopBetaSlope4D G L * twoLoopRatio4D G L * Real.log (Real.log (1 / (Λ * a m))))
      atTop (𝓝 0))
    (hcorr : CorrTwoLoopAsymptotic4D G L c_AF Λ_YM tp)
    (hmatch : Tendsto (fun m => corrBeta4D G L c_AF tp (a m) - x m) atTop (𝓝 c₀)) :
    Λ_YM = Λ * Real.exp (-(c₀ / oneLoopBetaSlope4D G L)) :=
  scale_eq_of_twoLoop_laws_along_spacings (oneLoopBetaSlope4D_pos G L) hΛ hΛ_YM ha_pos ha hx
    hcorr hmatch

/-- **`SID3` (`corrTwoLoopAsymptotic4D_scale_unique`).** THE SCALE OF THE TYPED CORRELATOR LAW
    IS UNIQUE: a radial two-point function has the typed law with at most one positive
    scale. -/
theorem corrTwoLoopAsymptotic4D_scale_unique {c_AF Λ Λ' : ℝ} (hΛ : 0 < Λ) (hΛ' : 0 < Λ')
    {tp : ℝ → ℝ} (h : CorrTwoLoopAsymptotic4D G L c_AF Λ tp)
    (h' : CorrTwoLoopAsymptotic4D G L c_AF Λ' tp) : Λ' = Λ := by
  have ha_pos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have ha : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha' : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
      (Filter.Eventually.of_forall fun m => ha_pos m)
  have hx := h.comp ha'
  have hmatch : Tendsto (fun m : ℕ => corrBeta4D G L c_AF tp (1 / ((m : ℝ) + 1)) -
      corrBeta4D G L c_AF tp (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simp only [sub_self]
    exact tendsto_const_nhds
  have hid := scale_eq_of_twoLoop_laws_along_spacings (oneLoopBetaSlope4D_pos G L) hΛ hΛ'
    ha_pos ha (x := fun m : ℕ => corrBeta4D G L c_AF tp (1 / ((m : ℝ) + 1))) hx h' hmatch
  rw [hid, zero_div, neg_zero, Real.exp_zero, mul_one]

end Lie

end Aperanton.ScaleIdentityOfTwoLoopLawsAlongASequenceOfSpacings4D
