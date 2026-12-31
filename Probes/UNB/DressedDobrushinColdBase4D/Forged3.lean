/-
  Forged3.lean -- Bent hypothesis check: calls `dressedSwapDefect4D_cold_of_tilt` with wrapping
  budget `ε_w ≤ 1 / 80` instead of `ε_w ≤ 1 / 640` (must fail with `LEAN_RC=1`).
-/
import Aperanton.DressedDobrushinColdBase4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D

theorem forged3_wrap_breach
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 128 * r₀ ^ 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    (hrow : 18 * b * |β| + 90 * b * |c_rect| +
      ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i) ≤ 1 / 2)
    {K_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ}
    {K_wrap_f : (Link4D (boxFull4D L) → G) → ℝ}
    (hKw_h : Continuous K_wrap_h) (hKw_f : Continuous K_wrap_f)
    {ε_w : ℝ} (hεw_bad : ε_w ≤ 1 / 80)
    (hwh : ∀ U, |K_wrap_h U| ≤ ε_w) (hwf : ∀ V, |K_wrap_f V| ≤ 2 * ε_w) :
    dressedSwapDefect4D G s β c_rect L
      (fun U ↦ localPatchAction4D Φ U + K_wrap_h U)
      (fun V ↦ localPatchAction4D Φ V + K_wrap_f V) ≤ 1 / 80 :=
  dressedSwapDefect4D_cold_of_tilt hr₀ hL hs hb β c_rect hΦ hΦb hd hosc
    hrow hKw_h hKw_f hεw_bad hwh hwf
