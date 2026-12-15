/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PerfectDecimation

/-!
# Kept Straight-Wire Bijection on `PerfectDecimation`, Exact Kept-Kernel `swapDefect4D`
  Preservation, and Chessboard-FTC Sub-Animal Contour Thresholds
(`Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D`, `PDKC1`–`PDKC4`)

Constructive periodic Wall-II (`5.1(i)` / `swapDefect4D`) foundations over
`Aperanton.PerfectDecimation` (`HEAD`-only import):
1. **`PDKC1` (`inL1_flip_same_eq`, `keptStraightWire_card_eq_six`,
   `coverStraightWire_card_eq_two`, `isCover_shift_same_iff`):**
   Proves on `2^4` that `inL1 (flip s μ, μ) = inL1 (s, μ)` for EVERY `(s, μ)`:
   there are **zero orphan half-wires**! In each direction `μ ∈ Fin 4`, `6 / 8` collinear
   2-link straight wires are 100% kept (`24` kept straight wires = all `48` kept links!)
   and `2 / 8` are 100% decimated (`8` cover wires = all `16` cover links!). Lifts to
   `IsCover (shiftSite4D x μ, μ) ↔ IsCover (x, μ)` on every even-sided 4-torus `N`.
2. **`PDKC2` (`coarseKeptBoltzmann`, `swapDefect4D_eq_coarseKeptBoltzmann`):**
   Any normalized coarse block kernel `K` reading ONLY `KeptLink` (`∫ V, K u₀ V = 1`)
   preserves the exact decimated partition function by Fubini, rewriting `swapDefect4D`
   with **zero approximation error** at all `β ≥ 0` and all `L ≥ 1`.
3. **`PDKC3` (`ftc_log_partition_sub_contour_le`, `gd_single_plaq_mgf_chernoff_eq`):**
   Proves the FTC sublattice contour bound (carrying an explicit sublattice Hölder
   divisor `n_sub > 0`, e.g. `n_sub = 24` for 24-orientation plaquette classes, never
   conflating block-average deficit with pointwise `max_p(1 - u_p)`!) and proves the
   exact `Theorem GD` single-plaquette MGF optimization `(1 - θ)⁻² * exp(-θ * x) =
   (x / 2)^2 * exp(2 - x)` at `θ = 1 - 2 / x` (`2 < x`).
4. **`PDKC4` (`antipodal_plaq_curvature_dichotomy_bcStar_so3`):**
   Proves the exact antipodal (`ψ = π`) second-derivative dichotomy separating pure
   Wilson / `b_A ≤ 0` (`< 0`, unstable maximum) from `#9 BC* (37/25, 9/10)` (`+23/25 > 0`,
   competing antipodal minimum) and `4D SO(3)` (`(8/3) b_A > 0`).

## Candor (`Law 51`)
`W = 0` on finite `Fin 16 × Fin 4` `decide` combinatorics, Fubini, FTC, and `log` bounds.
`(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`), and `CLAY_STATEMENT_4D` remain `OPEN`.
Pre-code stake: `UNB §117` (`d0cda13496`, `Reading Log §§62.58, 62.62–62.65`).
The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PerfectCoverDecimation4D

noncomputable section

/-! ## Section 1 (`PDKC1`): Zero Orphan Half-Wires & `6 / 8` Kept Straight-Wire Theorem -/

/-- **`PDKC1a` (`inL1_flip_same_eq` — zero orphan half-wires):**
    Stepping along a link's OWN direction `μ` on `2^4` preserves `inL1` identically:
    every 2-link straight line `{(s, μ), (flip s μ, μ)}` is either 100% kept or 100% cover! -/
theorem inL1_flip_same_eq :
    ∀ (s : Fin 16) (μ : Fin 4), inL1 (flip s μ, μ) = inL1 (s, μ) := by
  decide

/-- **`PDKC1b` (`keptStraightWire_card_eq_six`):**
    In EVERY direction `μ : Fin 4` on `2^4`, **6 of the 8** collinear 2-link straight
    wires (`siteBit s μ = 0`) avoid `inL1` on BOTH links (`24` wires = all `48` kept links!). -/
theorem keptStraightWire_card_eq_six :
    ∀ μ : Fin 4,
      (Finset.univ.filter fun s : Fin 16 ↦
        siteBit s μ = 0 ∧ inL1 (s, μ) = false ∧ inL1 (flip s μ, μ) = false).card = 6 := by
  decide

/-- **`PDKC1c` (`coverStraightWire_card_eq_two`):**
    In EVERY direction `μ : Fin 4` on `2^4`, the remaining **2 of the 8** straight wires
    belong to `inL1` on BOTH links (`8` wires = all `16` decimated cover links!). -/
theorem coverStraightWire_card_eq_two :
    ∀ μ : Fin 4,
      (Finset.univ.filter fun s : Fin 16 ↦
        siteBit s μ = 0 ∧ inL1 (s, μ) = true ∧ inL1 (flip s μ, μ) = true).card = 2 := by
  decide

/-- **`PDKC1d` (`isCover_shift_same_iff`):**
    On every 4-torus `N` with even sides `≥ 2`, collinear link pairs `(x, μ)` and
    `(shiftSite4D x μ, μ)` have identical `IsCover` status! -/
theorem isCover_shift_same_iff
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : Site4D N) (μ : Fin 4) :
    IsCover (shiftSite4D x μ, μ) ↔ IsCover (x, μ) := by
  have hbit : inL1 (flip (siteWord x) μ, μ) = inL1 (siteWord x, μ) :=
    inL1_flip_same_eq (siteWord x) μ
  unfold IsCover
  dsimp only
  rw [siteWord_shift h2 hE x μ]
  unfold inL1 at hbit
  simpa only [decide_eq_decide] using hbit

/-! ## Section 2 (`PDKC2`): Normalized Kept-Wire Kernel Preserves `swapDefect4D` Exactly -/

/-- Coarse Boltzmann weight induced on `Link4D Nc → G` by pushing `decimatedWeight s β`
    forward through a kept-link kernel `K : (KeptLink Nf → G) → (Link4D Nc → G) → ℝ`. -/
def coarseKeptBoltzmann
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (K : (KeptLink Nf → G) → (Link4D Nc → G) → ℝ)
    (s : G → ℝ) (β : ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ u₀ : KeptLink Nf → G,
    K u₀ V * decimatedWeight s β u₀ ∂(Measure.pi fun _ : KeptLink Nf ↦ probHaar G)

/-- **`PDKC2a` (`integral_coarseKeptBoltzmann_eq_decimated`):**
    Whenever `K` is jointly continuous and normalized (`∀ u₀, ∫ V, K u₀ V = 1`),
    integrating `coarseKeptBoltzmann K s β` over `linkHaar4D G Nc` equals the exact
    kept-link integral of `decimatedWeight s β`! -/
theorem integral_coarseKeptBoltzmann_eq_decimated
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {K : (KeptLink Nf → G) → (Link4D Nc → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K))
    (hK_norm : ∀ u₀ : KeptLink Nf → G, ∫ V, K u₀ V ∂(linkHaar4D G Nc) = 1) :
    ∫ V, coarseKeptBoltzmann K s β V ∂(linkHaar4D G Nc) =
      ∫ u₀, decimatedWeight s β u₀ ∂(Measure.pi fun _ : KeptLink Nf ↦ probHaar G) := by
  let μ_k := Measure.pi fun _ : KeptLink Nf ↦ probHaar G
  let μ_c := linkHaar4D G Nc
  have : IsProbabilityMeasure μ_k := inferInstance
  have : IsProbabilityMeasure μ_c := by dsimp only [μ_c]; infer_instance
  have hd_cont : Continuous (decimatedWeight (N := Nf) s β) :=
    continuous_decimatedWeight hs β
  have hprod_cont : Continuous (fun p : (Link4D Nc → G) × (KeptLink Nf → G) ↦
      K p.2 p.1 * decimatedWeight s β p.2) :=
    (hK_cont.comp continuous_swap).mul (hd_cont.comp continuous_snd)
  have hint : Integrable (Function.uncurry fun (V : Link4D Nc → G) (u₀ : KeptLink Nf → G) ↦
      K u₀ V * decimatedWeight s β u₀) (μ_c.prod μ_k) :=
    hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold coarseKeptBoltzmann
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun u₀ ↦ ?_)
  dsimp only
  rw [integral_mul_const, hK_norm u₀, one_mul]

/-- **`PDKC2b` (`swapDefect4D_eq_coarseKeptBoltzmann` — zero approximation error):**
    Rewrites `swapDefect4D G s β L` identically as the swap combination of normalized
    kept-wire coarse Boltzmann partition functions! -/
theorem swapDefect4D_eq_coarseKeptBoltzmann
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L]
    {Nc_half Nc_full : Fin 4 → ℕ} [∀ μ, NeZero (Nc_half μ)] [∀ μ, NeZero (Nc_full μ)]
    {K_half : (KeptLink (boxHalf4D L) → G) → (Link4D Nc_half → G) → ℝ}
    {K_full : (KeptLink (boxFull4D L) → G) → (Link4D Nc_full → G) → ℝ}
    (hKh_c : Continuous (Function.uncurry K_half))
    (hKh_n : ∀ u₀, ∫ V, K_half u₀ V ∂(linkHaar4D G Nc_half) = 1)
    (hKf_c : Continuous (Function.uncurry K_full))
    (hKf_n : ∀ u₀, ∫ V, K_full u₀ V ∂(linkHaar4D G Nc_full) = 1) :
    swapDefect4D G s β L =
      2 * Real.log (∫ V, coarseKeptBoltzmann K_half s β V ∂(linkHaar4D G Nc_half)) -
        Real.log (∫ V, coarseKeptBoltzmann K_full s β V ∂(linkHaar4D G Nc_full)) := by
  rw [swapDefect4D_eq_decimated hs hβ L,
    ← integral_coarseKeptBoltzmann_eq_decimated hs β hKh_c hKh_n,
    ← integral_coarseKeptBoltzmann_eq_decimated hs β hKf_c hKf_n]

/-! ## Section 3 (`PDKC3`): Sublattice-Honest FTC Contour Bound & Pointwise `GD` Tail -/

/-- **`PDKC3a` (`ftc_log_partition_sub_contour_le`):**
    Sublattice-honest FTC contour bound: if `f b = log Z(b)` has derivative `-vol * u x`
    on `[b₀, b₁]` (`u x ≤ u_up x`, `0 < vol`, `0 < n_sub` the sublattice coloring count,
    e.g. `n_sub = 24` for single-plaquette orientation classes), then a chessboard bound
    with exponent `(k / (n_sub * vol))` yields `(k / n_sub) * (-c_sh + ∫_{b₀..b₁} u_up)`. -/
theorem ftc_log_partition_sub_contour_le
    {f u u_up : ℝ → ℝ} {b₀ b₁ vol n_sub c_sh k P_bad : ℝ}
    (hb : b₀ ≤ b₁) (hvol : 0 < vol) (hsub : 0 < n_sub) (hk : 0 ≤ k)
    (hderiv : ∀ x ∈ Set.Icc b₀ b₁, HasDerivAt f (-vol * u x) x)
    (hu_cont : ContinuousOn u (Set.Icc b₀ b₁))
    (hup_cont : ContinuousOn u_up (Set.Icc b₀ b₁))
    (hu_le : ∀ x ∈ Set.Icc b₀ b₁, u x ≤ u_up x)
    (hchess : P_bad ≤ Real.exp ((k / (n_sub * vol)) * (-vol * c_sh + (f b₀ - f b₁)))) :
    P_bad ≤ Real.exp ((k / n_sub) * (-c_sh + ∫ x in b₀..b₁, u_up x)) := by
  have hd_neg : ∀ x ∈ Set.uIcc b₀ b₁, HasDerivAt (-f) (vol * u x) x := by
    rw [Set.uIcc_of_le hb]
    intro x hx
    exact (hderiv x hx).neg.congr_deriv (by ring)
  have hint_u : IntervalIntegrable (fun x ↦ vol * u x) volume b₀ b₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb]
    exact continuousOn_const.mul hu_cont
  have hint_up : IntervalIntegrable (fun x ↦ vol * u_up x) volume b₀ b₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb]
    exact continuousOn_const.mul hup_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_neg hint_u
  simp only [Pi.neg_apply] at hftc
  have hf_diff : f b₀ - f b₁ = ∫ x in b₀..b₁, vol * u x := by linarith
  have hmono : (∫ x in b₀..b₁, vol * u x) ≤ vol * ∫ x in b₀..b₁, u_up x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb hint_u hint_up fun x hx ↦
      mul_le_mul_of_nonneg_left (hu_le x hx) hvol.le
  have hdiff_le : f b₀ - f b₁ ≤ vol * ∫ x in b₀..b₁, u_up x := hf_diff.trans_le hmono
  refine hchess.trans (Real.exp_le_exp.mpr ?_)
  have hkn_nn : 0 ≤ k / (n_sub * vol) := div_nonneg hk (mul_pos hsub hvol).le
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hdiff_le (-vol * c_sh)) hkn_nn
  have heq : (k / (n_sub * vol)) * (-vol * c_sh + vol * ∫ x in b₀..b₁, u_up x) =
      (k / n_sub) * (-c_sh + ∫ x in b₀..b₁, u_up x) := by
    field_simp [hvol.ne', hsub.ne']
  linarith

/-- **`PDKC3b` (`gd_single_plaq_mgf_chernoff_eq`):**
    Exact `Reading Log 62.58 (1)(b)` pointwise single-plaquette `Theorem GD` Chernoff
    evaluation: for `2 < x`, choosing `θ = 1 - 2 / x ∈ (0, 1)` gives
    `(1 - θ)⁻¹ ^ 2 * Real.exp (-(θ * x)) = (x / 2) ^ 2 * Real.exp (2 - x)`. -/
theorem gd_single_plaq_mgf_chernoff_eq {x : ℝ} (hx : 2 < x) :
    let θ := 1 - 2 / x
    0 < θ ∧ θ < 1 ∧
    (1 - θ)⁻¹ ^ 2 * Real.exp (-(θ * x)) = (x / 2) ^ 2 * Real.exp (2 - x) := by
  intro θ
  have hx_pos : 0 < x := by linarith
  have h2x_pos : 0 < 2 / x := div_pos zero_lt_two hx_pos
  have h2x_lt1 : 2 / x < 1 := (div_lt_one hx_pos).mpr hx
  refine ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith, ?_⟩
  have h1θ : 1 - θ = 2 / x := by dsimp only [θ]; ring
  have hθx : -(θ * x) = 2 - x := by
    dsimp only [θ]; field_simp [hx_pos.ne']; ring
  rw [h1θ, inv_div, hθx]

/-! ## Section 4 (`PDKC4`): `#9 BC* (37/25, 9/10)` & `SO(3)` Antipodal Curvature Dichotomy -/

/-- Fundamental-plus-adjoint plaquette potential
    `b_F * (1 - cos ψ) + b_A * (1 - (1 + 2 cos 2ψ) / 3)`. -/
def fundAdjPlaqPot (b_F b_A ψ : ℝ) : ℝ :=
  b_F * (1 - Real.cos ψ) + b_A * (1 - (1 + 2 * Real.cos (2 * ψ)) / 3)

/-- Analytic second derivative `b_F cos ψ + (8/3) b_A cos(2ψ)` of `fundAdjPlaqPot`. -/
def fundAdjPlaqSecondDeriv (b_F b_A ψ : ℝ) : ℝ :=
  b_F * Real.cos ψ + (8 / 3 : ℝ) * b_A * Real.cos (2 * ψ)

/-- **`PDKC4` (`antipodal_plaq_curvature_dichotomy_bcStar_so3`):**
    1. `fundAdjPlaqSecondDeriv` is the genuine calculus second derivative of `fundAdjPlaqPot`;
    2. At the center-vortex antipode `ψ = π` (`U_p = -I`), it equals `-b_F + (8/3) * b_A`,
       which is **strictly negative** (`< 0`, unstable maximum) whenever `0 < b_F` and `b_A ≤ 0`,
       and **strictly positive** (`= 23/25 > 0`, competing antipodal minimum!) at `#9 BC*`
       `(37/25, 9/10)` and on pure-adjoint `SO(3)` `(0, b_A > 0)`! -/
theorem antipodal_plaq_curvature_dichotomy_bcStar_so3 :
    (∀ (b_F b_A ψ : ℝ),
      HasDerivAt (fun x ↦ b_F * Real.sin x + (4 / 3 : ℝ) * b_A * Real.sin (2 * x))
        (fundAdjPlaqSecondDeriv b_F b_A ψ) ψ ∧
      HasDerivAt (fundAdjPlaqPot b_F b_A)
        (b_F * Real.sin ψ + (4 / 3 : ℝ) * b_A * Real.sin (2 * ψ)) ψ) ∧
    (∀ b_F b_A : ℝ, fundAdjPlaqSecondDeriv b_F b_A Real.pi = -b_F + (8 / 3 : ℝ) * b_A) ∧
    (∀ {b_F b_A : ℝ}, 0 < b_F → b_A ≤ 0 →
      fundAdjPlaqSecondDeriv b_F b_A Real.pi < 0) ∧
    fundAdjPlaqSecondDeriv (37 / 25) (9 / 10) Real.pi = 23 / 25 ∧
    (∀ {b_A : ℝ}, 0 < b_A → 0 < fundAdjPlaqSecondDeriv 0 b_A Real.pi) := by
  refine ⟨fun b_F b_A ψ ↦ ⟨?_, ?_⟩, fun b_F b_A ↦ ?_,
    fun {b_F b_A} hbF hbA ↦ ?_, ?_, fun {b_A} hbA ↦ ?_⟩
  · unfold fundAdjPlaqSecondDeriv
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ψ := by
      simpa using (hasDerivAt_id ψ).const_mul (2 : ℝ)
    have hs1 := (Real.hasDerivAt_sin ψ).const_mul b_F
    have hs2 := ((Real.hasDerivAt_sin (2 * ψ)).comp ψ h2).const_mul ((4 / 3 : ℝ) * b_A)
    exact (hs1.add hs2).congr_deriv (by ring)
  · unfold fundAdjPlaqPot
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ψ := by
      simpa using (hasDerivAt_id ψ).const_mul (2 : ℝ)
    have hc1 : HasDerivAt (fun x ↦ b_F * (1 - Real.cos x)) (b_F * Real.sin ψ) ψ := by
      have h := ((hasDerivAt_const ψ (1 : ℝ)).sub (Real.hasDerivAt_cos ψ)).const_mul b_F
      exact h.congr_deriv (by ring)
    have hc2 : HasDerivAt (fun x ↦ b_A * (1 - (1 + 2 * Real.cos (2 * x)) / 3))
        ((4 / 3 : ℝ) * b_A * Real.sin (2 * ψ)) ψ := by
      have hcos2 := (Real.hasDerivAt_cos (2 * ψ)).comp ψ h2
      have hin :=
        ((hasDerivAt_const ψ (1 : ℝ)).add (hcos2.const_mul (2 : ℝ))).div_const (3 : ℝ)
      have h := ((hasDerivAt_const ψ (1 : ℝ)).sub hin).const_mul b_A
      exact h.congr_deriv (by ring)
    exact hc1.add hc2
  · unfold fundAdjPlaqSecondDeriv
    rw [Real.cos_pi, Real.cos_two_pi]; ring
  · unfold fundAdjPlaqSecondDeriv
    rw [Real.cos_pi, Real.cos_two_pi]; linarith
  · unfold fundAdjPlaqSecondDeriv
    rw [Real.cos_pi, Real.cos_two_pi]; norm_num
  · unfold fundAdjPlaqSecondDeriv
    rw [Real.cos_pi, Real.cos_two_pi]; linarith

end

end Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D
