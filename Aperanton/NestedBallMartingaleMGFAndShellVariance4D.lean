/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentCouplingRadii4D
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Reverse-martingale exponential moments over nested balls and single-shell reductions of `hmgf`
  (`Aperanton.NestedBallMartingaleMGFAndShellVariance4D`)

`NestedBallConditionalTowerLaw4D` (`W1` to `W5`) showed that Wilson's conditional expectations
`κ r = ballCondExpect r Φ` over concentric balls form a reverse martingale whose shell increments
`ballIncrement r₁ r₂ z Φ = κ r₁ - κ r₂` (`r₁ ≤ r₂`) have conditional mean zero at every exterior
configuration (`W4`). `BallConditionalJensenAndAllOrderMoments4D` (`J0` to `J4`) gave conditional
Jensen for `|·| ^ k` only, and `ConditionalVarianceShellDecomposition4D` (`S0` to `S4`) decomposed
`κ R - E Φ` into single shells at `k = 2` only. `SpanningCutSetMomentCouplingRadii4D` (`C1` to
`C4`) discharged `hmgf` unconditionally up to `4 * A_G * (1 + log β) * R ^ 4 ≤ c_R * C_ann₀ * d * β`
and reduced `hmgf` and `ColdPairSpanningCutSetMGFHyp` to radii above that coupling scale.

This file closes the structural gap between roots 641–648 and root 670 at exponential and
all-order factorial level, with zero chart pull-back (`CubeChartMGFIdentityHyp`) and respecting
both the free 4D Maxwell quadratic-`χ²` pole (`|t| * C_sh ≤ r ^ 4`) and the `SCHF4` constant
magnetic-field boundary foil (conditioning restricted to Borel-measurable exterior shell events
`E_sh r`).

## What this file proves

- `CL0` (`plaqCubeCellField_congr_ballLinkPred`): for `1 ≤ r`, `plaqCubeCellField s x` reads only
  links in `ballLinkPred M r x`.
- `CL1` (`ballCondExpect_congr_thinCollar`): for `Φ` local in `ballLinkPred M r z`,
  `ballCondExpect r z Φ W` depends only on the thin 2-link exterior collar
  `{e | ¬ ballLinkPred M r z e ∧ torusInfDist M z e.1 ≤ r + 2}`.
- `CL2` (`ballCondExpect_ballIncrement_fn_congr_outerCollar`): for `r₁ ≤ r₂`, `Φ` local in
  `ballLinkPred M r₁ z`, and any `g : ℝ → ℝ`,
  `ballCondExpect r₂ z (fun V ↦ g (ballIncrement r₁ r₂ z Φ V)) W` depends only on the 2-link
  outer collar `{e | ¬ ballLinkPred M r₂ z e ∧ torusInfDist M z e.1 ≤ r₂ + 2}`, independently of
  the torus side `M` and of all links beyond `r₂ + 2`.
- `W1_ind` (`ymExpect4D_eq_indicator_add_compl`, `ymExpect4D_indicator_mul_ballCondExpect_eq`):
  splitting `ymExpect4D` across any Borel set, and the single-ball Markov tower law on any
  Borel-measurable exterior event `E_ext`.
- `MJ1` (`ballCondExpect_exp_le`, `ballCondExpect_exp_abs_le`), `MJ2`
  (`ymExpect4D_exp_ballCondExpect_sub_const_anti`,
  `ymExpect4D_exp_abs_ballCondExpect_sub_const_anti`), `MJ3`
  (`ymExpect4D_exp_annulusCondCentred_le`, `ymExpect4D_exp_abs_annulusCondCentred_le`):
  conditional exponential Jensen, antitonicity in ball radius, and unconditional comparison of the
  exponential moment of `annulusCondCentred R ψ z` against `ballCondExpect R z (ψ z) - fieldMean ψ`.
- `SH1` (`ballCondExpect_exp_ballIncrement_le_of_bdd`), `SH2`
  (`ballCondExpect_exp_ballIncrement_le_of_bernstein_moments`,
  `ballCondExpect_exp_ballIncrement_le_of_bernstein_half`), `SH3`
  (`ballCondExpect_exp_ballIncrement_le_of_poincare`): three single-shell conditional mean-zero
  upgrades via `W4` — sharp Hoeffding (`(1 / 2) * B ^ 2 * t ^ 2`), conditional Bernstein
  (`t ^ 2 * v ^ 2 / (2 * (1 - |t| * b))` for `|t| * b < 1` from `(k! / 2) * v ^ 2 * b ^ (k - 2)`
  moments at `k ≥ 2`), and derivative-free conditional Bobkov–Ledoux exponential-Poincaré
  (`v * t ^ 2` for `|t| ≤ (Real.sqrt v)⁻¹` via dyadic halving).
- `MM1` (`ymExpect4D_indicator_exp_weighted_ballIncrements_le`,
  `ymExpect4D_exp_weighted_ballIncrements_le`), `MM2`
  (`ymExpect4D_azuma_hoeffding_ballCondExpect`,
  `ymExpect4D_indicator_exp_annulusCondCentred_of_unit_shells`), `MM3`
  (`ymExpect4D_indicator_dyadic_shell_mgf_to_cutoff`,
  `ymExpect4D_indicator_dyadic_shell_mgf`, `ymExpect4D_dyadic_shell_mgf`), `MM4`
  (`two_mul_exp_128_div_255_le_four`, `ymExpect4D_exp_abs_of_dyadic_shell_events`,
  `ymExpect4D_allOrderMoments_of_dyadic_shell_events`): weighted reverse-martingale MGF on
  intersections of exterior shell events, `[R, 2R]` Abel unit-shell factorization of
  `annulusCondCentred`, and the self-similar `256 / 255` dyadic shell cascade (`2 * exp(128 / 255)
  ≤ 4`).
- `W2A1` (`coldPair_mgf_of_dyadic_shells_above_coupling`,
  `coldPairSpanningCutSetMGFHyp_of_dyadic_shells_above_coupling`), `W2A2`
  (`spanningCutSet_hmgf_and_hoffB_of_dyadic_shells_above_coupling`), `W2A3`
  (`ballCondExpect_hκ_and_hoffB_of_dyadic_shells_above_coupling`): reductions of cold-pair MGF,
  `CoverSpanningCutSetLayer2AHyp`'s `hmgf` conjunct, `SCHF3c`'s `hann_uv` and `hoffB`, and `J4`'s
  `hκ` solely to `DyadicShellGoodEventMGF4D` on shells strictly above the `9AA` coupling radius
  `4 * A_G * (1 + log β) * R ^ 4 > c_R * C_ann₀ * d * β`.

## What this file does not prove

- `DyadicShellGoodEventMGF4D` is defined here, not proved at the `r ^ (-4)` scale for any gauge
  group: proving the conditional Bernstein or exponential-Poincaré shell bound on `[r, 2 * r]`
  above `(β / (1 + log β)) ^ (1 / 4)` together with the complement tail `M_bad` is the remaining
  analytic content of Wall 2A.1.
- Unbounded-`t` sub-Gaussianity at scale `r ^ (-4)` and pointwise sup-norm bounds
  `|ballIncrement r (2 * r) 0 (plaqCubeCellField s 0) V| ≤ C / r ^ 4` are NOT claimed (both are
  false in 4D free Maxwell theory, whose quadratic observable has a `χ²` MGF pole at
  `t ~ β * r ^ 4`). Worst-case conditioning over all exterior configurations without an exterior
  good event `E_sh r` is likewise NOT required (`SCHF4` constructs smooth constant-flux exteriors
  shifting `annulusCondCentred` by `Ω(1)`).
- `W2A1`'s full `ColdPairSpanningCutSetMGFHyp` bridge asks either `1 ≤ β` at cold pairs or an
  explicit bound on `β < 1` cold boxes; `W2A2` and `W2A3` ask a divergent schedule (`Tendsto β_sc
  atTop atTop`), where `1 ≤ β_sc m` holds eventually without extra assumption.
- `CubeChartMGFIdentityHyp` is neither used nor proved here. `ColdPairSpanningCutSetMGFHyp` and
  `CoverSpanningCutSetLayer2AHyp` are not proved unconditionally.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NestedBallMartingaleMGFAndShellVariance4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVBareWilsonSubExpMoments4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.ConditionalVarianceShellDecomposition4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D

noncomputable section

/-! ## Section 1 (`CL0`–`CL2`, `W1_ind`). Thin 2-link collar locality and Borel exterior tower -/

/-- The reverse-martingale increment of Wilson's conditional expectation between concentric balls
    of radii `r₁` and `r₂` centred at `z`. -/
def ballIncrement
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r₁ r₂ : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (U : Link4D (cube4 M) → G) : ℝ :=
  ballCondExpect G s β M r₁ z Φ U - ballCondExpect G s β M r₂ z Φ U

lemma continuous_ballIncrement
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r₁ r₂ : ℕ)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (ballIncrement G s β M r₁ r₂ z Φ) :=
  (continuous_ballCondExpect G hs β M r₁ z hΦ).2.sub
    (continuous_ballCondExpect G hs β M r₂ z hΦ).2

private lemma val_one_le_one (M : ℕ) [NeZero M] : (1 : ZMod M).val ≤ 1 := by
  rcases eq_or_ne M 1 with rfl | hne
  · have hlt := ZMod.val_lt (1 : ZMod 1)
    omega
  · have hm : 1 < M := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne M, hne⟩
    have : Fact (1 < M) := ⟨hm⟩
    rw [ZMod.val_one]

private lemma torusInfDist_cubeShiftSite_le_one {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (ε : Fin 4 → Bool) :
    torusInfDist M x (cubeShiftSite x ε) ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun ν _ ↦ ?_
  let u : ZMod M := x ν
  change torusCoordDist M u (u + if ε ν then 1 else 0) ≤ 1
  unfold torusCoordDist
  cases ε ν
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_self, ZMod.val_zero, min_self,
      zero_le]
  · simp only [↓reduceIte]
    have hsub : u + 1 - u = (1 : ZMod M) := by ring
    exact (min_le_right _ _).trans (by rw [hsub]; exact val_one_le_one M)

private lemma shiftSite4D_cubeShiftSite_eq {M : ℕ}
    (x : Site4D (cube4 M)) (ε : Fin 4 → Bool) {μ : Fin 4} (hμ : ε μ = false) :
    shiftSite4D (cubeShiftSite x ε) μ = cubeShiftSite x (Function.update ε μ true) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp [shiftSite4D, cubeShiftSite, hμ]
  · simp [shiftSite4D, cubeShiftSite, hν]

/-- **`CL0` (`plaqCubeCellField_congr_ballLinkPred`).** For `1 ≤ r`, the 24-face hypercube cell
    field `plaqCubeCellField s x` depends only on links inside `ballLinkPred M r x`. -/
theorem plaqCubeCellField_congr_ballLinkPred
    {G : Type*} [Group G] (s : G → ℝ) {M r : ℕ} [NeZero M] (hr : 1 ≤ r)
    (x : Site4D (cube4 M)) {U₁ U₂ : Link4D (cube4 M) → G}
    (hU : ∀ e : Link4D (cube4 M), ballLinkPred M r x e → U₁ e = U₂ e) :
    plaqCubeCellField s x U₁ = plaqCubeCellField s x U₂ := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  unfold plaquetteHolonomy4D
  dsimp only
  have hy : ballLinkPred M r x (cubeShiftSite x f.1.1, f.1.2.1.1) :=
    (torusInfDist_cubeShiftSite_le_one x f.1.1).trans hr
  have hy' : ballLinkPred M r x (cubeShiftSite x f.1.1, f.1.2.1.2) := hy
  have ha : ballLinkPred M r x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.1, f.1.2.1.2) := by
    change torusInfDist M x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.1) ≤ r
    rw [shiftSite4D_cubeShiftSite_eq x f.1.1 f.2.1]
    exact (torusInfDist_cubeShiftSite_le_one x _).trans hr
  have hb : ballLinkPred M r x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.2, f.1.2.1.1) := by
    change torusInfDist M x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.2) ≤ r
    rw [shiftSite4D_cubeShiftSite_eq x f.1.1 f.2.2]
    exact (torusInfDist_cubeShiftSite_le_one x _).trans hr
  rw [hU _ hy, hU _ ha, hU _ hb, hU _ hy']

/-- **`CL1` (`ballCondExpect_congr_thinCollar`).** Combining exterior congruence (`W1`) with
    collar locality (`ballCondExpect_congr_collar`): for `Φ` local in `ballLinkPred M r z`,
    `ballCondExpect G s β M r z Φ W` depends ONLY on the thin 2-link exterior collar
    `{e | ¬ ballLinkPred M r z e ∧ torusInfDist M z e.1 ≤ r + 2}`. -/
theorem ballCondExpect_congr_thinCollar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M),
      ¬ ballLinkPred M r z e → torusInfDist M z e.1 ≤ r + 2 → W₁ e = W₂ e) :
    ballCondExpect G s β M r z Φ W₁ = ballCondExpect G s β M r z Φ W₂ := by
  let W_mid : Link4D (cube4 M) → G := patchBallLinks M r z (fun e ↦ W₂ e.1) W₁
  have h1 : ballCondExpect G s β M r z Φ W₁ = ballCondExpect G s β M r z Φ W_mid :=
    ballCondExpect_congr_exterior G s β z Φ fun e he ↦ by simp [W_mid, patchBallLinks, he]
  have h2 : ballCondExpect G s β M r z Φ W_mid = ballCondExpect G s β M r z Φ W₂ := by
    refine ballCondExpect_congr_collar G s β z hΦ_loc fun e hdist ↦ ?_
    dsimp only [W_mid]
    unfold patchBallLinks
    by_cases he : ballLinkPred M r z e
    · simp only [he, ↓reduceDIte]
    · simp only [he, ↓reduceDIte]
      exact hW e he hdist
  exact h1.trans h2

private lemma wilsonBoltzmann4D_eq_ball_mul_ext_loc (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    wilsonBoltzmann4D s β U =
      ballWilsonBoltzmann G s β M r z U * extWilsonBoltzmann G s β M r z U := by
  unfold wilsonBoltzmann4D wilsonAction4D ballWilsonBoltzmann extWilsonBoltzmann
  rw [← Real.exp_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]

private lemma extWilsonBoltzmann_patchBallLinks_loc (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (u_in : Subtype (ballLinkPred M r z) → G)
    (W : Link4D (cube4 M) → G) :
    extWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) =
      extWilsonBoltzmann G s β M r z W := by
  unfold extWilsonBoltzmann
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hnot : ¬ (plaqTouchesBall M r z p = true) := (Finset.mem_filter.mp hp).2
  unfold plaqTouchesBall at hnot
  rw [decide_eq_true_eq] at hnot
  push Not at hnot
  rcases hnot with ⟨h0, h1, h2⟩
  have hn0 : ¬ ballLinkPred M r z (p.1, p.2.1.1) := not_le.mpr h0
  have hn0' : ¬ ballLinkPred M r z (p.1, p.2.1.2) := not_le.mpr h0
  have hn1 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
  have hn2 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
  congr 1
  unfold plaquetteHolonomy4D patchBallLinks
  simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]

private lemma ballWilsonBoltzmann_patchBallLinks_congr_thin (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M),
      ¬ ballLinkPred M r z e → torusInfDist M z e.1 ≤ r + 2 → W₁ e = W₂ e) :
    ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W₁) =
      ballWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W₂) := by
  unfold ballWilsonBoltzmann
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have htouch : plaqTouchesBall M r z p = true := (Finset.mem_filter.mp hp).2
  unfold plaqTouchesBall at htouch
  rw [decide_eq_true_eq] at htouch
  have hp1_le : torusInfDist M z p.1 ≤ r + 1 := by
    rcases htouch with h0 | h1 | h2
    · omega
    · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
      rw [torusInfDist_symm] at hs
      have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1
      omega
    · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
      rw [torusInfDist_symm] at hs
      have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1
      omega
  have hs1_le : torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r + 2 := by
    have htr := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.1)
    have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
    omega
  have hs2_le : torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r + 2 := by
    have htr := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.2)
    have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
    omega
  have hlink_eq : ∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ r + 2 →
      patchBallLinks M r z u_in W₁ e = patchBallLinks M r z u_in W₂ e := by
    intro e he
    unfold patchBallLinks
    by_cases hb : ballLinkPred M r z e
    · simp only [hb, ↓reduceDIte]
    · simp only [hb, ↓reduceDIte, hW e hb he]
  have hp1_le2 : torusInfDist M z p.1 ≤ r + 2 := by omega
  congr 1
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hlink_eq (p.1, p.2.1.1) hp1_le2,
    hlink_eq (shiftSite4D p.1 p.2.1.1, p.2.1.2) hs1_le,
    hlink_eq (shiftSite4D p.1 p.2.1.2, p.2.1.1) hs2_le,
    hlink_eq (p.1, p.2.1.2) hp1_le2]

/-- **`CL2` (`ballCondExpect_ballIncrement_fn_congr_outerCollar`).** For `r₁ ≤ r₂`, any observable
    `Φ` local in `ballLinkPred M r₁ z`, and any `g : ℝ → ℝ`, the conditional shell functional
    `ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)) W` depends ONLY
    on the thin 2-link outer collar `{e | ¬ ballLinkPred M r₂ z e ∧ torusInfDist M z e.1 ≤ r₂ + 2}`,
    completely independent of all links beyond `r₂ + 2`. -/
theorem ballCondExpect_ballIncrement_fn_congr_outerCollar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r₁ z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (g : ℝ → ℝ) {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M),
      ¬ ballLinkPred M r₂ z e → torusInfDist M z e.1 ≤ r₂ + 2 → W₁ e = W₂ e) :
    ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)) W₁ =
      ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)) W₂ := by
  let F_inc : (Link4D (cube4 M) → G) → ℝ := fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)
  have hext_eq : ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M r₂ z F_inc W =
        (∫ u_in, ballWilsonBoltzmann G s β M r₂ z (patchBallLinks M r₂ z u_in W) *
            F_inc (patchBallLinks M r₂ z u_in W) ∂(ballLinkHaar G M r₂ z)) /
          (∫ u_in, ballWilsonBoltzmann G s β M r₂ z (patchBallLinks M r₂ z u_in W)
            ∂(ballLinkHaar G M r₂ z)) := by
    intro W
    unfold ballCondExpect ballCondPartition
    have hnum_pt : ∀ u_in,
        wilsonBoltzmann4D s β (patchBallLinks M r₂ z u_in W) *
            F_inc (patchBallLinks M r₂ z u_in W) =
          extWilsonBoltzmann G s β M r₂ z W *
            (ballWilsonBoltzmann G s β M r₂ z (patchBallLinks M r₂ z u_in W) *
              F_inc (patchBallLinks M r₂ z u_in W)) := fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_ball_mul_ext_loc G s β M r₂ z,
        extWilsonBoltzmann_patchBallLinks_loc G s β M r₂ z u_in W]
      ring
    have hden_pt : ∀ u_in,
        wilsonBoltzmann4D s β (patchBallLinks M r₂ z u_in W) =
          extWilsonBoltzmann G s β M r₂ z W *
            ballWilsonBoltzmann G s β M r₂ z (patchBallLinks M r₂ z u_in W) := fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_ball_mul_ext_loc G s β M r₂ z,
        extWilsonBoltzmann_patchBallLinks_loc G s β M r₂ z u_in W]
      ring
    simp_rw [hnum_pt, hden_pt, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have hΦ_loc₂ : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r₂ z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂ :=
    fun U₁ U₂ h ↦ hΦ_loc U₁ U₂ fun e he ↦ h e (ballLinkPred_mono hr z he)
  have hF_pt : ∀ u_in : Subtype (ballLinkPred M r₂ z) → G,
      F_inc (patchBallLinks M r₂ z u_in W₁) = F_inc (patchBallLinks M r₂ z u_in W₂) := by
    intro u_in
    dsimp only [F_inc]
    congr 1
    unfold ballIncrement
    have h1 : ballCondExpect G s β M r₁ z Φ (patchBallLinks M r₂ z u_in W₁) =
        ballCondExpect G s β M r₁ z Φ (patchBallLinks M r₂ z u_in W₂) := by
      refine ballCondExpect_congr_thinCollar G s β z hΦ_loc fun e _ hdist1 ↦ ?_
      unfold patchBallLinks
      by_cases he₂ : ballLinkPred M r₂ z e
      · simp only [he₂, ↓reduceDIte]
      · simp only [he₂, ↓reduceDIte]
        exact hW e he₂ (by omega)
    have h2a : ballCondExpect G s β M r₂ z Φ (patchBallLinks M r₂ z u_in W₁) =
        ballCondExpect G s β M r₂ z Φ W₁ :=
      ballCondExpect_congr_exterior G s β z Φ fun e he₂ ↦ by simp [patchBallLinks, he₂]
    have h2b : ballCondExpect G s β M r₂ z Φ (patchBallLinks M r₂ z u_in W₂) =
        ballCondExpect G s β M r₂ z Φ W₂ :=
      ballCondExpect_congr_exterior G s β z Φ fun e he₂ ↦ by simp [patchBallLinks, he₂]
    have h2c : ballCondExpect G s β M r₂ z Φ W₁ = ballCondExpect G s β M r₂ z Φ W₂ :=
      ballCondExpect_congr_thinCollar G s β z hΦ_loc₂ hW
    rw [h1, h2a, h2b, h2c]
  have hB_pt : ∀ u_in : Subtype (ballLinkPred M r₂ z) → G,
      ballWilsonBoltzmann G s β M r₂ z (patchBallLinks M r₂ z u_in W₁) =
        ballWilsonBoltzmann G s β M r₂ z (patchBallLinks M r₂ z u_in W₂) :=
    fun u_in ↦ ballWilsonBoltzmann_patchBallLinks_congr_thin G s β z u_in hW
  change ballCondExpect G s β M r₂ z F_inc W₁ = ballCondExpect G s β M r₂ z F_inc W₂
  rw [hext_eq W₁, hext_eq W₂]
  simp_rw [hB_pt, hF_pt]

/-- **`W1_ind`, first part (`ymExpect4D_eq_indicator_add_compl`).** Under Wilson's measure, a
    continuous observable splits exactly across any Borel set `S` and its complement `Sᶜ`. -/
theorem ymExpect4D_eq_indicator_add_compl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S : Set (Link4D N → G)} (hS : MeasurableSet S)
    {H : (Link4D N → G) → ℝ} (hH : Continuous H) :
    ymExpect4D G s β N H =
      ymExpect4D G s β N (S.indicator H) + ymExpect4D G s β N (Sᶜ.indicator H) := by
  have hwH : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * H U) (linkHaar4D G N) :=
    Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β N hH
  have hind1 : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * S.indicator H U) =
      S.indicator (fun U ↦ wilsonBoltzmann4D s β U * H U) := by
    funext U
    by_cases hU : U ∈ S <;> simp [hU]
  have hind2 : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * Sᶜ.indicator H U) =
      Sᶜ.indicator (fun U ↦ wilsonBoltzmann4D s β U * H U) := by
    funext U
    by_cases hU : U ∈ S <;> simp [hU]
  have hsum_pt : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * H U) =
      fun U ↦ S.indicator (fun V ↦ wilsonBoltzmann4D s β V * H V) U +
        Sᶜ.indicator (fun V ↦ wilsonBoltzmann4D s β V * H V) U := by
    funext U
    by_cases hU : U ∈ S <;> simp [hU]
  unfold ymExpect4D
  rw [hind1, hind2, ← add_div]
  congr 1
  conv_lhs => rw [hsum_pt]
  exact integral_add (hwH.indicator hS) (hwH.indicator hS.compl)

/-- Monotonicity of `ymExpect4D` on Borel-measurable indicators of nonnegative continuous
    functions. -/
theorem ymExpect4D_indicator_mono
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S₁ S₂ : Set (Link4D N → G)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hsub : S₁ ⊆ S₂) {H₁ H₂ : (Link4D N → G) → ℝ}
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    (hH₂_nn : ∀ U ∈ S₂, 0 ≤ H₂ U) (hle : ∀ U ∈ S₁, H₁ U ≤ H₂ U) :
    ymExpect4D G s β N (S₁.indicator H₁) ≤ ymExpect4D G s β N (S₂.indicator H₂) := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hw1 := (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β N hH₁).indicator
    hS₁
  have hw2 := (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β N hH₂).indicator
    hS₂
  have heq1 : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * S₁.indicator H₁ U) =
      S₁.indicator (fun U ↦ wilsonBoltzmann4D s β U * H₁ U) := by
    funext U; by_cases hU : U ∈ S₁ <;> simp [hU]
  have heq2 : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * S₂.indicator H₂ U) =
      S₂.indicator (fun U ↦ wilsonBoltzmann4D s β U * H₂ U) := by
    funext U; by_cases hU : U ∈ S₂ <;> simp [hU]
  unfold ymExpect4D
  rw [heq1, heq2]
  refine div_le_div_of_nonneg_right (integral_mono hw1 hw2 fun U ↦ ?_) hZ_pos.le
  by_cases hU₁ : U ∈ S₁
  · have hU₂ : U ∈ S₂ := hsub hU₁
    simp only [Set.indicator_of_mem hU₁, Set.indicator_of_mem hU₂]
    exact mul_le_mul_of_nonneg_left (hle U hU₁) (wilsonBoltzmann4D_pos s β U).le
  · simp only [Set.indicator_of_notMem hU₁]
    by_cases hU₂ : U ∈ S₂
    · simp only [Set.indicator_of_mem hU₂]
      exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le (hH₂_nn U hU₂)
    · simp only [Set.indicator_of_notMem hU₂, le_refl]

/-- **`W1_ind`, second part (`ymExpect4D_indicator_mul_ballCondExpect_eq`).** Single-ball Markov
    tower law with a Borel-measurable exterior event `E_ext`: if `E_ext` and `G_ext` depend only
    on links outside `ballLinkPred M r z`, then `E_ext.indicator G_ext` factors through
    `ballCondExpect G s β M r z`. -/
theorem ymExpect4D_indicator_mul_ballCondExpect_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {E_ext : Set (Link4D (cube4 M) → G)} (hE_meas : MeasurableSet E_ext)
    (hE_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) →
        (U₁ ∈ E_ext ↔ U₂ ∈ E_ext))
    {G_ext Φ : (Link4D (cube4 M) → G) → ℝ}
    (hG_cont : Continuous G_ext) (hΦ_cont : Continuous Φ)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ E_ext.indicator G_ext U * Φ U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ E_ext.indicator G_ext U * ballCondExpect G s β M r z Φ U) := by
  unfold ymExpect4D
  congr 1
  let P := ballLinkPred M r z
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ_in := ballLinkHaar G M r z
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in ballLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D μ_in ballLinkHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchBallLinks M r z u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchBallLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := (continuous_ballCondExpect G hs β M r z hΦ_cont).2
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  let S_prod : Set ((Subtype P → G) × ({e' // ¬ P e'} → G)) := me.symm ⁻¹' E_ext
  have hS_meas : MeasurableSet S_prod := hE_meas.preimage hsymm_cont.measurable
  have hrew_L : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦
        wilsonBoltzmann4D s β (me.symm p) * (E_ext.indicator G_ext (me.symm p) * Φ (me.symm p))) =
      S_prod.indicator (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (G_ext (me.symm p) * Φ (me.symm p))) := by
    funext p
    by_cases hp : me.symm p ∈ E_ext
    · have hp' : p ∈ S_prod := hp
      simp [hp, hp']
    · have hp' : p ∉ S_prod := hp
      simp [hp, hp']
  have hrew_R : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦
        wilsonBoltzmann4D s β (me.symm p) *
          (E_ext.indicator G_ext (me.symm p) * ballCondExpect G s β M r z Φ (me.symm p))) =
      S_prod.indicator (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (G_ext (me.symm p) * ballCondExpect G s β M r z Φ (me.symm p))) := by
    funext p
    by_cases hp : me.symm p ∈ E_ext
    · have hp' : p ∈ S_prod := hp
      simp [hp, hp']
    · have hp' : p ∉ S_prod := hp
      simp [hp, hp']
  have hint_L0 : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΦ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R0 : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * ballCondExpect G s β M r z Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (E_ext.indicator G_ext (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) := by
    rw [hrew_L]; exact hint_L0.indicator hS_meas
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (E_ext.indicator G_ext (me.symm p) *
        ballCondExpect G s β M r z Φ (me.symm p))) (μ_in.prod μ_out) := by
    rw [hrew_R]; exact hint_R0.indicator hS_meas
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hI_indep : ∀ u_in : Subtype P → G,
      E_ext.indicator G_ext (me.symm (u_in, w_out)) = E_ext.indicator G_ext (liftOut w_out) := by
    intro u_in
    have hmem : me.symm (u_in, w_out) ∈ E_ext ↔ liftOut w_out ∈ E_ext :=
      hE_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchBallLinks, he]
    have hval : G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
      hG_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchBallLinks, he]
    by_cases hw : liftOut w_out ∈ E_ext
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw, hval]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  have hC_indep : ∀ u_in : Subtype P → G,
      ballCondExpect G s β M r z Φ (me.symm (u_in, w_out)) =
        ballCondExpect G s β M r z Φ (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype P → G,
        patchBallLinks M r z v_in (me.symm (u_in, w_out)) =
          patchBallLinks M r z v_in (liftOut w_out) := by
      intro v_in; funext e
      by_cases he : ballLinkPred M r z e
      · simp only [patchBallLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchBallLinks, he, ↓reduceDIte]
    unfold ballCondExpect ballCondPartition
    simp_rw [hp_eq]
  have hlhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (E_ext.indicator G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
      E_ext.indicator G_ext (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) *
          Φ (patchBallLinks M r z u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (E_ext.indicator G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
        E_ext.indicator G_ext (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) *
            Φ (patchBallLinks M r z u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hI_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (E_ext.indicator G_ext (me.symm (u_in, w_out)) *
          ballCondExpect G s β M r z Φ (me.symm (u_in, w_out))) ∂μ_in) =
      (E_ext.indicator G_ext (liftOut w_out) * ballCondExpect G s β M r z Φ (liftOut w_out)) *
        ballCondPartition G s β M r z (liftOut w_out) := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (E_ext.indicator G_ext (me.symm (u_in, w_out)) *
            ballCondExpect G s β M r z Φ (me.symm (u_in, w_out))) =
        (E_ext.indicator G_ext (liftOut w_out) * ballCondExpect G s β M r z Φ (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hI_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (ballCondPartition_pos G hs β M r z (liftOut w_out)).ne'
  unfold ballCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-! ## Section 2 (`MJ1`–`MJ3`). Conditional exponential Jensen and annulus-to-ball MGF -/

/-- **`MJ1`, first part (`ballCondExpect_exp_le`).** Conditional exponential Jensen over a ball:
    for every `t : ℝ`, `exp (t * ballCondExpect r z h W) ≤ ballCondExpect r z (exp (t * h)) W`. -/
theorem ballCondExpect_exp_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {h : (Link4D (cube4 M) → G) → ℝ} (hh : Continuous h) (t : ℝ)
    (W : Link4D (cube4 M) → G) :
    Real.exp (t * ballCondExpect G s β M r z h W) ≤
      ballCondExpect G s β M r z (fun U ↦ Real.exp (t * h U)) W := by
  set m : ℝ := ballCondExpect G s β M r z h W
  set A : ℝ := Real.exp (t * m) - Real.exp (t * m) * t * m
  set B : ℝ := Real.exp (t * m) * t
  have hlin : Continuous (fun U : Link4D (cube4 M) → G ↦ A + B * h U) :=
    continuous_const.add (continuous_const.mul hh)
  have hexp : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (t * h U)) :=
    Real.continuous_exp.comp (continuous_const.mul hh)
  have hpt : ∀ U : Link4D (cube4 M) → G, A + B * h U ≤ Real.exp (t * h U) := fun U ↦ by
    have htan := Real.add_one_le_exp (t * (h U - m))
    have hmul := mul_le_mul_of_nonneg_left htan (Real.exp_pos (t * m)).le
    have hrhs : Real.exp (t * m) * Real.exp (t * (h U - m)) = Real.exp (t * h U) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlhs : Real.exp (t * m) * (t * (h U - m) + 1) = A + B * h U := by
      dsimp only [A, B]
      ring
    linarith
  have hmono := ballCondExpect_mono G hs β (r := r) z hlin hexp hpt W
  rw [ballCondExpect_affine G hs β (r := r) z hh A B W] at hmono
  have heq : A + B * m = Real.exp (t * m) := by dsimp only [A, B]; ring
  rwa [heq] at hmono

/-- **`MJ1`, second part (`ballCondExpect_exp_abs_le`).** Conditional exponential Jensen for
    `a * |h|` (`0 ≤ a`). -/
theorem ballCondExpect_exp_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {h : (Link4D (cube4 M) → G) → ℝ} (hh : Continuous h) {a : ℝ} (ha : 0 ≤ a)
    (W : Link4D (cube4 M) → G) :
    Real.exp (a * |ballCondExpect G s β M r z h W|) ≤
      ballCondExpect G s β M r z (fun U ↦ Real.exp (a * |h U|)) W := by
  have habs := abs_ballCondExpect_le_ballCondExpect_abs G hs β (r := r) z hh W
  have hmul : a * |ballCondExpect G s β M r z h W| ≤
      a * ballCondExpect G s β M r z (fun U ↦ |h U|) W :=
    mul_le_mul_of_nonneg_left habs ha
  exact (Real.exp_le_exp.mpr hmul).trans
    (ballCondExpect_exp_le G hs β (r := r) z (show Continuous (fun U ↦ |h U|) from hh.abs) a W)

/-- **`MJ2`, first part (`ymExpect4D_exp_ballCondExpect_sub_const_le`).** Conditioning over a ball
    does not increase the exponential moment of `Φ - c`. -/
theorem ymExpect4D_exp_ballCondExpect_sub_const_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c t : ℝ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c))) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * (Φ U - c))) := by
  let h : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Φ U - c
  have hh : Continuous h := hΦ.sub continuous_const
  have hcond : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (t * (ballCondExpect G s β M R z Φ U - c))) :=
    Real.continuous_exp.comp (continuous_const.mul (hcond.sub continuous_const))
  have hF : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (t * h U)) :=
    Real.continuous_exp.comp (continuous_const.mul hh)
  have hR : Continuous (ballCondExpect G s β M R z (fun U ↦ Real.exp (t * h U))) :=
    (continuous_ballCondExpect G hs β M R z hF).2
  have hpt : ∀ U : Link4D (cube4 M) → G,
      Real.exp (t * (ballCondExpect G s β M R z Φ U - c)) ≤
        ballCondExpect G s β M R z (fun V ↦ Real.exp (t * h V)) U := fun U ↦ by
    have haff : ballCondExpect G s β M R z h U = ballCondExpect G s β M R z Φ U - c := by
      have heq : h = fun V ↦ -c + 1 * Φ V := by funext V; dsimp [h]; ring
      rw [heq, ballCondExpect_affine G hs β z hΦ (-c) 1 U]
      ring
    rw [← haff]
    exact ballCondExpect_exp_le G hs β z hh t U
  exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hR hpt).trans_eq
    (ymExpect4D_ballCondExpect_eq G hs β z hF)

/-- **`MJ2`, second part (`ymExpect4D_exp_ballCondExpect_sub_const_anti`).** For `r ≤ R`,
    `ymExpect4D (exp (t * (κ_R - c))) ≤ ymExpect4D (exp (t * (κ_r - c)))`. -/
theorem ymExpect4D_exp_ballCondExpect_sub_const_anti
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c t : ℝ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c))) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M r z Φ U - c))) := by
  have hΨr : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hstep := ymExpect4D_exp_ballCondExpect_sub_const_le G hs β (R := R) z hΨr c t
  have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (t * (ballCondExpect G s β M R z (ballCondExpect G s β M r z Φ) U - c))) =
      fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)) := by
    funext U
    rw [ballCondExpect_tower G hs β hrR z hΦ U]
  rwa [hfun] at hstep

/-- **`MJ2`, third part (`ymExpect4D_exp_abs_ballCondExpect_sub_const_anti`).** For `r ≤ R` and
    `0 ≤ a`, `ymExpect4D (exp (a * |κ_R - c|)) ≤ ymExpect4D (exp (a * |κ_r - c|))`. -/
theorem ymExpect4D_exp_abs_ballCondExpect_sub_const_anti
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z Φ U - c|)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M r z Φ U - c|)) := by
  let h : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ballCondExpect G s β M r z Φ U - c
  have hΨr : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hh : Continuous h := hΨr.sub continuous_const
  have hΨR : Continuous (ballCondExpect G s β M R z Φ) :=
    (continuous_ballCondExpect G hs β M R z hΦ).2
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |ballCondExpect G s β M R z Φ U - c|)) :=
    Real.continuous_exp.comp (continuous_const.mul (hΨR.sub continuous_const).abs)
  have hF : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (a * |h U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hh.abs)
  have hR : Continuous (ballCondExpect G s β M R z (fun U ↦ Real.exp (a * |h U|))) :=
    (continuous_ballCondExpect G hs β M R z hF).2
  have hpt : ∀ U : Link4D (cube4 M) → G,
      Real.exp (a * |ballCondExpect G s β M R z Φ U - c|) ≤
        ballCondExpect G s β M R z (fun V ↦ Real.exp (a * |h V|)) U := fun U ↦ by
    have haff : ballCondExpect G s β M R z h U = ballCondExpect G s β M R z Φ U - c := by
      have heq : h = fun V ↦ -c + 1 * ballCondExpect G s β M r z Φ V := by
        funext V; dsimp [h]; ring
      rw [heq, ballCondExpect_affine G hs β z hΨr (-c) 1 U,
        ballCondExpect_tower G hs β hrR z hΦ U]
      ring
    rw [← haff]
    exact ballCondExpect_exp_abs_le G hs β z hh ha U
  exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hR hpt).trans_eq
    (ymExpect4D_ballCondExpect_eq G hs β z hF)

private lemma exp_arith_mean_fin_le {R : ℕ} (hR : 1 ≤ R) (d : Fin R → ℝ) :
    Real.exp ((1 / (R : ℝ)) * ∑ j : Fin R, d j) ≤
      ∑ j : Fin R, 1 / (R : ℝ) * Real.exp (d j) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  set m : ℝ := (1 / (R : ℝ)) * ∑ j : Fin R, d j
  have hterm : ∀ j : Fin R,
      1 / (R : ℝ) * (Real.exp m * (d j - m + 1)) ≤ 1 / (R : ℝ) * Real.exp (d j) := fun j ↦ by
    have htan := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d j - m)) (Real.exp_pos m).le
    have hrhs : Real.exp m * Real.exp (d j - m) = Real.exp (d j) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrhs] at htan
    exact mul_le_mul_of_nonneg_left htan (by positivity)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦ hterm j
  have hlhs : ∑ j : Fin R, 1 / (R : ℝ) * (Real.exp m * (d j - m + 1)) = Real.exp m := by
    have h1 : ∑ j : Fin R, 1 / (R : ℝ) * (Real.exp m * (d j - m + 1)) =
        Real.exp m * ((1 / (R : ℝ)) * ∑ j : Fin R, d j +
          (1 - m) * ∑ _j : Fin R, (1 / (R : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcard : ∑ _j : Fin R, (1 / (R : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hRne
    rw [h1, hcard]
    dsimp only [m]
    ring
  rwa [hlhs] at hsum

/-- **`MJ3`, first part (`ymExpect4D_exp_annulusCondCentred_le`).** For `1 ≤ R` and any `t : ℝ`,
    the exponential moment of `t * annulusCondCentred R ψ z` is at most that of
    `t * (ballCondExpect R z (ψ z) - fieldMean ψ)`. -/
theorem ymExpect4D_exp_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) (t : ℝ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * annulusCondCentred G s β M R ψ z U)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ))) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hw0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hd : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ) := fun j ↦
    (continuous_ballCondExpect G hs β M (R + j.1) z hψ).2.sub continuous_const
  have hann : Continuous (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ z U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hd j)
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (t * annulusCondCentred G s β M R ψ z U)) :=
    Real.continuous_exp.comp (continuous_const.mul hann)
  have hterm : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      1 / (R : ℝ) * Real.exp (t * (ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ))) := fun j ↦
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hd j)))
  have hS : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ j : Fin R, 1 / (R : ℝ) * Real.exp (t * (ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ))) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  have hpt : ∀ U : Link4D (cube4 M) → G,
      Real.exp (t * annulusCondCentred G s β M R ψ z U) ≤
        ∑ j : Fin R, 1 / (R : ℝ) * Real.exp (t * (ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ)) := fun U ↦ by
    have heq : t * annulusCondCentred G s β M R ψ z U =
        (1 / (R : ℝ)) * ∑ j : Fin R,
          (t * (ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ)) := by
      unfold annulusCondCentred
      rw [← Finset.mul_sum]
      ring
    rw [heq]
    exact exp_arith_mean_fin_le hR _
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hS hpt
  rw [Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ _
    (fun j _ ↦ hterm j)] at hmono
  have hj : ∀ j : Fin R,
      ymExpect4D G s β (cube4 M) (fun U ↦ 1 / (R : ℝ) *
        Real.exp (t * (ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ))) ≤
      1 / (R : ℝ) * ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ))) := fun j ↦ by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (1 / (R : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (ymExpect4D_exp_ballCondExpect_sub_const_anti G hs β (r := R) (R := R + j.1)
        (by omega) z hψ (fieldMean s β (cube4 M) ψ) t) hw0
  refine hmono.trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hRne, one_mul]

/-- **`MJ3`, second part (`ymExpect4D_exp_abs_annulusCondCentred_le`).** Unconditional comparison
    of `ymExpect4D (exp (a * |annulusCondCentred R ψ z|))` (`1 ≤ R`, `0 ≤ a`) against the single
    radius-`R` ball conditional expectation. -/
theorem ymExpect4D_exp_abs_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a : ℝ} (ha : 0 ≤ a) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R ψ z U|)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hw0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hd : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ) := fun j ↦
    (continuous_ballCondExpect G hs β M (R + j.1) z hψ).2.sub continuous_const
  have hann : Continuous (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ z U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hd j)
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |annulusCondCentred G s β M R ψ z U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hann.abs)
  have hterm : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      1 / (R : ℝ) * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)) := fun j ↦
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hd j).abs))
  have hS : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ j : Fin R, 1 / (R : ℝ) * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  have hpt : ∀ U : Link4D (cube4 M) → G,
      Real.exp (a * |annulusCondCentred G s β M R ψ z U|) ≤
        ∑ j : Fin R, 1 / (R : ℝ) * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ|) := fun U ↦ by
    have habs : |annulusCondCentred G s β M R ψ z U| ≤
        (1 / (R : ℝ)) * ∑ j : Fin R,
          |ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ| := by
      unfold annulusCondCentred
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw0
    have hmul : a * |annulusCondCentred G s β M R ψ z U| ≤
        (1 / (R : ℝ)) * ∑ j : Fin R,
          (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ|) := by
      calc a * |annulusCondCentred G s β M R ψ z U|
          ≤ a * ((1 / (R : ℝ)) * ∑ j : Fin R,
              |ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ|) :=
            mul_le_mul_of_nonneg_left habs ha
        _ = (1 / (R : ℝ)) * ∑ j : Fin R,
              (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ|) := by
            rw [← Finset.mul_sum]; ring
    exact (Real.exp_le_exp.mpr hmul).trans (exp_arith_mean_fin_le hR _)
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hS hpt
  rw [Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ _
    (fun j _ ↦ hterm j)] at hmono
  have hj : ∀ j : Fin R,
      ymExpect4D G s β (cube4 M) (fun U ↦ 1 / (R : ℝ) *
        Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) ≤
      1 / (R : ℝ) * ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) := fun j ↦ by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (1 / (R : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (ymExpect4D_exp_abs_ballCondExpect_sub_const_anti G hs β (r := R) (R := R + j.1)
        (by omega) z hψ (fieldMean s β (cube4 M) ψ) ha) hw0
  refine hmono.trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hRne, one_mul]

/-! ## Section 3 (`SH1`–`SH3`). Single-shell conditional mean-zero upgrades via `W4` -/

private lemma exp_mul_le_cosh_add_sinh_mul {y s : ℝ} (hs : |s| ≤ 1) :
    Real.exp (y * s) ≤ Real.cosh y + Real.sinh y * s := by
  have hs_bounds := abs_le.mp hs
  set α : ℝ := (1 + s) / 2
  set β' : ℝ := (1 - s) / 2
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hβ' : 0 ≤ β' := by dsimp [β']; linarith
  set z : ℝ := y * s
  have hz : α * y + β' * (-y) = z := by dsimp [α, β', z]; ring
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - z))
    (mul_nonneg hα (Real.exp_pos z).le)
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y - z))
    (mul_nonneg hβ' (Real.exp_pos z).le)
  have hr1 : α * Real.exp z * Real.exp (y - z) = α * Real.exp y := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hr2 : β' * Real.exp z * Real.exp (-y - z) = β' * Real.exp (-y) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hr1] at h1
  rw [hr2] at h2
  have hlhs : α * Real.exp z * (y - z + 1) + β' * Real.exp z * (-y - z + 1) = Real.exp z := by
    have hsum : α * (y - z + 1) + β' * (-y - z + 1) = 1 := by
      have hab : α + β' = 1 := by dsimp [α, β']; ring
      calc α * (y - z + 1) + β' * (-y - z + 1)
          = (α * y + β' * (-y)) - (α + β') * z + (α + β') := by ring
        _ = z - 1 * z + 1 := by rw [hz, hab]
        _ = 1 := by ring
    calc α * Real.exp z * (y - z + 1) + β' * Real.exp z * (-y - z + 1)
        = Real.exp z * (α * (y - z + 1) + β' * (-y - z + 1)) := by ring
      _ = Real.exp z := by rw [hsum, mul_one]
  have hrhs : α * Real.exp y + β' * Real.exp (-y) = Real.cosh y + Real.sinh y * s := by
    dsimp [α, β']
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  linarith

/-- **`SH1` (`ballCondExpect_exp_ballIncrement_le_of_bdd`).** Exact conditional Hoeffding bound:
    if `r₁ ≤ r₂` and `|ballIncrement r₁ r₂ z Φ V| ≤ B` (`0 ≤ B`), then by `W4`
    (`ballCondExpect_increment_condMean_zero`) and `Real.cosh_le_exp_half_sq`,
    `ballCondExpect r₂ z (exp (t * ballIncrement r₁ r₂ z Φ)) W ≤ exp ((1 / 2) * B ^ 2 * t ^ 2)`
    at every `t : ℝ` and every configuration `W`. -/
theorem ballCondExpect_exp_ballIncrement_le_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ V : Link4D (cube4 M) → G, |ballIncrement G s β M r₁ r₂ z Φ V| ≤ B)
    (t : ℝ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      Real.exp ((1 / 2 : ℝ) * B ^ 2 * t ^ 2) := by
  have hinc_cont : Continuous (ballIncrement G s β M r₁ r₂ z Φ) :=
    continuous_ballIncrement G hs β r₁ r₂ z hΦ
  rcases hB.eq_or_lt with rfl | hBpos
  · have hzero : ∀ V : Link4D (cube4 M) → G,
        Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V) ≤
          1 + 0 * ballIncrement G s β M r₁ r₂ z Φ V :=
      fun V ↦ by
        have h0 : ballIncrement G s β M r₁ r₂ z Φ V = 0 := abs_nonpos_iff.mp (hbdd V)
        simp [h0]
    have hc₁ : Continuous (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) :=
      Real.continuous_exp.comp (continuous_const.mul hinc_cont)
    have hc₂ : Continuous (fun V ↦ 1 + 0 * ballIncrement G s β M r₁ r₂ z Φ V) :=
      continuous_const.add (continuous_const.mul hinc_cont)
    have hmono := ballCondExpect_mono G hs β (r := r₂) z hc₁ hc₂ hzero W
    rw [ballCondExpect_affine G hs β (r := r₂) z hinc_cont 1 0 W] at hmono
    simpa using hmono
  · have hBne : B ≠ 0 := hBpos.ne'
    have hpt : ∀ V : Link4D (cube4 M) → G,
        Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V) ≤
          Real.cosh (t * B) + (Real.sinh (t * B) / B) * ballIncrement G s β M r₁ r₂ z Φ V :=
      fun V ↦ by
        have hs_le : |ballIncrement G s β M r₁ r₂ z Φ V / B| ≤ 1 := by
          rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
          exact hbdd V
        have h1 := exp_mul_le_cosh_add_sinh_mul (y := t * B) hs_le
        have hy : (t * B) * (ballIncrement G s β M r₁ r₂ z Φ V / B) =
            t * ballIncrement G s β M r₁ r₂ z Φ V := by field_simp
        have hrhs : Real.cosh (t * B) +
              Real.sinh (t * B) * (ballIncrement G s β M r₁ r₂ z Φ V / B) =
            Real.cosh (t * B) + (Real.sinh (t * B) / B) * ballIncrement G s β M r₁ r₂ z Φ V := by
          ring
        rwa [hy, hrhs] at h1
    have hc₁ : Continuous (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) :=
      Real.continuous_exp.comp (continuous_const.mul hinc_cont)
    have hc₂ : Continuous (fun V ↦ Real.cosh (t * B) +
        (Real.sinh (t * B) / B) * ballIncrement G s β M r₁ r₂ z Φ V) :=
      continuous_const.add (continuous_const.mul hinc_cont)
    have hmono := ballCondExpect_mono G hs β (r := r₂) z hc₁ hc₂ hpt W
    rw [ballCondExpect_affine G hs β (r := r₂) z hinc_cont
      (Real.cosh (t * B)) (Real.sinh (t * B) / B) W] at hmono
    have hmean0 : ballCondExpect G s β M r₂ z (ballIncrement G s β M r₁ r₂ z Φ) W = 0 :=
      ballCondExpect_increment_condMean_zero G hs β hr z hΦ W
    rw [hmean0, mul_zero, add_zero] at hmono
    have hcosh := Real.cosh_le_exp_half_sq (t * B)
    have hsq : (t * B) ^ 2 / 2 = (1 / 2 : ℝ) * B ^ 2 * t ^ 2 := by ring
    rw [hsq] at hcosh
    exact hmono.trans hcosh

private lemma exp_signed_le_one_add_sum_Ico_add_tail (x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Real.exp x ≤ 1 + x + ∑ k ∈ Finset.Ico 2 n, |x| ^ k / (k.factorial : ℝ) +
      |x| ^ n / (n.factorial : ℝ) * Real.exp |x| := by
  have hsum_x : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hsum_abs : HasSum (fun k : ℕ ↦ |x| ^ k / (k.factorial : ℝ)) (Real.exp |x|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp |x|
  have hsplit_x := hsum_x.summable.sum_add_tsum_nat_add 2
  rw [hsum_x.tsum_eq] at hsplit_x
  have hsplit_abs := hsum_abs.summable.sum_add_tsum_nat_add 2
  rw [hsum_abs.tsum_eq] at hsplit_abs
  have hrange2_x : ∑ k ∈ Finset.range 2, x ^ k / (k.factorial : ℝ) = 1 + x := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hrange2_abs : ∑ k ∈ Finset.range 2, |x| ^ k / (k.factorial : ℝ) = 1 + |x| := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have htsum_le : (∑' i : ℕ, x ^ (i + 2) / ((i + 2).factorial : ℝ)) ≤
      ∑' i : ℕ, |x| ^ (i + 2) / ((i + 2).factorial : ℝ) := by
    refine ((summable_nat_add_iff 2).mpr hsum_x.summable).tsum_le_tsum (fun i ↦ ?_)
      ((summable_nat_add_iff 2).mpr hsum_abs.summable)
    have hfac : (0 : ℝ) ≤ ((i + 2).factorial : ℝ) := by positivity
    calc x ^ (i + 2) / ((i + 2).factorial : ℝ)
        ≤ |x ^ (i + 2)| / ((i + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) hfac
      _ = |x| ^ (i + 2) / ((i + 2).factorial : ℝ) := by rw [abs_pow]
  have hrem_le : Real.exp x - (1 + x) ≤ Real.exp |x| - (1 + |x|) := by
    linarith [hsplit_x, hsplit_abs, hrange2_x, hrange2_abs, htsum_le]
  have htail := exp_le_sum_range_add_tail (abs_nonneg x) n
  have hrange_split : ∑ k ∈ Finset.range n, |x| ^ k / (k.factorial : ℝ) =
      (1 + |x|) + ∑ k ∈ Finset.Ico 2 n, |x| ^ k / (k.factorial : ℝ) := by
    rw [← hrange2_abs, ← Finset.sum_range_add_sum_Ico _ hn]
  linarith

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ρ ^ j ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ h1ρ]
  have hid : (∑ j ∈ Finset.range m, ρ ^ j) * (1 - ρ) = 1 - ρ ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hid]
  have hpow : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
  linarith

/-- **`SH2`, first part (`ballCondExpect_exp_ballIncrement_le_of_bernstein_moments`).**
    Conditional Bernstein moment upgrade via `W4`: if `r₁ ≤ r₂`, `|Φ U| ≤ B_Φ` (`0 ≤ B_Φ`), and at
    fixed exterior `W` the shell increment satisfies
    `ballCondExpect r₂ z (|Δ| ^ k) W ≤ (k! / 2) * v ^ 2 * b ^ (k - 2)` for every `2 ≤ k`, then for
    every `t : ℝ` with `|t| * b < 1`,
    `ballCondExpect r₂ z (exp (t * Δ)) W ≤ 1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) ≤
      exp (t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)))`. -/
theorem ballCondExpect_exp_ballIncrement_le_of_bernstein_moments
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB₀ : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ)
    {v b t : ℝ} (_hv : 0 ≤ v) (hb : 0 ≤ b) (htb : |t| * b < 1)
    (W : Link4D (cube4 M) → G)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ballCondExpect G s β M r₂ z
        (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W ≤
          ((k.factorial : ℝ) / 2) * v ^ 2 * b ^ (k - 2)) :
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) ∧
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      Real.exp (t ^ 2 * v ^ 2 / (2 * (1 - |t| * b))) := by
  have h1tb : 0 < 1 - |t| * b := by linarith
  have hinc_cont : Continuous (ballIncrement G s β M r₁ r₂ z Φ) :=
    continuous_ballIncrement G hs β r₁ r₂ z hΦ
  have hinc_bdd : ∀ V : Link4D (cube4 M) → G,
      |ballIncrement G s β M r₁ r₂ z Φ V| ≤ 2 * B_Φ := fun V ↦ by
    unfold ballIncrement
    calc |ballCondExpect G s β M r₁ z Φ V - ballCondExpect G s β M r₂ z Φ V|
        ≤ |ballCondExpect G s β M r₁ z Φ V| + |ballCondExpect G s β M r₂ z Φ V| := abs_sub _ _
      _ ≤ B_Φ + B_Φ := add_le_add (abs_ballCondExpect_le G hs β M r₁ z hΦ hΦ_bdd V)
          (abs_ballCondExpect_le G hs β M r₂ z hΦ hΦ_bdd V)
      _ = 2 * B_Φ := by ring
  set M_x : ℝ := |t| * (2 * B_Φ)
  have hMx0 : 0 ≤ M_x := by dsimp [M_x]; positivity
  have hmean0 : ballCondExpect G s β M r₂ z (ballIncrement G s β M r₁ r₂ z Φ) W = 0 :=
    ballCondExpect_increment_condMean_zero G hs β hr z hΦ W
  have hcond_sum : ∀ (S : Finset ℕ) (f : ℕ → (Link4D (cube4 M) → G) → ℝ),
      (∀ k ∈ S, Continuous (f k)) →
      ballCondExpect G s β M r₂ z (fun V ↦ ∑ k ∈ S, f k V) W =
        ∑ k ∈ S, ballCondExpect G s β M r₂ z (f k) W := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : Link4D (cube4 M) → G ↦ (0 : ℝ)) =
          fun V ↦ 0 + 0 * ballIncrement G s β M r₁ r₂ z Φ V := by funext V; ring
      simp only [Finset.sum_empty]
      rw [h0, ballCondExpect_affine G hs β z hinc_cont 0 0 W]
      ring
    | insert a S' ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a S')
      have hfS' : Continuous (fun V ↦ ∑ k ∈ S', f k V) :=
        continuous_finsetSum S' fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      have heq : (fun V : Link4D (cube4 M) → G ↦ ∑ k ∈ insert a S', f k V) =
          fun V ↦ f a V - (- ∑ k ∈ S', f k V) := by
        funext V; rw [Finset.sum_insert ha]; ring
      have hneg_cont : Continuous (fun V ↦ - ∑ k ∈ S', f k V) := hfS'.neg
      have hneg : ballCondExpect G s β M r₂ z (fun V ↦ - ∑ k ∈ S', f k V) W =
          - ballCondExpect G s β M r₂ z (fun V ↦ ∑ k ∈ S', f k V) W := by
        have h1 : (fun V : Link4D (cube4 M) → G ↦ - ∑ k ∈ S', f k V) =
            fun V ↦ 0 + (-1) * ∑ k ∈ S', f k V := by funext V; ring
        rw [h1, ballCondExpect_affine G hs β (r := r₂) z hfS' 0 (-1) W]
        ring
      rw [heq, ballCondExpect_sub G hs β (r := r₂) z hfa hneg_cont W, hneg, Finset.sum_insert ha,
        ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]
      ring
  have hn_bound : ∀ m : ℕ,
      ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      (1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b))) +
        M_x ^ (m + 2) / ((m + 2).factorial : ℝ) * Real.exp M_x := by
    intro m
    set n : ℕ := m + 2
    have hn2 : 2 ≤ n := by omega
    have hfacn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    let tailC : ℝ := M_x ^ n / (n.factorial : ℝ) * Real.exp M_x
    have hpt : ∀ V : Link4D (cube4 M) → G,
        Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V) ≤
          (1 + t * ballIncrement G s β M r₁ r₂ z Φ V) +
            ((∑ k ∈ Finset.Ico 2 n,
              (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) +
              tailC) := fun V ↦ by
      have hx_le : |t * ballIncrement G s β M r₁ r₂ z Φ V| ≤ M_x := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hinc_bdd V) (abs_nonneg t)
      have h0 := exp_signed_le_one_add_sum_Ico_add_tail (t * ballIncrement G s β M r₁ r₂ z Φ V) hn2
      have hsum_eq : ∑ k ∈ Finset.Ico 2 n,
            |t * ballIncrement G s β M r₁ r₂ z Φ V| ^ k / (k.factorial : ℝ) =
          ∑ k ∈ Finset.Ico 2 n,
            (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, mul_pow]
        ring
      have htail_le : |t * ballIncrement G s β M r₁ r₂ z Φ V| ^ n / (n.factorial : ℝ) *
            Real.exp |t * ballIncrement G s β M r₁ r₂ z Φ V| ≤ tailC := by
        dsimp only [tailC]
        exact mul_le_mul
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx_le n) hfacn.le)
          (Real.exp_le_exp.mpr hx_le) (Real.exp_pos _).le
          (div_nonneg (pow_nonneg hMx0 n) hfacn.le)
      linarith
    have hcont_lin : Continuous (fun V : Link4D (cube4 M) → G ↦
        1 + t * ballIncrement G s β M r₁ r₂ z Φ V) :=
      continuous_const.add (continuous_const.mul hinc_cont)
    have hcont_k : ∀ k : ℕ, Continuous (fun V : Link4D (cube4 M) → G ↦
        (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) :=
      fun k ↦ continuous_const.mul (hinc_cont.abs.pow k)
    have hcont_sum : Continuous (fun V : Link4D (cube4 M) → G ↦
        ∑ k ∈ Finset.Ico 2 n,
          (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) :=
      continuous_finsetSum _ fun k _ ↦ hcont_k k
    have hcont_rhs : Continuous (fun V : Link4D (cube4 M) → G ↦
        (1 + t * ballIncrement G s β M r₁ r₂ z Φ V) +
          ((∑ k ∈ Finset.Ico 2 n,
            (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) + tailC)) :=
      hcont_lin.add (hcont_sum.add continuous_const)
    have hcont_exp : Continuous (fun V : Link4D (cube4 M) → G ↦
        Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) :=
      Real.continuous_exp.comp (continuous_const.mul hinc_cont)
    have hmono := ballCondExpect_mono G hs β (r := r₂) z hcont_exp hcont_rhs hpt W
    have hsplit1 : ballCondExpect G s β M r₂ z (fun V ↦
          (1 + t * ballIncrement G s β M r₁ r₂ z Φ V) +
            ((∑ k ∈ Finset.Ico 2 n,
              (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) +
              tailC)) W =
        1 + (∑ k ∈ Finset.Ico 2 n,
          (|t| ^ k / (k.factorial : ℝ)) *
            ballCondExpect G s β M r₂ z (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W) +
          tailC := by
      have hadd_sub : ∀ {F₁ F₂ : (Link4D (cube4 M) → G) → ℝ},
          Continuous F₁ → Continuous F₂ →
          ballCondExpect G s β M r₂ z (fun V ↦ F₁ V + F₂ V) W =
            ballCondExpect G s β M r₂ z F₁ W + ballCondExpect G s β M r₂ z F₂ W := by
        intro F₁ F₂ hc₁ hc₂
        have heq1 : (fun V ↦ F₁ V + F₂ V) = fun V ↦ F₁ V - (0 + (-1) * F₂ V) := by
          funext V; ring
        have hc_sub : Continuous (fun V ↦ 0 + (-1) * F₂ V) :=
          continuous_const.add (continuous_const.mul hc₂)
        rw [heq1, ballCondExpect_sub G hs β (r := r₂) z hc₁ hc_sub W,
          ballCondExpect_affine G hs β (r := r₂) z hc₂ 0 (-1) W]
        ring
      have hcont_tailC : Continuous (fun _ : Link4D (cube4 M) → G ↦ tailC) := continuous_const
      have hcont_sum_tail : Continuous (fun V : Link4D (cube4 M) → G ↦
          (∑ k ∈ Finset.Ico 2 n,
            (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) + tailC) :=
        hcont_sum.add hcont_tailC
      rw [hadd_sub hcont_lin hcont_sum_tail,
        ballCondExpect_affine G hs β (r := r₂) z hinc_cont 1 t W, hmean0,
        hadd_sub hcont_sum hcont_tailC, hcond_sum (Finset.Ico 2 n) _ (fun k _ ↦ hcont_k k)]
      have htc : ballCondExpect G s β M r₂ z (fun _ ↦ tailC) W = tailC := by
        have heqc : (fun _ : Link4D (cube4 M) → G ↦ tailC) =
            fun V ↦ tailC + 0 * ballIncrement G s β M r₁ r₂ z Φ V := by funext V; ring
        rw [heqc, ballCondExpect_affine G hs β (r := r₂) z hinc_cont tailC 0 W]
        ring
      have hpull : ∑ k ∈ Finset.Ico 2 n,
            ballCondExpect G s β M r₂ z
              (fun V ↦ (|t| ^ k / (k.factorial : ℝ)) *
                |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W =
          ∑ k ∈ Finset.Ico 2 n,
            (|t| ^ k / (k.factorial : ℝ)) *
              ballCondExpect G s β M r₂ z
                (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heqk : (fun V : Link4D (cube4 M) → G ↦
              (|t| ^ k / (k.factorial : ℝ)) * |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) =
            fun V ↦ 0 + (|t| ^ k / (k.factorial : ℝ)) *
              |ballIncrement G s β M r₁ r₂ z Φ V| ^ k := by funext V; ring
        have hpow_cont : Continuous (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) :=
          hinc_cont.abs.pow k
        rw [heqk, ballCondExpect_affine G hs β (r := r₂) z hpow_cont 0 _ W]
        ring
      rw [htc, hpull]
      ring
    rw [hsplit1] at hmono
    have hsum_le : ∑ k ∈ Finset.Ico 2 n,
          (|t| ^ k / (k.factorial : ℝ)) *
            ballCondExpect G s β M r₂ z (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W ≤
        t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) := by
      have hterm : ∀ k ∈ Finset.Ico 2 n,
          (|t| ^ k / (k.factorial : ℝ)) *
            ballCondExpect G s β M r₂ z (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W ≤
          (t ^ 2 * v ^ 2 / 2) * (|t| * b) ^ (k - 2) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hfack : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hm_k := mul_le_mul_of_nonneg_left (hmom k hk2)
          (div_nonneg (pow_nonneg (abs_nonneg t) k) hfack.le)
        refine hm_k.trans_eq ?_
        have hk_eq : k = (k - 2) + 2 := by omega
        have ht_split : |t| ^ k = |t| ^ (k - 2) * t ^ 2 := by
          conv_lhs => rw [hk_eq, pow_add |t| (k - 2) 2, sq_abs]
        have hfack_ne : (k.factorial : ℝ) ≠ 0 := hfack.ne'
        rw [ht_split, mul_pow]
        field_simp
      have hIco_gen : ∀ m₀ : ℕ,
          ∑ k ∈ Finset.Ico 2 (m₀ + 2), (t ^ 2 * v ^ 2 / 2) * (|t| * b) ^ (k - 2) =
            (t ^ 2 * v ^ 2 / 2) * ∑ j ∈ Finset.range m₀, (|t| * b) ^ j := fun m₀ ↦ by
        induction m₀ with
        | zero => simp
        | succ m' ih =>
          rw [show m' + 1 + 2 = (m' + 2) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ, mul_add]
          simp
      have hIco_shift : ∑ k ∈ Finset.Ico 2 n, (t ^ 2 * v ^ 2 / 2) * (|t| * b) ^ (k - 2) =
          (t ^ 2 * v ^ 2 / 2) * ∑ j ∈ Finset.range m, (|t| * b) ^ j := hIco_gen m
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [hIco_shift]
      calc (t ^ 2 * v ^ 2 / 2) * ∑ j ∈ Finset.range m, (|t| * b) ^ j
          ≤ (t ^ 2 * v ^ 2 / 2) * (1 / (1 - |t| * b)) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_le_inv_one_sub (mul_nonneg (abs_nonneg t) hb) htb m) (by positivity)
        _ = t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) := by rw [div_mul_div_comm, mul_one]
    dsimp only [tailC, n] at hmono
    linarith
  have htend0 : Tendsto (fun m : ℕ ↦
      M_x ^ (m + 2) / ((m + 2).factorial : ℝ) * Real.exp M_x) atTop (𝓝 0) := by
    have hbase : Tendsto (fun m : ℕ ↦ M_x ^ (m + 2) / ((m + 2).factorial : ℝ)) atTop (𝓝 0) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop M_x).comp (tendsto_add_atTop_nat 2)
    simpa only [zero_mul] using hbase.mul_const (Real.exp M_x)
  have htend : Tendsto (fun m : ℕ ↦
      (1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b))) +
        M_x ^ (m + 2) / ((m + 2).factorial : ℝ) * Real.exp M_x) atTop
      (𝓝 (1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add htend0
  have hfirst : ballCondExpect G s β M r₂ z
      (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
        1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hn_bound)
  refine ⟨hfirst, hfirst.trans ?_⟩
  linarith [Real.add_one_le_exp (t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)))]

/-- **`SH2`, second part (`ballCondExpect_exp_ballIncrement_le_of_bernstein_half`).** Under the
    same conditional Bernstein moments, whenever `|t| * b ≤ 1 / 2` we have
    `ballCondExpect r₂ z (exp (t * Δ)) W ≤ exp (v ^ 2 * t ^ 2)`. -/
theorem ballCondExpect_exp_ballIncrement_le_of_bernstein_half
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB₀ : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ)
    {v b t : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) (htb : |t| * b ≤ 1 / 2)
    (W : Link4D (cube4 M) → G)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ballCondExpect G s β M r₂ z
        (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W ≤
          ((k.factorial : ℝ) / 2) * v ^ 2 * b ^ (k - 2)) :
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      Real.exp (v ^ 2 * t ^ 2) := by
  have h1 := (ballCondExpect_exp_ballIncrement_le_of_bernstein_moments G hs β hr z hΦ hB₀ hΦ_bdd
    hv hb (by linarith : |t| * b < 1) W hmom).2
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hden : 1 ≤ 2 * (1 - |t| * b) := by linarith
  calc t ^ 2 * v ^ 2 / (2 * (1 - |t| * b))
      ≤ t ^ 2 * v ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
    _ = v ^ 2 * t ^ 2 := by ring

/-- **`SH3` (`ballCondExpect_exp_ballIncrement_le_of_poincare`).** Derivative-free conditional
    Bobkov–Ledoux exponential-Poincaré upgrade via `W4` and dyadic halving `u = t / 2 ^ k`: if at
    fixed exterior `W` and variance proxy `0 < v`, for every `|u| ≤ (Real.sqrt v)⁻¹`,
    `ballCondExpect r₂ z (exp (u * Δ)) W - (ballCondExpect r₂ z (exp ((u / 2) * Δ)) W) ^ 2 ≤
      (v / 4) * u ^ 2 * ballCondExpect r₂ z (exp (u * Δ)) W`,
    then `ballCondExpect r₂ z (exp (t * Δ)) W ≤ exp (v * t ^ 2)` for every
    `|t| ≤ (Real.sqrt v)⁻¹`. -/
theorem ballCondExpect_exp_ballIncrement_le_of_poincare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB₀ : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ)
    {v t : ℝ} (hv : 0 < v) (ht : |t| ≤ (Real.sqrt v)⁻¹)
    (W : Link4D (cube4 M) → G)
    (hpoinc : ∀ u : ℝ, |u| ≤ (Real.sqrt v)⁻¹ →
      ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (u * ballIncrement G s β M r₁ r₂ z Φ V)) W -
        (ballCondExpect G s β M r₂ z
          (fun V ↦ Real.exp ((u / 2) * ballIncrement G s β M r₁ r₂ z Φ V)) W) ^ 2 ≤
        (v / 4) * u ^ 2 * ballCondExpect G s β M r₂ z
          (fun V ↦ Real.exp (u * ballIncrement G s β M r₁ r₂ z Φ V)) W) :
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      Real.exp (v * t ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hvt2 : v * t ^ 2 ≤ 1 := by
    have hmul : |t| * Real.sqrt v ≤ 1 := by
      calc |t| * Real.sqrt v
          ≤ (Real.sqrt v)⁻¹ * Real.sqrt v := mul_le_mul_of_nonneg_right ht hsqrt_pos.le
        _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, sq_abs, Real.sq_sqrt hv.le] at hsq
    linarith
  let M_fn : ℝ → ℝ := fun u ↦ ballCondExpect G s β M r₂ z
    (fun V ↦ Real.exp (u * ballIncrement G s β M r₁ r₂ z Φ V)) W
  have hinc_cont : Continuous (ballIncrement G s β M r₁ r₂ z Φ) :=
    continuous_ballIncrement G hs β r₁ r₂ z hΦ
  have hM_nn : ∀ u : ℝ, 0 ≤ M_fn u := fun u ↦ by
    have h0 : ballCondExpect G s β M r₂ z (fun _ ↦ (0 : ℝ)) W = 0 := by
      have heq : (fun _ : Link4D (cube4 M) → G ↦ (0 : ℝ)) =
          fun V ↦ 0 + 0 * ballIncrement G s β M r₁ r₂ z Φ V := by funext V; ring
      rw [heq, ballCondExpect_affine G hs β (r := r₂) z hinc_cont 0 0 W]; ring
    have hexp_u : Continuous (fun V ↦ Real.exp (u * ballIncrement G s β M r₁ r₂ z Φ V)) :=
      Real.continuous_exp.comp (continuous_const.mul hinc_cont)
    rw [← h0]
    exact ballCondExpect_mono G hs β (r := r₂) z
      (show Continuous (fun _ : Link4D (cube4 M) → G ↦ (0 : ℝ)) from continuous_const)
      hexp_u (fun V ↦ (Real.exp_pos _).le) W
  have hstep : ∀ j : ℕ,
      M_fn (t / (2 : ℝ) ^ j) ≤
        Real.exp ((v / 2) * t ^ 2 * (1 / 4 : ℝ) ^ j) * M_fn (t / (2 : ℝ) ^ (j + 1)) ^ 2 := by
    intro j
    set u : ℝ := t / (2 : ℝ) ^ j
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hu_le : |u| ≤ (Real.sqrt v)⁻¹ := by
      dsimp [u]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
      exact (div_le_self (abs_nonneg t) h2j_ge1).trans ht
    have hp := hpoinc u hu_le
    have hu_half : u / 2 = t / (2 : ℝ) ^ (j + 1) := by
      dsimp [u]; rw [pow_succ]; ring
    change M_fn u - M_fn (u / 2) ^ 2 ≤ (v / 4) * u ^ 2 * M_fn u at hp
    rw [hu_half] at hp
    set x : ℝ := (v / 4) * u ^ 2
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx_quarter : x ≤ 1 / 4 := by
      have h4j : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hx_eq : x = (v * t ^ 2) / (4 * (4 : ℝ) ^ j) := by
        dsimp [x, u]
        have h24 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rw [div_pow, h24]
        ring
      rw [hx_eq, div_le_iff₀ (by positivity)]
      nlinarith
    have h1x : 0 < 1 - x := by linarith
    have hmul_le : (1 - x) * M_fn u ≤ M_fn (t / (2 : ℝ) ^ (j + 1)) ^ 2 := by linarith
    have hdiv_le : M_fn u ≤ (1 / (1 - x)) * M_fn (t / (2 : ℝ) ^ (j + 1)) ^ 2 := by
      rw [one_div, le_inv_mul_iff₀ h1x]
      exact hmul_le
    have hinv_exp : 1 / (1 - x) ≤ Real.exp (2 * x) := by
      have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
      have hlin : 1 / (1 - x) ≤ 1 + 2 * x := (div_le_iff₀ h1x).mpr (by linarith)
      exact hlin.trans (by linarith [Real.add_one_le_exp (2 * x)])
    have h2x_eq : 2 * x = (v / 2) * t ^ 2 * (1 / 4 : ℝ) ^ j := by
      dsimp [x, u]
      have h24 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      rw [div_pow, one_div_pow, h24]
      ring
    calc M_fn u
        ≤ (1 / (1 - x)) * M_fn (t / (2 : ℝ) ^ (j + 1)) ^ 2 := hdiv_le
      _ ≤ Real.exp (2 * x) * M_fn (t / (2 : ℝ) ^ (j + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_exp (sq_nonneg _)
      _ = Real.exp ((v / 2) * t ^ 2 * (1 / 4 : ℝ) ^ j) * M_fn (t / (2 : ℝ) ^ (j + 1)) ^ 2 := by
          rw [h2x_eq]
  have htele : ∀ K : ℕ,
      M_fn t ≤ Real.exp ((v / 2) * t ^ 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) *
        M_fn (t / (2 : ℝ) ^ K) ^ (2 ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hpow_step := pow_le_pow_left₀ (hM_nn _) (hstep K) (2 ^ K)
      rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul] at hpow_step
      have h2K1 : 2 * 2 ^ K = 2 ^ (K + 1) := by rw [pow_succ]; ring
      have hexp_K : ((2 ^ K : ℕ) : ℝ) * ((v / 2) * t ^ 2 * (1 / 4 : ℝ) ^ K) =
          (v / 2) * t ^ 2 * (1 / 2 : ℝ) ^ K := by
        push_cast
        have hratio : (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ K * ((v / 2) * t ^ 2 * (1 / 4 : ℝ) ^ K)
            = (v / 2) * t ^ 2 * ((2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K) := by ring
          _ = (v / 2) * t ^ 2 * (1 / 2 : ℝ) ^ K := by rw [hratio]
      rw [h2K1, hexp_K] at hpow_step
      refine ih.trans ?_
      calc Real.exp ((v / 2) * t ^ 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) *
              M_fn (t / (2 : ℝ) ^ K) ^ (2 ^ K)
          ≤ Real.exp ((v / 2) * t ^ 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) *
              (Real.exp ((v / 2) * t ^ 2 * (1 / 2 : ℝ) ^ K) *
                M_fn (t / (2 : ℝ) ^ (K + 1)) ^ (2 ^ (K + 1))) :=
            mul_le_mul_of_nonneg_left hpow_step (Real.exp_pos _).le
        _ = Real.exp ((v / 2) * t ^ 2 * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j) *
              M_fn (t / (2 : ℝ) ^ (K + 1)) ^ (2 ^ (K + 1)) := by
            rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
            congr 2; ring
  have hinc_bdd : ∀ V : Link4D (cube4 M) → G,
      |ballIncrement G s β M r₁ r₂ z Φ V| ≤ 2 * B_Φ := fun V ↦ by
    unfold ballIncrement
    calc |ballCondExpect G s β M r₁ z Φ V - ballCondExpect G s β M r₂ z Φ V|
        ≤ |ballCondExpect G s β M r₁ z Φ V| + |ballCondExpect G s β M r₂ z Φ V| := abs_sub _ _
      _ ≤ B_Φ + B_Φ := add_le_add (abs_ballCondExpect_le G hs β M r₁ z hΦ hΦ_bdd V)
          (abs_ballCondExpect_le G hs β M r₂ z hΦ hΦ_bdd V)
      _ = 2 * B_Φ := by ring
  set C_B : ℝ := 2 * B_Φ ^ 2 * t ^ 2 * Real.exp (2 * B_Φ * |t|)
  have hmean0 : ballCondExpect G s β M r₂ z (ballIncrement G s β M r₁ r₂ z Φ) W = 0 :=
    ballCondExpect_increment_condMean_zero G hs β hr z hΦ W
  have htail_K : ∀ K : ℕ, M_fn (t / (2 : ℝ) ^ K) ^ (2 ^ K) ≤
      Real.exp (C_B * (1 / 2 : ℝ) ^ K) := by
    intro K
    set u_K : ℝ := t / (2 : ℝ) ^ K
    have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hpt : ∀ V : Link4D (cube4 M) → G,
        Real.exp (u_K * ballIncrement G s β M r₁ r₂ z Φ V) ≤
          (1 + C_B * (1 / 4 : ℝ) ^ K) + u_K * ballIncrement G s β M r₁ r₂ z Φ V := fun V ↦ by
      have h0 := exp_signed_le_one_add_sum_Ico_add_tail
        (u_K * ballIncrement G s β M r₁ r₂ z Φ V) (le_refl 2)
      rw [Finset.Ico_self, Finset.sum_empty, add_zero] at h0
      have hx_le : |u_K * ballIncrement G s β M r₁ r₂ z Φ V| ≤
          (2 * B_Φ * |t|) / (2 : ℝ) ^ K := by
        dsimp [u_K]
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
        calc |t| / (2 : ℝ) ^ K * |ballIncrement G s β M r₁ r₂ z Φ V|
            ≤ |t| / (2 : ℝ) ^ K * (2 * B_Φ) :=
              mul_le_mul_of_nonneg_left (hinc_bdd V) (by positivity)
          _ = (2 * B_Φ * |t|) / (2 : ℝ) ^ K := by ring
      have hx_top : (2 * B_Φ * |t|) / (2 : ℝ) ^ K ≤ 2 * B_Φ * |t| :=
        div_le_self (by positivity) h2K_ge1
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfac2] at h0
      have hrem : |u_K * ballIncrement G s β M r₁ r₂ z Φ V| ^ 2 / 2 *
            Real.exp |u_K * ballIncrement G s β M r₁ r₂ z Φ V| ≤ C_B * (1 / 4 : ℝ) ^ K := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hx_le 2
        have h2 : Real.exp |u_K * ballIncrement G s β M r₁ r₂ z Φ V| ≤
            Real.exp (2 * B_Φ * |t|) := Real.exp_le_exp.mpr (hx_le.trans hx_top)
        calc |u_K * ballIncrement G s β M r₁ r₂ z Φ V| ^ 2 / 2 *
              Real.exp |u_K * ballIncrement G s β M r₁ r₂ z Φ V|
            ≤ ((2 * B_Φ * |t|) / (2 : ℝ) ^ K) ^ 2 / 2 * Real.exp (2 * B_Φ * |t|) :=
              mul_le_mul (div_le_div_of_nonneg_right h1 (by norm_num)) h2
                (Real.exp_pos _).le (by positivity)
          _ = C_B * (1 / 4 : ℝ) ^ K := by
              dsimp [C_B]
              have h24 : ((2 : ℝ) ^ K) ^ 2 = (4 : ℝ) ^ K := by
                rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
              rw [div_pow, mul_pow, sq_abs, one_div_pow, h24]
              ring
      linarith
    have hc₁ : Continuous (fun V ↦ Real.exp (u_K * ballIncrement G s β M r₁ r₂ z Φ V)) :=
      Real.continuous_exp.comp (continuous_const.mul hinc_cont)
    have hc₂ : Continuous (fun V ↦
        (1 + C_B * (1 / 4 : ℝ) ^ K) + u_K * ballIncrement G s β M r₁ r₂ z Φ V) :=
      continuous_const.add (continuous_const.mul hinc_cont)
    have hmono := ballCondExpect_mono G hs β (r := r₂) z hc₁ hc₂ hpt W
    rw [ballCondExpect_affine G hs β (r := r₂) z hinc_cont
      (1 + C_B * (1 / 4 : ℝ) ^ K) u_K W, hmean0, mul_zero, add_zero] at hmono
    have hexp_1 : M_fn u_K ≤ Real.exp (C_B * (1 / 4 : ℝ) ^ K) :=
      hmono.trans (by linarith [Real.add_one_le_exp (C_B * (1 / 4 : ℝ) ^ K)])
    have hpow := pow_le_pow_left₀ (hM_nn u_K) hexp_1 (2 ^ K)
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans_eq ?_
    congr 1
    push_cast
    have hratio : (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ K * (C_B * (1 / 4 : ℝ) ^ K)
        = C_B * ((2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K) := by ring
      _ = C_B * (1 / 2 : ℝ) ^ K := by rw [hratio]
  have hK_all : ∀ K : ℕ, M_fn t ≤ Real.exp (v * t ^ 2 + C_B * (1 / 2 : ℝ) ^ K) := fun K ↦ by
    have hsum_2 : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hg := geom_sum_le_inv_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) K
      norm_num at hg
      exact hg
    have hexp_sum : Real.exp ((v / 2) * t ^ 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) ≤
        Real.exp (v * t ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      calc (v / 2) * t ^ 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j
          ≤ (v / 2) * t ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_2 (by positivity)
        _ = v * t ^ 2 := by ring
    calc M_fn t
        ≤ Real.exp ((v / 2) * t ^ 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) *
            M_fn (t / (2 : ℝ) ^ K) ^ (2 ^ K) := htele K
      _ ≤ Real.exp (v * t ^ 2) * Real.exp (C_B * (1 / 2 : ℝ) ^ K) :=
          mul_le_mul hexp_sum (htail_K K) (pow_nonneg (hM_nn _) _) (Real.exp_pos _).le
      _ = Real.exp (v * t ^ 2 + C_B * (1 / 2 : ℝ) ^ K) := (Real.exp_add _ _).symm
  have htend : Tendsto (fun K : ℕ ↦ Real.exp (v * t ^ 2 + C_B * (1 / 2 : ℝ) ^ K))
      atTop (𝓝 (Real.exp (v * t ^ 2))) := by
    have h0 : Tendsto (fun K : ℕ ↦ C_B * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C_B
    have hadd : Tendsto (fun K : ℕ ↦ v * t ^ 2 + C_B * (1 / 2 : ℝ) ^ K) atTop
        (𝓝 (v * t ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact (Real.continuous_exp.tendsto _).comp hadd
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hK_all)

/-! ## Section 4 (`MM1`–`MM4`). Weighted reverse-martingale MGF and `256 / 255` dyadic cascade -/

/-- **`MM1`, general exterior-event form (`ymExpect4D_indicator_exp_weighted_ballIncrements_le`).**
    For any increasing sequence of ball radii `r 0 ≤ r 1 ≤ … ≤ r n`, deterministic shell weights
    `w : ℕ → ℝ`, continuous `H_out` reading only links outside `ballLinkPred M (r n) z`, and
    Borel-measurable shell events `E_sh j` (`j < n`) each reading only links outside
    `ballLinkPred M (r (j + 1)) z`: if on `W ∈ E_sh j`,
    `ballCondExpect (r (j + 1)) z (exp ((t * w j) * ballIncrement (r j) (r (j + 1)) z Φ)) W ≤
      exp (v j)`,
    then on the intersection `⋂ j ∈ Finset.range n, E_sh j`:
    `ymExpect4D ((⋂ j < n, E_sh j).indicator (exp (t * (H_out + ∑ j < n, w j * Δ_j)))) ≤
      exp (∑ j < n, v j) * ymExpect4D (exp (t * H_out))`. -/
theorem ymExpect4D_indicator_exp_weighted_ballIncrements_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    ∀ (n : ℕ) (r : ℕ → ℕ) (_hr : ∀ j < n, r j ≤ r (j + 1))
      (w v : ℕ → ℝ) (t : ℝ)
      (H_out : (Link4D (cube4 M) → G) → ℝ) (_hH_cont : Continuous H_out)
      (_hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r n) z e → U₁ e = U₂ e) →
          H_out U₁ = H_out U₂)
      (E_sh : ℕ → Set (Link4D (cube4 M) → G))
      (_hE_meas : ∀ j < n, MeasurableSet (E_sh j))
      (_hE_ext : ∀ j < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r (j + 1)) z e → U₁ e = U₂ e) →
          (U₁ ∈ E_sh j ↔ U₂ ∈ E_sh j))
      (_hshell : ∀ j < n, ∀ W ∈ E_sh j,
        ballCondExpect G s β M (r (j + 1)) z
          (fun V ↦ Real.exp ((t * w j) * ballIncrement G s β M (r j) (r (j + 1)) z Φ V)) W ≤
            Real.exp (v j)),
      ymExpect4D G s β (cube4 M)
          ((⋂ j ∈ Finset.range n, E_sh j).indicator
            (fun U ↦ Real.exp (t * (H_out U +
              ∑ j ∈ Finset.range n,
                w j * ballIncrement G s β M (r j) (r (j + 1)) z Φ U)))) ≤
        Real.exp (∑ j ∈ Finset.range n, v j) *
          ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U))
  | 0, _, _, _, _, t, H_out, hH_cont, _, _, _, _, _ => by
    simp only [Finset.range_zero, Finset.notMem_empty, Set.iInter_false, Set.iInter_univ,
      Set.indicator_univ, Finset.sum_empty, add_zero, Real.exp_zero, one_mul]
    exact le_refl _
  | n + 1, r, hr, w, v, t, H_out, hH_cont, hH_ext, E_sh, hE_meas, hE_ext, hshell => by
    have hmono_r : ∀ k m : ℕ, k ≤ m → m ≤ n + 1 → r k ≤ r m := by
      intro k m hkm hmn
      induction m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; exact le_refl _
      | succ m' ihm =>
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact le_refl _
        · exact (ihm (by omega) (by omega)).trans (hr m' (by omega))
    let E_all : Set (Link4D (cube4 M) → G) := ⋂ j ∈ Finset.range (n + 1), E_sh j
    let E_tail : Set (Link4D (cube4 M) → G) := ⋂ k ∈ Finset.range n, E_sh (k + 1)
    have hE_all_meas : MeasurableSet E_all :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦
        hE_meas j (Finset.mem_range.mp hj)
    have hE_tail_meas : MeasurableSet E_tail :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun k hk ↦
        hE_meas (k + 1) (by have := Finset.mem_range.mp hk; omega)
    have hE_all_ext1 : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r 1) z e → U₁ e = U₂ e) →
          (U₁ ∈ E_all ↔ U₂ ∈ E_all) := by
      intro U₁ U₂ hU
      simp only [E_all, Set.mem_iInter, Finset.mem_range]
      refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
      have hr1 : r 1 ≤ r (j + 1) := hmono_r 1 (j + 1) (by omega) (by omega)
      exact hE_ext j hj U₁ U₂ fun e he ↦ hU e fun h1 ↦ he (ballLinkPred_mono hr1 z h1)
    let S_tail : (Link4D (cube4 M) → G) → ℝ := fun U ↦ H_out U +
      ∑ k ∈ Finset.range n,
        w (k + 1) * ballIncrement G s β M (r (k + 1)) (r (k + 2)) z Φ U
    have hS_cont : Continuous S_tail :=
      hH_cont.add (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_ballIncrement G hs β _ _ z hΦ))
    have hG_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (t * S_tail U)) :=
      Real.continuous_exp.comp (continuous_const.mul hS_cont)
    have hG_ext1 : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r 1) z e → U₁ e = U₂ e) →
          Real.exp (t * S_tail U₁) = Real.exp (t * S_tail U₂) := by
      intro U₁ U₂ hU
      congr 1; congr 1
      dsimp only [S_tail]
      have hH_eq : H_out U₁ = H_out U₂ := hH_ext U₁ U₂ fun e he ↦
        hU e fun h1 ↦ he (ballLinkPred_mono (hmono_r 1 (n + 1) (by omega) le_rfl) z h1)
      have hsum_eq : (∑ k ∈ Finset.range n,
            w (k + 1) * ballIncrement G s β M (r (k + 1)) (r (k + 2)) z Φ U₁) =
          ∑ k ∈ Finset.range n,
            w (k + 1) * ballIncrement G s β M (r (k + 1)) (r (k + 2)) z Φ U₂ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        congr 1
        unfold ballIncrement
        have ha : ballCondExpect G s β M (r (k + 1)) z Φ U₁ =
            ballCondExpect G s β M (r (k + 1)) z Φ U₂ :=
          ballCondExpect_congr_exterior G s β z Φ fun e he ↦
            hU e fun h1 ↦ he (ballLinkPred_mono (hmono_r 1 (k + 1) (by omega) (by omega)) z h1)
        have hb : ballCondExpect G s β M (r (k + 2)) z Φ U₁ =
            ballCondExpect G s β M (r (k + 2)) z Φ U₂ :=
          ballCondExpect_congr_exterior G s β z Φ fun e he ↦
            hU e fun h1 ↦ he (ballLinkPred_mono (hmono_r 1 (k + 2) (by omega) (by omega)) z h1)
        rw [ha, hb]
      rw [hH_eq, hsum_eq]
    let Φ_0 : (Link4D (cube4 M) → G) → ℝ :=
      fun V ↦ Real.exp ((t * w 0) * ballIncrement G s β M (r 0) (r 1) z Φ V)
    have hΦ0_cont : Continuous Φ_0 :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_ballIncrement G hs β _ _ z hΦ))
    have hrew_prod : E_all.indicator (fun U ↦ Real.exp (t * (H_out U +
          ∑ j ∈ Finset.range (n + 1),
            w j * ballIncrement G s β M (r j) (r (j + 1)) z Φ U))) =
        fun U ↦ E_all.indicator (fun V ↦ Real.exp (t * S_tail V)) U * Φ_0 U := by
      funext U
      by_cases hU : U ∈ E_all
      · simp only [Set.indicator_of_mem hU, Φ_0, S_tail]
        rw [Finset.sum_range_succ', ← Real.exp_add]
        congr 1; ring
      · simp [hU]
    have htower := ymExpect4D_indicator_mul_ballCondExpect_eq G hs β (r := r 1) z
      hE_all_meas hE_all_ext1 hG_cont hΦ0_cont hG_ext1
    rw [show (⋂ j ∈ Finset.range (n + 1), E_sh j) = E_all from rfl, hrew_prod, htower]
    have hsub_tail : E_all ⊆ E_tail := fun U hU ↦ by
      simp only [E_all, E_tail, Set.mem_iInter, Finset.mem_range] at hU ⊢
      intro k hk
      exact hU (k + 1) (by omega)
    have hcond_cont := (continuous_ballCondExpect G hs β M (r 1) z hΦ0_cont).2
    have hrew_ind : (fun U ↦ E_all.indicator (fun V ↦ Real.exp (t * S_tail V)) U *
          ballCondExpect G s β M (r 1) z Φ_0 U) =
        E_all.indicator (fun U ↦ Real.exp (t * S_tail U) *
          ballCondExpect G s β M (r 1) z Φ_0 U) := by
      funext U; by_cases hU : U ∈ E_all <;> simp [hU]
    rw [hrew_ind]
    have hstep_le : ymExpect4D G s β (cube4 M)
          (E_all.indicator (fun U ↦ Real.exp (t * S_tail U) *
            ballCondExpect G s β M (r 1) z Φ_0 U)) ≤
        Real.exp (v 0) * ymExpect4D G s β (cube4 M)
          (E_tail.indicator (fun U ↦ Real.exp (t * S_tail U))) := by
      have hc₁ : Continuous (fun U ↦ Real.exp (t * S_tail U) *
          ballCondExpect G s β M (r 1) z Φ_0 U) := hG_cont.mul hcond_cont
      have hc₂ : Continuous (fun U ↦ Real.exp (v 0) * Real.exp (t * S_tail U)) :=
        continuous_const.mul hG_cont
      have hmono := ymExpect4D_indicator_mono G hs β (cube4 M) hE_all_meas hE_tail_meas hsub_tail
        hc₁ hc₂ (fun U _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (fun U hU ↦ by
          have hU0 : U ∈ E_sh 0 := by
            simp only [E_all, Set.mem_iInter, Finset.mem_range] at hU
            exact hU 0 (by omega)
          calc Real.exp (t * S_tail U) * ballCondExpect G s β M (r 1) z Φ_0 U
              ≤ Real.exp (t * S_tail U) * Real.exp (v 0) :=
                mul_le_mul_of_nonneg_left (hshell 0 (by omega) U hU0) (Real.exp_pos _).le
            _ = Real.exp (v 0) * Real.exp (t * S_tail U) := mul_comm _ _)
      have hconst_ind : E_tail.indicator (fun U ↦ Real.exp (v 0) * Real.exp (t * S_tail U)) =
          fun U ↦ Real.exp (v 0) * E_tail.indicator (fun V ↦ Real.exp (t * S_tail V)) U := by
        funext U; by_cases hU : U ∈ E_tail <;> simp [hU]
      rw [hconst_ind, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
        (Real.exp (v 0)) (E_tail.indicator (fun V ↦ Real.exp (t * S_tail V)))] at hmono
      exact hmono
    have hih := ymExpect4D_indicator_exp_weighted_ballIncrements_le G hs β z hΦ n
      (fun k ↦ r (k + 1)) (fun k hk ↦ hr (k + 1) (by omega))
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1)) t H_out hH_cont hH_ext
      (fun k ↦ E_sh (k + 1)) (fun k hk ↦ hE_meas (k + 1) (by omega))
      (fun k hk ↦ hE_ext (k + 1) (by omega)) (fun k hk ↦ hshell (k + 1) (by omega))
    refine hstep_le.trans ?_
    calc Real.exp (v 0) * ymExpect4D G s β (cube4 M)
            (E_tail.indicator (fun U ↦ Real.exp (t * S_tail U)))
        ≤ Real.exp (v 0) * (Real.exp (∑ k ∈ Finset.range n, v (k + 1)) *
            ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U))) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ Finset.range (n + 1), v j) *
            ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U)) := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ']
          congr 2; ring

/-- **`MM1`, unconditional specialization (`ymExpect4D_exp_weighted_ballIncrements_le`).**
    Specialising `E_sh j = Set.univ` gives the unconditional weighted reverse-martingale MGF bound
    under Wilson's measure. -/
theorem ymExpect4D_exp_weighted_ballIncrements_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M n : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (r : ℕ → ℕ) (hr : ∀ j < n, r j ≤ r (j + 1)) (w v : ℕ → ℝ) (t : ℝ)
    {H_out : (Link4D (cube4 M) → G) → ℝ} (hH_cont : Continuous H_out)
    (hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r n) z e → U₁ e = U₂ e) → H_out U₁ = H_out U₂)
    (hshell : ∀ j < n, ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (r (j + 1)) z
        (fun V ↦ Real.exp ((t * w j) * ballIncrement G s β M (r j) (r (j + 1)) z Φ V)) W ≤
          Real.exp (v j)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (H_out U +
          ∑ j ∈ Finset.range n, w j * ballIncrement G s β M (r j) (r (j + 1)) z Φ U))) ≤
      Real.exp (∑ j ∈ Finset.range n, v j) *
        ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U)) := by
  have h := ymExpect4D_indicator_exp_weighted_ballIncrements_le G hs β z hΦ n r hr w v t
    H_out hH_cont hH_ext (fun _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun j hj W _ ↦ hshell j hj W)
  have huniv : (⋂ _j ∈ Finset.range n, (Set.univ : Set (Link4D (cube4 M) → G))) = Set.univ := by
    ext U; simp
  rwa [huniv, Set.indicator_univ] at h

private lemma sum_ballIncrement_telescope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (r : ℕ → ℕ) (n : ℕ) (U : Link4D (cube4 M) → G) :
    ∑ j ∈ Finset.range n, ballIncrement G s β M (r j) (r (j + 1)) z Φ U =
      ballCondExpect G s β M (r 0) z Φ U - ballCondExpect G s β M (r n) z Φ U := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ballIncrement
    ring

/-- **`MM2`, first part (`ymExpect4D_azuma_hoeffding_ballCondExpect`).** Unconditional
    Azuma–Hoeffding bound on `ymExpect4D` over any radius chain `r 0 ≤ r 1 ≤ … ≤ r n` reaching
    the torus side `M ≤ r n` (`S1` eliminates the outer remainder identically). -/
theorem ymExpect4D_azuma_hoeffding_ballCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M n : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (r : ℕ → ℕ) (hr : ∀ j < n, r j ≤ r (j + 1)) (hMr : M ≤ r n)
    (B : ℕ → ℝ) (hB0 : ∀ j < n, 0 ≤ B j)
    (hbdd : ∀ j < n, ∀ V : Link4D (cube4 M) → G,
      |ballIncrement G s β M (r j) (r (j + 1)) z Φ V| ≤ B j)
    (t : ℝ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M (r 0) z Φ U -
          ymExpect4D G s β (cube4 M) Φ))) ≤
      Real.exp ((1 / 2 : ℝ) * (∑ j ∈ Finset.range n, (B j) ^ 2) * t ^ 2) := by
  have h1 := ymExpect4D_exp_weighted_ballIncrements_le G hs β (n := n) z hΦ r hr
    (fun _ ↦ 1) (fun j ↦ (1 / 2 : ℝ) * (B j) ^ 2 * t ^ 2) t
    (H_out := fun _ ↦ 0) continuous_const (fun _ _ _ ↦ rfl)
    (fun j hj W ↦ by
      simpa only [mul_one] using ballCondExpect_exp_ballIncrement_le_of_bdd G hs β (hr j hj) z hΦ
        (hB0 j hj) (hbdd j hj) t W)
  have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (t * (0 + ∑ j ∈ Finset.range n,
          1 * ballIncrement G s β M (r j) (r (j + 1)) z Φ U))) =
      fun U ↦ Real.exp (t * (ballCondExpect G s β M (r 0) z Φ U -
        ymExpect4D G s β (cube4 M) Φ)) := by
    funext U
    simp only [one_mul, zero_add]
    rw [sum_ballIncrement_telescope, ballCondExpect_eq_ymExpect4D_of_side_le G hs β hMr z hΦ U]
  have hrhs : Real.exp (∑ j ∈ Finset.range n, (1 / 2 : ℝ) * (B j) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M) (fun _ ↦ Real.exp (t * 0)) =
      Real.exp ((1 / 2 : ℝ) * (∑ j ∈ Finset.range n, (B j) ^ 2) * t ^ 2) := by
    simp only [mul_zero, Real.exp_zero]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1, mul_one]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
  rwa [hfun, hrhs] at h1

/-- **`MM2`, second part (`ymExpect4D_indicator_exp_annulusCondCentred_of_unit_shells`).**
    Direct `[R, 2 * R]` Abel-weighted unit-shell factorization of `annulusCondCentred R ψ z` on
    exterior shell events via `Z1`, preserving the `(j + 1) / R` annulus smoothing weights. -/
theorem ymExpect4D_indicator_exp_annulusCondCentred_of_unit_shells
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z))
    (E_unit : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ j < R, MeasurableSet (E_unit j))
    (hE_ext : ∀ j < R, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + (j + 1)) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_unit j ↔ U₂ ∈ E_unit j))
    (v : ℕ → ℝ) (t : ℝ)
    (hshell : ∀ j < R, ∀ W ∈ E_unit j,
      ballCondExpect G s β M (R + (j + 1)) z
        (fun V ↦ Real.exp ((t * (((j : ℝ) + 1) / (R : ℝ))) *
          ballIncrement G s β M (R + j) (R + (j + 1)) z (ψ z) V)) W ≤
          Real.exp (v j)) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range R, E_unit j).indicator
          (fun U ↦ Real.exp (t * annulusCondCentred G s β M R ψ z U))) ≤
      Real.exp (∑ j ∈ Finset.range R, v j) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M (R + R) z (ψ z) U -
            fieldMean s β (cube4 M) ψ))) := by
  let H_out : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M (R + R) z (ψ z) U - fieldMean s β (cube4 M) ψ
  have hH_cont : Continuous H_out :=
    (continuous_ballCondExpect G hs β M (R + R) z hψ).2.sub continuous_const
  have hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + R) z e → U₁ e = U₂ e) →
        H_out U₁ = H_out U₂ := fun U₁ U₂ hU ↦ by
    dsimp only [H_out]
    rw [ballCondExpect_congr_exterior G s β z (ψ z) hU]
  have h1 := ymExpect4D_indicator_exp_weighted_ballIncrements_le G hs β z hψ R
    (fun j ↦ R + j) (fun j _ ↦ by omega)
    (fun j ↦ ((j : ℝ) + 1) / (R : ℝ)) v t H_out hH_cont hH_ext E_unit hE_meas hE_ext hshell
  have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (t * (H_out U + ∑ j ∈ Finset.range R,
          (((j : ℝ) + 1) / (R : ℝ)) *
            ballIncrement G s β M (R + j) (R + (j + 1)) z (ψ z) U))) =
      fun U ↦ Real.exp (t * annulusCondCentred G s β M R ψ z U) := by
    funext U
    congr 1; congr 1
    rw [annulusCondCentred_eq_outer_add_weighted_increments G s β hR ψ z U,
      Fin.sum_univ_eq_sum_range
        (fun j ↦ ((j : ℝ) + 1) / (R : ℝ) *
          (ballCondExpect G s β M (R + j) z (ψ z) U -
            ballCondExpect G s β M (R + (j + 1)) z (ψ z) U)) R]
    rfl
  rwa [hfun] at h1

private lemma exists_cutoff_le_two_pow_mul {R : ℕ} (hR : 1 ≤ R) (R_cut : ℕ) :
    ∃ K : ℕ, R_cut ≤ 2 ^ K * R := by
  refine ⟨R_cut, ?_⟩
  have h1 : R_cut ≤ 2 ^ R_cut := le_of_lt R_cut.lt_two_pow_self
  calc R_cut ≤ 2 ^ R_cut * 1 := by omega
    _ ≤ 2 ^ R_cut * R := Nat.mul_le_mul_left _ hR

/-- Minimal number of dyadic doublings `K` needed for `R_cut ≤ 2 ^ K * R` (`1 ≤ R`). Every index
    `j < dyadicStepsTo R hR R_cut` satisfies `R ≤ 2 ^ j * R < R_cut`. -/
def dyadicStepsTo (R : ℕ) (hR : 1 ≤ R) (R_cut : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cutoff_le_two_pow_mul hR R_cut)

lemma cutoff_le_two_pow_dyadicStepsTo {R : ℕ} (hR : 1 ≤ R) (R_cut : ℕ) :
    R_cut ≤ 2 ^ dyadicStepsTo R hR R_cut * R := by
  classical
  unfold dyadicStepsTo
  exact Nat.find_spec (exists_cutoff_le_two_pow_mul hR R_cut)

lemma two_pow_lt_cutoff_of_lt_dyadicStepsTo {R : ℕ} (hR : 1 ≤ R) {R_cut j : ℕ}
    (hj : j < dyadicStepsTo R hR R_cut) :
    2 ^ j * R < R_cut := by
  classical
  unfold dyadicStepsTo at hj
  exact not_le.mp (Nat.find_min (exists_cutoff_le_two_pow_mul hR R_cut) hj)

/-- **`MM3`, general UV-cutoff form (`ymExpect4D_indicator_dyadic_shell_mgf_to_cutoff`).**
    Self-similar `256 / 255` dyadic shell cascade from `R` (`1 ≤ R`) up to any cutoff `R_cut` on
    the intersection of Borel-measurable exterior shell events `E_sh (2 ^ j * R)` (`j <
    dyadicStepsTo R hR R_cut`), visiting ONLY dyadic shells with `R ≤ r < R_cut`. -/
theorem ymExpect4D_indicator_dyadic_shell_mgf_to_cutoff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R_cut : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c C_sh t : ℝ)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < R_cut → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ V)) W ≤
          Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2)) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR R_cut), E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R_cut z Φ U - c))) := by
  set K : ℕ := dyadicStepsTo R hR R_cut
  let r : ℕ → ℕ := fun j ↦ 2 ^ j * R
  have hr_step : ∀ j : ℕ, r (j + 1) = 2 * r j := fun j ↦ by
    dsimp [r]; rw [pow_succ]; ring
  have hr_mono : ∀ j < K, r j ≤ r (j + 1) := fun j _ ↦ by
    rw [hr_step]; omega
  have hr_ge : ∀ j : ℕ, R ≤ r j := fun j ↦ by
    dsimp [r]
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    calc R = 1 * R := (one_mul R).symm
      _ ≤ 2 ^ j * R := Nat.mul_le_mul_right R h2j
  have hr_lt : ∀ j < K, r j < R_cut := fun j hj ↦
    two_pow_lt_cutoff_of_lt_dyadicStepsTo hR hj
  let H_out : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M (r K) z Φ U - c
  have hH_cont : Continuous H_out :=
    (continuous_ballCondExpect G hs β M (r K) z hΦ).2.sub continuous_const
  have hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r K) z e → U₁ e = U₂ e) →
        H_out U₁ = H_out U₂ := fun U₁ U₂ hU ↦ by
    dsimp only [H_out]
    rw [ballCondExpect_congr_exterior G s β z Φ hU]
  let v : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * (C_sh / (r j : ℝ) ^ 4) ^ 2 * t ^ 2
  have h1 := ymExpect4D_indicator_exp_weighted_ballIncrements_le G hs β z hΦ K r hr_mono
    (fun _ ↦ 1) v t H_out hH_cont hH_ext (fun j ↦ E_sh (r j))
    (fun j hj ↦ hE_meas (r j) (hr_ge j) (hr_lt j hj))
    (fun j hj U₁ U₂ hU ↦ by
      rw [hr_step j] at hU
      exact hE_ext (r j) (hr_ge j) (hr_lt j hj) U₁ U₂ hU)
    (fun j hj W hW ↦ by
      rw [hr_step j]
      simpa only [mul_one] using hshell (r j) (hr_ge j) (hr_lt j hj) W hW)
  have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (t * (H_out U + ∑ j ∈ Finset.range K,
          1 * ballIncrement G s β M (r j) (r (j + 1)) z Φ U))) =
      fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)) := by
    funext U
    simp only [one_mul]
    rw [sum_ballIncrement_telescope]
    dsimp only [H_out, r]
    simp only [pow_zero, one_mul]
    congr 1; ring
  rw [hfun] at h1
  have hsum_v : ∑ j ∈ Finset.range K, v j ≤
      (256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2 := by
    have hv_eq : ∀ j : ℕ, v j =
        ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) * (1 / 256 : ℝ) ^ j := fun j ↦ by
      dsimp only [v, r]
      push_cast
      rw [mul_pow, div_pow, div_pow, mul_pow, one_div_pow]
      have h256 : (((2 : ℝ) ^ j) ^ 4) ^ 2 = (256 : ℝ) ^ j := by
        rw [← pow_mul, ← pow_mul]
        have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
        rw [show j * (4 * 2) = 8 * j by ring, pow_mul, h28]
      rw [h256]
      ring
    simp_rw [hv_eq, ← Finset.mul_sum]
    have hg := geom_sum_le_inv_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 256)
      (by norm_num : (1 / 256 : ℝ) < 1) K
    have h255 : (1 : ℝ) / (1 - 1 / 256) = 256 / 255 := by norm_num
    rw [h255] at hg
    calc ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
          ∑ j ∈ Finset.range K, (1 / 256 : ℝ) ^ j
        ≤ ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) * (256 / 255) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2 := by ring
  have hcut_anti : ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R_cut z Φ U - c))) :=
    ymExpect4D_exp_ballCondExpect_sub_const_anti G hs β
      (cutoff_le_two_pow_dyadicStepsTo hR R_cut) z hΦ c t
  have hcut_nn : 0 ≤ ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β (cube4 M)
      fun U ↦ (Real.exp_pos _).le
  exact h1.trans (mul_le_mul (Real.exp_le_exp.mpr hsum_v) hcut_anti hcut_nn (Real.exp_pos _).le)

/-- **`MM3`, full-torus closure (`ymExpect4D_indicator_dyadic_shell_mgf`).** Taking `R_cut = M`
    and `c = ymExpect4D Φ`, `S1` makes `ballCondExpect M z Φ = ymExpect4D Φ` identically, so the
    outer factor is `1`. -/
theorem ymExpect4D_indicator_dyadic_shell_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (C_sh t : ℝ)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ V)) W ≤
          Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2)) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M), E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U -
            ymExpect4D G s β (cube4 M) Φ)))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) := by
  have h1 := ymExpect4D_indicator_dyadic_shell_mgf_to_cutoff G hs β (R_cut := M) hR z hΦ
    (ymExpect4D G s β (cube4 M) Φ) C_sh t E_sh hE_meas hE_ext hshell
  have hM_one : ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (t * (ballCondExpect G s β M M z Φ U -
        ymExpect4D G s β (cube4 M) Φ))) = 1 := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
          Real.exp (t * (ballCondExpect G s β M M z Φ U - ymExpect4D G s β (cube4 M) Φ))) =
        fun _ ↦ 1 := by
      funext U
      rw [ballCondExpect_eq_ymExpect4D_of_side_le G hs β (le_refl M) z hΦ U, sub_self, mul_zero,
        Real.exp_zero]
    rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1]
  rwa [hM_one, mul_one] at h1

/-- **`MM3`, unconditional specialization (`ymExpect4D_dyadic_shell_mgf`).** -/
theorem ymExpect4D_dyadic_shell_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (C_sh t : ℝ)
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (2 * r) z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ V)) W ≤
          Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U -
          ymExpect4D G s β (cube4 M) Φ))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) := by
  have h := ymExpect4D_indicator_dyadic_shell_mgf G hs β hR z hΦ C_sh t
    (fun _ ↦ Set.univ) (fun _ _ _ ↦ MeasurableSet.univ) (fun _ _ _ _ _ _ ↦ Iff.rfl)
    (fun r hr1 hr2 W _ ↦ hshell r hr1 hr2 W)
  have huniv : (⋂ _j ∈ Finset.range (dyadicStepsTo R hR M),
      (Set.univ : Set (Link4D (cube4 M) → G))) = Set.univ := by ext U; simp
  rwa [huniv, Set.indicator_univ] at h

/-- **`MM4`, arithmetic pin (`two_mul_exp_128_div_255_le_four`).** Pure-algebra proof via
    `Real.add_one_le_exp (-(64 / 255))` that `2 * exp (128 / 255) ≤ 4`. -/
theorem two_mul_exp_128_div_255_le_four : 2 * Real.exp (128 / 255 : ℝ) ≤ 4 := by
  have h1 := Real.add_one_le_exp (-(64 / 255 : ℝ))
  have h191 : (191 / 255 : ℝ) ≤ Real.exp (-(64 / 255 : ℝ)) := by linarith
  have hexp_pos : 0 < Real.exp (64 / 255 : ℝ) := Real.exp_pos _
  have hmul : (191 / 255 : ℝ) * Real.exp (64 / 255 : ℝ) ≤ 1 := by
    calc (191 / 255 : ℝ) * Real.exp (64 / 255 : ℝ)
        ≤ Real.exp (-(64 / 255 : ℝ)) * Real.exp (64 / 255 : ℝ) :=
          mul_le_mul_of_nonneg_right h191 hexp_pos.le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have h64 : Real.exp (64 / 255 : ℝ) ≤ 255 / 191 := by linarith
  have h128 : Real.exp (128 / 255 : ℝ) = Real.exp (64 / 255 : ℝ) * Real.exp (64 / 255 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hsq : Real.exp (128 / 255 : ℝ) ≤ (255 / 191 : ℝ) * (255 / 191 : ℝ) := by
    rw [h128]
    exact mul_le_mul h64 h64 hexp_pos.le (by norm_num)
  linarith [show (2 : ℝ) * ((255 / 191 : ℝ) * (255 / 191 : ℝ)) ≤ 4 by norm_num]

/-- **`MM4`, two-sided exponential bound (`ymExpect4D_exp_abs_of_dyadic_shell_events`).**
    For `0 ≤ a` with `a * C_sh ≤ R ^ 4`, splitting across `E_all := ⋂ j < dyadicStepsTo R hR M,
    E_sh (2 ^ j * R)` bounds `ymExpect4D (exp (a * |κ_R - ymExpect4D Φ|)) ≤ 4 + M_bad`, where
    `M_bad` bounds the complement integral on `E_allᶜ`. -/
theorem ymExpect4D_exp_abs_of_dyadic_shell_events
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {C_sh a M_bad : ℝ} (hC_sh : 0 ≤ C_sh) (ha : 0 ≤ a) (haC : a * C_sh ≤ (R : ℝ) ^ 4)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ E_sh r,
        ballCondExpect G s β M (2 * r) z
          (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2))
    (hbad : ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M), E_sh (2 ^ j * R))ᶜ.indicator
          (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z Φ U -
            ymExpect4D G s β (cube4 M) Φ|))) ≤ M_bad) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z Φ U -
          ymExpect4D G s β (cube4 M) Φ|)) ≤ 4 + M_bad := by
  let E_all : Set (Link4D (cube4 M) → G) :=
    ⋂ j ∈ Finset.range (dyadicStepsTo R hR M), E_sh (2 ^ j * R)
  have hE_all_meas : MeasurableSet E_all :=
    MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hge : R ≤ 2 ^ j * R := by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        calc R = 1 * R := (one_mul R).symm
          _ ≤ 2 ^ j * R := Nat.mul_le_mul_right R h2j
      exact hE_meas _ hge (two_pow_lt_cutoff_of_lt_dyadicStepsTo hR hj')
  let X : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M R z Φ U - ymExpect4D G s β (cube4 M) Φ
  have hX_cont : Continuous X :=
    (continuous_ballCondExpect G hs β M R z hΦ).2.sub continuous_const
  have hexp_abs : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (a * |X U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
  have hexp_pos_X : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (a * X U)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_cont)
  have hexp_neg_X : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp ((-a) * X U)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_cont)
  have ht_pos : ∀ r : ℕ, R ≤ r → |a| * C_sh ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
    rw [abs_of_nonneg ha]
    have hRr : (R : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hr) 4
    exact haC.trans hRr
  have ht_neg : ∀ r : ℕ, R ≤ r → |-a| * C_sh ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
    rw [abs_neg]; exact ht_pos r hr
  have hpos_bd := ymExpect4D_indicator_dyadic_shell_mgf G hs β hR z hΦ C_sh a E_sh hE_meas hE_ext
    (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_pos r hr1) W hW)
  have hneg_bd := ymExpect4D_indicator_dyadic_shell_mgf G hs β hR z hΦ C_sh (-a) E_sh hE_meas
    hE_ext (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_neg r hr1) W hW)
  have hR_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by exact_mod_cast hR) 4
  have hprod_le1 : (C_sh / (R : ℝ) ^ 4) ^ 2 * a ^ 2 ≤ 1 := by
    have hdiv : (C_sh * a) / (R : ℝ) ^ 4 ≤ 1 :=
      (div_le_one hR_pos).mpr (by linarith [haC])
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    rw [one_pow] at hsq
    refine (le_of_eq ?_).trans hsq
    rw [div_pow, div_pow, mul_pow]
    ring
  have hexp_pos_128 :
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * a ^ 2) ≤
        Real.exp (128 / 255 : ℝ) := by
    refine Real.exp_le_exp.mpr ?_
    calc (256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * a ^ 2
        = (128 / 255 : ℝ) * ((C_sh / (R : ℝ) ^ 4) ^ 2 * a ^ 2) := by ring
      _ ≤ (128 / 255 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (by norm_num)
      _ = 128 / 255 := mul_one _
  have hneg_sq : (-a) ^ 2 = a ^ 2 := by ring
  rw [hneg_sq] at hneg_bd
  have hind_le : ymExpect4D G s β (cube4 M)
      (E_all.indicator (fun U ↦ Real.exp (a * |X U|))) ≤ 4 := by
    have hpt_sum : ∀ U ∈ E_all,
        Real.exp (a * |X U|) ≤ Real.exp (a * X U) + Real.exp ((-a) * X U) := fun U _ ↦ by
      rcases le_or_gt 0 (X U) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.exp_pos ((-a) * X U)]
      · rw [abs_of_neg h0, show a * (-X U) = (-a) * X U by ring]
        linarith [Real.exp_pos (a * X U)]
    have hexp_sum_cont : Continuous (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) :=
      hexp_pos_X.add hexp_neg_X
    have hmono := ymExpect4D_indicator_mono G hs β (cube4 M) hE_all_meas hE_all_meas
      (Set.Subset.refl E_all) hexp_abs hexp_sum_cont
      (fun U _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hpt_sum
    have hind_add : E_all.indicator (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) =
        fun U ↦ E_all.indicator (fun V ↦ Real.exp (a * X V)) U +
          E_all.indicator (fun V ↦ Real.exp ((-a) * X V)) U := by
      funext U; by_cases hU : U ∈ E_all <;> simp [hU]
    have hsum_int : ymExpect4D G s β (cube4 M)
          (fun U ↦ E_all.indicator (fun V ↦ Real.exp (a * X V)) U +
            E_all.indicator (fun V ↦ Real.exp ((-a) * X V)) U) =
        ymExpect4D G s β (cube4 M) (E_all.indicator (fun V ↦ Real.exp (a * X V))) +
          ymExpect4D G s β (cube4 M) (E_all.indicator (fun V ↦ Real.exp ((-a) * X V))) := by
      have hw1 := (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β (cube4 M)
        hexp_pos_X).indicator hE_all_meas
      have hw2 := (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β (cube4 M)
        hexp_neg_X).indicator hE_all_meas
      unfold ymExpect4D
      rw [← add_div]
      congr 1
      have hpt : (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U *
            (E_all.indicator (fun V ↦ Real.exp (a * X V)) U +
              E_all.indicator (fun V ↦ Real.exp ((-a) * X V)) U)) =
          fun U ↦ E_all.indicator (fun V ↦ wilsonBoltzmann4D s β V * Real.exp (a * X V)) U +
            E_all.indicator (fun V ↦ wilsonBoltzmann4D s β V * Real.exp ((-a) * X V)) U := by
        funext U; by_cases hU : U ∈ E_all <;> simp [hU, mul_add]
      have h1 : (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U *
            E_all.indicator (fun V ↦ Real.exp (a * X V)) U) =
          E_all.indicator (fun V ↦ wilsonBoltzmann4D s β V * Real.exp (a * X V)) := by
        funext U; by_cases hU : U ∈ E_all <;> simp [hU]
      have h2 : (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U *
            E_all.indicator (fun V ↦ Real.exp ((-a) * X V)) U) =
          E_all.indicator (fun V ↦ wilsonBoltzmann4D s β V * Real.exp ((-a) * X V)) := by
        funext U; by_cases hU : U ∈ E_all <;> simp [hU]
      rw [hpt, h1, h2]
      exact integral_add hw1 hw2
    rw [hind_add, hsum_int] at hmono
    have hpos_4 := hpos_bd.trans hexp_pos_128
    have hneg_4 := hneg_bd.trans hexp_pos_128
    linarith [two_mul_exp_128_div_255_le_four]
  rw [ymExpect4D_eq_indicator_add_compl G hs β (cube4 M) hE_all_meas hexp_abs]
  exact add_le_add hind_le hbad

/-- **`MM4`, all-order factorial moments (`ymExpect4D_allOrderMoments_of_dyadic_shell_events`).**
    Evaluating `ymExpect4D_exp_abs_of_dyadic_shell_events` at `a = C_sh⁻¹ * R ^ 4` (`0 < C_sh`)
    yields `(4 + M_bad) * C_sh ^ k * k! * (R⁻¹) ^ (4 * k)` bounds at EVERY order `k : ℕ`. -/
theorem ymExpect4D_allOrderMoments_of_dyadic_shell_events
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {C_sh M_bad : ℝ} (hC_sh : 0 < C_sh) (_hM_bad : 0 ≤ M_bad)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ E_sh r,
        ballCondExpect G s β M (2 * r) z
          (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2))
    (hbad : ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M), E_sh (2 ^ j * R))ᶜ.indicator
          (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) * |ballCondExpect G s β M R z Φ U -
            ymExpect4D G s β (cube4 M) Φ|))) ≤ M_bad)
    (k : ℕ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M R z Φ U - ymExpect4D G s β (cube4 M) Φ| ^ k) ≤
      (4 + M_bad) * C_sh ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
  set a : ℝ := C_sh⁻¹ * (R : ℝ) ^ 4
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have ha_pos : 0 < a := mul_pos (inv_pos.mpr hC_sh) (pow_pos hR_pos 4)
  have haC : a * C_sh ≤ (R : ℝ) ^ 4 := by
    dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hC_sh.ne', one_mul]
  have hexp_bd := ymExpect4D_exp_abs_of_dyadic_shell_events G hs β hR z hΦ hC_sh.le ha_pos.le
    haC E_sh hE_meas hE_ext hshell hbad
  let X : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M R z Φ U - ymExpect4D G s β (cube4 M) Φ
  have hX_cont : Continuous X :=
    (continuous_ballCondExpect G hs β M R z hΦ).2.sub continuous_const
  have hfack : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpt : ∀ U : Link4D (cube4 M) → G,
      (a ^ k / (k.factorial : ℝ)) * |X U| ^ k ≤ Real.exp (a * |X U|) := fun U ↦ by
    have hp := Real.pow_div_factorial_le_exp (a * |X U|) (mul_nonneg ha_pos.le (abs_nonneg _)) k
    have heq : (a * |X U|) ^ k / (k.factorial : ℝ) =
        (a ^ k / (k.factorial : ℝ)) * |X U| ^ k := by rw [mul_pow]; ring
    rwa [← heq]
  have hc₁ : Continuous (fun U ↦ (a ^ k / (k.factorial : ℝ)) * |X U| ^ k) :=
    continuous_const.mul (hX_cont.abs.pow k)
  have hc₂ : Continuous (fun U ↦ Real.exp (a * |X U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
  have hmono := (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    hc₁ hc₂ hpt).trans hexp_bd
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
    (a ^ k / (k.factorial : ℝ)) (fun U ↦ |X U| ^ k)] at hmono
  have hinv_pos : 0 < (k.factorial : ℝ) / a ^ k := div_pos hfack (pow_pos ha_pos k)
  have hmul := mul_le_mul_of_nonneg_left hmono hinv_pos.le
  have hlhs : ((k.factorial : ℝ) / a ^ k) *
      ((a ^ k / (k.factorial : ℝ)) * ymExpect4D G s β (cube4 M) (fun U ↦ |X U| ^ k)) =
      ymExpect4D G s β (cube4 M) (fun U ↦ |X U| ^ k) := by
    have ha_ne : a ^ k ≠ 0 := (pow_pos ha_pos k).ne'
    have hf_ne : (k.factorial : ℝ) ≠ 0 := hfack.ne'
    field_simp
  have hrhs : ((k.factorial : ℝ) / a ^ k) * (4 + M_bad) =
      (4 + M_bad) * C_sh ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
    have ha_inv : (a ^ k)⁻¹ = C_sh ^ k * ((R : ℝ)⁻¹) ^ (4 * k) := by
      dsimp [a]
      rw [mul_pow, mul_inv, inv_pow, inv_inv, ← pow_mul, inv_pow]
    rw [div_eq_mul_inv, ha_inv]
    ring
  rwa [hlhs, hrhs] at hmul

/-! ## Section 5 (`W2A1`–`W2A3`). Shrinking `ColdPairSpanningCutSetMGFHyp`, `hmgf`, `hκ`, `hoffB` -/

/-- **Local dyadic-shell good-event MGF predicate (`DyadicShellGoodEventMGF4D`).**
    At `(G, s, β, M, R, C_sh, M_bad)` (`1 ≤ R`), there exist Borel-measurable exterior shell events
    `E_sh r` (`R ≤ r < M`, reading only links outside `ballLinkPred M (2 * r) 0`) such that:
    1. on `W ∈ E_sh r` and for `|t| * C_sh ≤ r ^ 4`, the conditional shell MGF over `2 * r` is at
       most `exp ((1 / 2) * (C_sh / r ^ 4) ^ 2 * t ^ 2)` (which depends only on the 2-link outer
       collar `[2 * r, 2 * r + 2]` by `CL0` + `CL2`); and
    2. at `a = C_sh⁻¹ * R ^ 4`, the complement integral of `exp (a * |κ_R - fieldMean|)` over
       `(⋂ j < dyadicStepsTo R hR M, E_sh (2 ^ j * R))ᶜ` is at most `M_bad`. -/
def DyadicShellGoodEventMGF4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M] (hR : 1 ≤ R) (C_sh M_bad : ℝ) : Prop :=
  ∃ E_sh : ℕ → Set (Link4D (cube4 M) → G),
    (∀ r : ℕ, R ≤ r → r < M → MeasurableSet (E_sh r)) ∧
    (∀ r : ℕ, R ≤ r → r < M → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r)) ∧
    (∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ E_sh r,
        ballCondExpect G s β M (2 * r) 0
          (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) 0
            (plaqCubeCellField s 0) V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2)) ∧
    ymExpect4D G s β (cube4 M)
      ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M), E_sh (2 ^ j * R))ᶜ.indicator
        (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
          |ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
            fieldMean s β (cube4 M) (plaqCubeCellField s)|))) ≤ M_bad

/-- When the shell bound holds for every exterior configuration (`E_sh r = Set.univ`), `M_bad = 0`
    holds automatically. -/
theorem dyadicShellGoodEventMGF4D_of_univ
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (C_sh : ℝ)
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W : Link4D (cube4 M) → G,
        ballCondExpect G s β M (2 * r) 0
          (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) 0
            (plaqCubeCellField s 0) V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2)) :
    DyadicShellGoodEventMGF4D G s β M R hR C_sh 0 := by
  refine ⟨fun _ ↦ Set.univ, fun _ _ _ ↦ MeasurableSet.univ, fun _ _ _ _ _ _ ↦ Iff.rfl,
    fun r hr1 hr2 {t} ht W _ ↦ hshell r hr1 hr2 ht W, ?_⟩
  have hemp : (⋂ _j ∈ Finset.range (dyadicStepsTo R hR M),
      (Set.univ : Set (Link4D (cube4 M) → G)))ᶜ = ∅ := by ext U; simp
  rw [hemp, Set.indicator_empty]
  unfold ymExpect4D
  simp

private lemma ymExpect4D_indicator_le_loc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (S : Set (Link4D N → G)) {g : (Link4D N → G) → ℝ} (hg : Continuous g)
    (hg0 : ∀ U, 0 ≤ g U) :
    ymExpect4D G s β N (S.indicator g) ≤ ymExpect4D G s β N g := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hmono : ∫ U, wilsonBoltzmann4D s β U * S.indicator g U ∂(linkHaar4D G N) ≤
      ∫ U, wilsonBoltzmann4D s β U * g U ∂(linkHaar4D G N) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le
        (Set.indicator_nonneg (fun V _ ↦ hg0 V) U))
      (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β N hg)
      (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
        (Set.indicator_le_self' (fun V _ ↦ hg0 V) U) (wilsonBoltzmann4D_pos s β U).le)
  unfold ymExpect4D
  exact div_le_div_of_nonneg_right hmono hZ_pos.le

/-- **`W2A1`, first part (`coldPair_mgf_of_dyadic_shells_above_coupling`).** Combining `C4`
    (`coldPair_mgf_of_radii_above_coupling`), `MJ3` (`ymExpect4D_exp_abs_annulusCondCentred_le`),
    and `MM4` (`ymExpect4D_exp_abs_of_dyadic_shell_events`): for `12 ≤ M_mgf` and `4 + M_bad ≤
    M_mgf`, the cold-pair spanning-cut-set MGF bound at `1 ≤ β` follows solely from
    `DyadicShellGoodEventMGF4D` on radii strictly above
    `F.c_R * C_ann₀ * d * β < 4 * A_G * (1 + log β) * R ^ 4`. -/
theorem coldPair_mgf_of_dyadic_shells_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {η C_ann₀ M_mgf M_bad ε₀ : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf → 4 + M_bad ≤ M_mgf →
        (∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ (R : ℕ) (hR1 : 1 ≤ R), (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            F.c_R * C_ann₀ * (L.repDim : ℝ) * β <
              4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4 →
            DyadicShellGoodEventMGF4D G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R hR1
              (F.c_R * C_ann₀) M_bad) →
        ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
                (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  obtain ⟨A_G, hAG, hC4⟩ := coldPair_mgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {η C_ann₀ M_mgf M_bad ε₀} hC₀ hM12 hMbad hdyad ↦ ?_⟩
  refine hC4 F hplaq hC₀ hM12 fun M₁ _ K m β hβ hcold R hR1 hRη hbig ↦ ?_
  obtain ⟨E_sh, hE_meas, hE_ext, hshell, hbad⟩ := hdyad M₁ K m β hβ hcold R hR1 hRη hbig
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hψ : ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      Continuous (plaqCubeCellField F.wilsonPlaq z) := fun z ↦ continuous_plaqCubeCellField hs z
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀
  set a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
  have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
    dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
  have hann : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
        (plaqCubeCellField F.wilsonPlaq) 0 U) :=
    continuous_annulusCondCentred G hs β hψ 0
  have hE_cont : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      Real.exp (a * |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
        (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hann.abs)
  have hind := ymExpect4D_indicator_le_loc G hs β (cube4 (twoLoopTorusSide M₁ K m))
    (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R) hE_cont
    (fun U ↦ (Real.exp_pos _).le)
  have hMJ3 := ymExpect4D_exp_abs_annulusCondCentred_le G hs β hR1
    (ψ := plaqCubeCellField F.wilsonPlaq) 0 (hψ 0) ha
  have hMM4 := ymExpect4D_exp_abs_of_dyadic_shell_events G hs β hR1 0 (hψ 0) hcR.le ha haC
    E_sh hE_meas hE_ext hshell hbad
  exact ((hind.trans hMJ3).trans hMM4).trans hMbad

/-- **`W2A1`, second part (`coldPairSpanningCutSetMGFHyp_of_dyadic_shells_above_coupling`).**
    If cold boxes at `1 / 80` occur only at `1 ≤ β`, `DyadicShellGoodEventMGF4D` above the `9AA`
    coupling radius yields the full `ColdPairSpanningCutSetMGFHyp`. -/
theorem coldPairSpanningCutSetMGFHyp_of_dyadic_shells_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {η C_ann₀ M_mgf M_bad ε₀ : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf → 4 + M_bad ≤ M_mgf →
        (∀ (M₁ : ℕ) [NeZero M₁] (m : ℕ) (β : ℝ),
          swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 → 1 ≤ β) →
        (∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ (R : ℕ) (hR1 : 1 ≤ R), (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            F.c_R * C_ann₀ * (L.repDim : ℝ) * β <
              4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4 →
            DyadicShellGoodEventMGF4D G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R hR1
              (F.c_R * C_ann₀) M_bad) →
        ColdPairSpanningCutSetMGFHyp F η C_ann₀ M_mgf ε₀ := by
  obtain ⟨A_G, hAG, hW1⟩ := coldPair_mgf_of_dyadic_shells_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {η C_ann₀ M_mgf M_bad ε₀} hC₀ hM12 hMbad hcold1 hdyad
    M₁ _ K m β hcold R hR1 hRη ↦ ?_⟩
  exact hW1 F hplaq hC₀ hM12 hMbad hdyad M₁ K m β (hcold1 M₁ m β hcold) hcold R hR1 hRη

/-- **`W2A2` (`spanningCutSet_hmgf_and_hoffB_of_dyadic_shells_above_coupling`).** Along ANY
    divergent coupling schedule (`Tendsto β_sc atTop atTop`, where `1 ≤ β_sc m` holds eventually
    without extra premise), `DyadicShellGoodEventMGF4D` restricted to radii strictly above
    `F.c_R * C_ann₀ * d * β_sc m < 4 * A_G * (1 + log (β_sc m)) * R ^ 4` discharges:
    1. the `hmgf` conjunct of `CoverSpanningCutSetLayer2AHyp`,
    2. scalar `hann_uv` at every `k ≥ 2`, and
    3. both linear-`k!` and `(k!) ^ 2` `hoffB` (`SCHF3c`, with zero large-field binders and zero
       `CubeChartMGFIdentityHyp`). -/
theorem spanningCutSet_hmgf_and_hoffB_of_dyadic_shells_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf M_bad δ_uv ε₀ : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf → 4 + M_bad ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          DyadicShellGoodEventMGF4D G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R hR1
            (F.c_R * C_ann₀) M_bad) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ));
          1 ≤ C_lin ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hC3⟩ := spanningCutSet_hmgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf M_bad δ_uv ε₀}
    hℓ hC₀ hM12 hMbad huv_pos huv_le1 hε₀ {M₁} _ {K} hK_top {β_sc} hβ_top hdyad ↦ ?_⟩
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hM1 : 1 ≤ M_mgf := by linarith
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
    filter_upwards [hdyad] with m hm R hR1 hbig hRa
    obtain ⟨E_sh, hE_meas, hE_ext, hshell, hbad⟩ := hm R hR1 hbig hRa
    have hψ : ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        Continuous (plaqCubeCellField F.wilsonPlaq z) := fun z ↦ continuous_plaqCubeCellField hs z
    set a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
    have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
      dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
    have hann : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
          (plaqCubeCellField F.wilsonPlaq) 0 U) :=
      continuous_annulusCondCentred G hs (β_sc m) hψ 0
    have hE_cont : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hann.abs)
    have hind := ymExpect4D_indicator_le_loc G hs (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
      hE_cont (fun U ↦ (Real.exp_pos _).le)
    have hMJ3 := ymExpect4D_exp_abs_annulusCondCentred_le G hs (β_sc m) hR1
      (ψ := plaqCubeCellField F.wilsonPlaq) 0 (hψ 0) ha
    have hMM4 := ymExpect4D_exp_abs_of_dyadic_shell_events G hs (β_sc m) hR1 0 (hψ 0) hcR.le
      ha haC E_sh hE_meas hE_ext hshell hbad
    exact ((hind.trans hMJ3).trans hMM4).trans hMbad
  have hmgf := hC3 F hplaq hC₀_pos hM12 K β_sc (hβ_top.eventually_ge_atTop 1) hlarge
  have hoff := faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf F hℓ hC₀ hM1
    huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hmgf, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2⟩

/-- **`W2A3` (`ballCondExpect_hκ_and_hoffB_of_dyadic_shells_above_coupling`).** Direct bridge to
    `BallConditionalJensenAndAllOrderMoments4D.J4` without indicator events: combining
    `bareWilson_plaqCubeCell_and_centered_subexp_moments_le` + `J2` below the coupling radius with
    `MM4` (`ymExpect4D_allOrderMoments_of_dyadic_shell_events`) above the coupling radius yields
    `hκ` at all `k ≥ 2` with `C_span = 0` and `C_ann = (4 + M_bad) * C_ann₀`, discharging
    `faithful_hoffB_linear_factorial_of_ballCondExpect_moments`. -/
theorem ballCondExpect_hκ_and_hoffB_of_dyadic_shells_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_bad δ_uv : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 0 ≤ M_bad → 0 < δ_uv → δ_uv ≤ 1 →
      ∀ {M₀ : ℕ} [NeZero M₀] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ (β_lat : ℕ → ℝ), (∀ᶠ m : ℕ in atTop, 1 ≤ β_lat m) →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_lat m <
            4 * A_G * (1 + Real.log (β_lat m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
          DyadicShellGoodEventMGF4D G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R hR1
            (F.c_R * C_ann₀) M_bad) →
        (let C_ann := (4 + M_bad) * C_ann₀;
          let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ));
          1 ≤ C_lin ∧
          ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
              |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  obtain ⟨A_G, hAG, hmomL⟩ := bareWilson_plaqCubeCell_and_centered_subexp_moments_le L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_bad δ_uv}
    hℓ hC₀ hM_bad huv_pos huv_le1 {M₀} _ {K} hK_top β_lat hβ1 hdyad ↦ ?_⟩
  set C_ann : ℝ := (4 + M_bad) * C_ann₀
  have hC_ann : 1 ≤ C_ann := by
    have h4 : (4 : ℝ) ≤ 4 + M_bad := by linarith
    nlinarith
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos (lt_of_lt_of_le zero_lt_one hC₀)
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.carrier.two_le_dim)
  have hκ : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (plaqCubeCellField F.wilsonPlaq)| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    intro k hk
    refine ⟨0, ?_⟩
    filter_upwards [hβ1, hdyad] with m hβm hm R hR1 hRa
    rw [zero_mul, add_zero]
    have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq (0 : Site4D
        (cube4 (twoLoopTorusSide M₀ K m)))) := continuous_plaqCubeCellField hs 0
    have hC_pow : (4 + M_bad) ^ k * (F.c_R * C_ann₀) ^ k = (F.c_R * C_ann) ^ k := by
      dsimp [C_ann]
      rw [← mul_pow, show (4 + M_bad) * (F.c_R * C_ann₀) = F.c_R * ((4 + M_bad) * C_ann₀) by ring]
    rcases le_or_gt (4 * A_G * (1 + Real.log (β_lat m)) * (R : ℝ) ^ 4)
        (F.c_R * C_ann₀ * (L.repDim : ℝ) * β_lat m) with hsmall | hbig
    · have hJ2 := ymExpect4D_abs_pow_ballCondExpect_sub_const_le G hs (β_lat m) (R := R)
        (0 : Site4D (cube4 (twoLoopTorusSide M₀ K m))) hψ0
        (fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (plaqCubeCellField F.wilsonPlaq)) k
      have hbare := (hmomL (N := cube4 (twoLoopTorusSide M₀ K m))
        (fun _ ↦ 2 ^ K m * dyadicConfBase M₀ m) (fun _ ↦ rfl) hβm 0 (k := k) (by omega)).2
      rw [← hplaq] at hbare
      have hβ_pos : 0 < β_lat m := lt_of_lt_of_le zero_lt_one hβm
      have hlog_nn : 0 ≤ Real.log (β_lat m) := Real.log_nonneg hβm
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      set q : ℝ := 2 * A_G * (1 + Real.log (β_lat m)) / ((L.repDim : ℝ) * β_lat m)
      have hq_nn : 0 ≤ q := by dsimp [q]; positivity
      have hq_le : q ≤ (1 / 2 : ℝ) * (F.c_R * C_ann₀) * ((R : ℝ)⁻¹) ^ 4 := by
        dsimp [q]
        rw [div_le_iff₀ (mul_pos hd_pos hβ_pos)]
        have hR4_pos : 0 < (R : ℝ) ^ 4 := pow_pos hR_pos 4
        have hinv4 : ((R : ℝ)⁻¹) ^ 4 * (R : ℝ) ^ 4 = 1 := by
          rw [inv_pow, inv_mul_cancel₀ hR4_pos.ne']
        have h1 : 2 * A_G * (1 + Real.log (β_lat m)) * (R : ℝ) ^ 4 ≤
            (1 / 2 : ℝ) * (F.c_R * C_ann₀) * ((L.repDim : ℝ) * β_lat m) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr hR_pos.le) 4)
        calc 2 * A_G * (1 + Real.log (β_lat m))
            = ((R : ℝ)⁻¹) ^ 4 * (2 * A_G * (1 + Real.log (β_lat m)) * (R : ℝ) ^ 4) := by
              linear_combination -2 * A_G * (1 + Real.log (β_lat m)) * hinv4
          _ ≤ ((R : ℝ)⁻¹) ^ 4 *
              ((1 / 2 : ℝ) * (F.c_R * C_ann₀) * ((L.repDim : ℝ) * β_lat m)) := h2
          _ = (1 / 2 : ℝ) * (F.c_R * C_ann₀) * ((R : ℝ)⁻¹) ^ 4 *
              ((L.repDim : ℝ) * β_lat m) := by ring
      have hqk := pow_le_pow_left₀ hq_nn hq_le k
      have h4M_pow : (6 : ℝ) * (1 / 2 : ℝ) ^ k ≤ (4 + M_bad) ^ k := by
        have hhalf_k : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        have h4k : (4 : ℝ) ^ 2 ≤ (4 + M_bad) ^ k := by
          calc (4 : ℝ) ^ 2 ≤ (4 + M_bad) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 2
            _ ≤ (4 + M_bad) ^ k := pow_le_pow_right₀ (by linarith) hk
        linarith [show (6 : ℝ) * (1 / 2 : ℝ) ^ 2 = 3 / 2 by norm_num,
          show (4 : ℝ) ^ 2 = 16 by norm_num]
      calc ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F.wilsonPlaq)| ^ k)
          ≤ 6 * q ^ k * (k.factorial : ℝ) := hJ2.trans hbare
        _ ≤ 6 * ((1 / 2 : ℝ) * (F.c_R * C_ann₀) * ((R : ℝ)⁻¹) ^ 4) ^ k * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqk (by norm_num))
              (by positivity)
        _ = (6 * (1 / 2 : ℝ) ^ k) *
              ((F.c_R * C_ann₀) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k)) := by
            rw [mul_pow, mul_pow, ← pow_mul]
            ring
        _ ≤ (4 + M_bad) ^ k *
              ((F.c_R * C_ann₀) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k)) :=
            mul_le_mul_of_nonneg_right h4M_pow (by positivity)
        _ = (F.c_R * C_ann) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
            rw [← mul_assoc, ← mul_assoc, hC_pow]
    · obtain ⟨E_sh, hE_meas, hE_ext, hshell, hbad⟩ := hm R hR1 hbig hRa
      have hMM4 := ymExpect4D_allOrderMoments_of_dyadic_shell_events G hs (β_lat m) hR1 0 hψ0
        hcR hM_bad E_sh hE_meas hE_ext hshell hbad k
      have h4M_pow : 4 + M_bad ≤ (4 + M_bad) ^ k := by
        calc 4 + M_bad = (4 + M_bad) ^ 1 := (pow_one _).symm
          _ ≤ (4 + M_bad) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
      calc ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F.wilsonPlaq)| ^ k)
          ≤ (4 + M_bad) * (F.c_R * C_ann₀) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) :=
            hMM4
        _ = (4 + M_bad) * ((F.c_R * C_ann₀) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k)) :=
            by simp only [mul_assoc]
        _ ≤ (4 + M_bad) ^ k *
              ((F.c_R * C_ann₀) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k)) :=
            mul_le_mul_of_nonneg_right h4M_pow (by positivity)
        _ = (F.c_R * C_ann) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
            rw [← mul_assoc, ← mul_assoc, hC_pow]
  exact faithful_hoffB_linear_factorial_of_ballCondExpect_moments F hℓ hC_ann huv_pos huv_le1
    hK_top β_lat hκ

end

end Aperanton.NestedBallMartingaleMGFAndShellVariance4D
