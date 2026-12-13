/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
import Aperanton.BallConditionalJensenAndAllOrderMoments4D
import Aperanton.UVBareWilsonSubExpMoments4D

/-!
# The moment hypothesis of the spanning-cut-set event is free at radii that grow with the
  coupling (`Aperanton.SpanningCutSetMomentCouplingRadii4D`)

Staked before the first compile in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9AA
(commit `92c5e75c30`), rows `R0`, `R1`, `C0` to `C4`.

## What this file proves

- `R0` (`exp_le_sum_range_add_tail`): for `0 ≤ y` and every `n`,
  `exp y ≤ ∑ k < n, y ^ k / k! + y ^ n / n! * exp y`.
- `R1` (`ymExpect4D_exp_le_of_factorial_moments`): under Wilson's measure, a continuous `X` with
  `0 ≤ X ≤ B` and `E[X ^ k] ≤ c * ρ ^ k * k!` at every `k`, with `0 ≤ c` and `0 ≤ ρ < 1`, has
  `E[exp X] ≤ c / (1 - ρ)`.
- `C0` (`coupling_range_eventually`): for `0 ≤ A`, `0 < c` and every radius `R`, eventually in
  `β`: `4 * A * (1 + log β) * R ^ 4 ≤ c * β`.
- `C1` (`annulus_expMoment_le_of_field_moments`, `bareWilson_annulus_expMoment_le`): for a
  compact connected simple Lie group there is `A_G ≥ 1` with: on every cubic torus of even side,
  at every `β ≥ 1`, every radius `R ≥ 1` and every `a ≥ 0` with
  `4 * A_G * (1 + log β) * a ≤ d * β`, the expectation of `exp (a * |annulus mean|)` of the cube
  field is at most `12`. The moments of the annulus mean are bounded by the moments of the field
  itself (`J3` and `J2` of `BallConditionalJensenAndAllOrderMoments4D`), and those by `UBWM3` of
  `UVBareWilsonSubExpMoments4D`.
- `C2` (`spanningCutSet_mgf_coupling_radii`): for a faithful carrier whose plaquette function is
  the group's own, `0 < C_ann₀` and `12 ≤ M_mgf`: the moment bound of `hmgf` holds at every
  `β ≥ 1`, on every cubic torus of even side, at every radius with
  `4 * A_G * (1 + log β) * R ^ 4 ≤ c_R * C_ann₀ * d * β`.
- `C3` (`spanningCutSet_hmgf_of_radii_above_coupling`): the `hmgf` conjunct of
  `CoverSpanningCutSetLayer2AHyp`, along a schedule with `1 ≤ β_sc m` eventually, follows from
  its restriction to the radii above that range.
- `C4` (`coldPair_mgf_of_radii_above_coupling`): the cold-pair moment bound at the couplings
  `β ≥ 1` follows from its restriction to the radii above that range.

## What this file does not prove

No decay of the influence of the outside of a ball on the plaquette at its centre is proved:
the proofs never use the ball. The conditional expectations are bounded by the field's own
moments, and those are the moments of the chessboard estimate, which hold for every compact
connected simple Lie group. The free range of radii grows like the fourth root of
`β / log β`; `hmgf` asks radii up to a fixed fraction of a cold side. Nothing here concludes
`ColdPairSpanningCutSetMGFHyp` or the `hmgf` conjunct for any carrier.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetMomentCouplingRadii4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.UVBareWilsonSubExpMoments4D

noncomputable section

/-! ## Section 1 (`R0`). The exponential, its partial sums and one tail -/

/-- **`R0` (`exp_le_sum_range_add_tail`).** For a nonnegative real the exponential is at most
    its partial sum of length `n` plus `y ^ n / n!` times the exponential itself. -/
theorem exp_le_sum_range_add_tail {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    Real.exp y ≤ ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ) +
      y ^ n / (n.factorial : ℝ) * Real.exp y := by
  have hsum : HasSum (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hsummable : Summable (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) := hsum.summable
  have hsplit := hsummable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq] at hsplit
  have hterm : ∀ i : ℕ, y ^ (i + n) / ((i + n).factorial : ℝ) ≤
      y ^ n / (n.factorial : ℝ) * (y ^ i / (i.factorial : ℝ)) := by
    intro i
    have hfac : (i.factorial : ℝ) * (n.factorial : ℝ) ≤ ((i + n).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add i n)
    have hi : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc y ^ (i + n) / ((i + n).factorial : ℝ)
        ≤ y ^ (i + n) / ((i.factorial : ℝ) * (n.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (pow_nonneg hy _) (mul_pos hi hn) hfac
      _ = y ^ n / (n.factorial : ℝ) * (y ^ i / (i.factorial : ℝ)) := by
          rw [pow_add]
          field_simp
  have htail_summable : Summable (fun i : ℕ ↦ y ^ (i + n) / ((i + n).factorial : ℝ)) :=
    (summable_nat_add_iff n).mpr hsummable
  have hscaled_summable :
      Summable (fun i : ℕ ↦ y ^ n / (n.factorial : ℝ) * (y ^ i / (i.factorial : ℝ))) :=
    hsummable.mul_left _
  have htail : ∑' i : ℕ, y ^ (i + n) / ((i + n).factorial : ℝ) ≤
      y ^ n / (n.factorial : ℝ) * Real.exp y := by
    have h1 := htail_summable.tsum_le_tsum hterm hscaled_summable
    rw [hsummable.tsum_mul_left, hsum.tsum_eq] at h1
    exact h1
  linarith

/-! ## Section 2 (`R1`). Factorial moments give an exponential moment -/

section Expectation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Under Wilson's measure the expectation of the indicator of a set times a continuous
    nonnegative function is at most the expectation of the function. No measurability of the
    set is used. -/
private lemma ymExpect4D_indicator_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (S : Set (Link4D N → G))
    {g : (Link4D N → G) → ℝ} (hg : Continuous g) (hg0 : ∀ U, 0 ≤ g U) :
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

/-- **`R1` (`ymExpect4D_exp_le_of_factorial_moments`).** Under Wilson's measure, a continuous
    function with values in `[0, B]` whose `k`-th moment is at most `c * ρ ^ k * k!` at every
    `k`, with `0 ≤ c` and `0 ≤ ρ < 1`, has an exponential moment of at most `c / (1 - ρ)`. -/
theorem ymExpect4D_exp_le_of_factorial_moments {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {X : (Link4D N → G) → ℝ} (hX : Continuous X)
    {B : ℝ} (hB0 : 0 ≤ B) (hX0 : ∀ U, 0 ≤ X U) (hXB : ∀ U, X U ≤ B)
    {c ρ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hmom : ∀ k : ℕ,
      ymExpect4D G s β N (fun U ↦ X U ^ k) ≤ c * ρ ^ k * (k.factorial : ℝ)) :
    ymExpect4D G s β N (fun U ↦ Real.exp (X U)) ≤ c / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hexp : Continuous (fun U : Link4D N → G ↦ Real.exp (X U)) :=
    Real.continuous_exp.comp hX
  have hn : ∀ n : ℕ, ymExpect4D G s β N (fun U ↦ Real.exp (X U)) ≤
      c / (1 - ρ) + B ^ n / (n.factorial : ℝ) * Real.exp B := by
    intro n
    have hfacn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpt : ∀ U : Link4D N → G, Real.exp (X U) ≤
        ∑ k ∈ Finset.range n, 1 / (k.factorial : ℝ) * X U ^ k +
          B ^ n / (n.factorial : ℝ) * Real.exp B := by
      intro U
      have h0 := exp_le_sum_range_add_tail (hX0 U) n
      have ha : X U ^ n / (n.factorial : ℝ) ≤ B ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (hX0 U) (hXB U) n) hfacn.le
      have h1 : X U ^ n / (n.factorial : ℝ) * Real.exp (X U) ≤
          B ^ n / (n.factorial : ℝ) * Real.exp B :=
        mul_le_mul ha (Real.exp_le_exp.mpr (hXB U)) (Real.exp_pos _).le
          (div_nonneg (pow_nonneg hB0 n) hfacn.le)
      have h2 : ∑ k ∈ Finset.range n, X U ^ k / (k.factorial : ℝ) =
          ∑ k ∈ Finset.range n, 1 / (k.factorial : ℝ) * X U ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hcontk : ∀ k : ℕ, Continuous (fun U : Link4D N → G ↦
        1 / (k.factorial : ℝ) * X U ^ k) := fun k ↦ continuous_const.mul (hX.pow k)
    have hcontS : Continuous (fun U : Link4D N → G ↦
        ∑ k ∈ Finset.range n, 1 / (k.factorial : ℝ) * X U ^ k) :=
      continuous_finsetSum _ fun k _ ↦ hcontk k
    have hcontC : Continuous (fun _ : Link4D N → G ↦
        B ^ n / (n.factorial : ℝ) * Real.exp B) := continuous_const
    have hcontR : Continuous (fun U : Link4D N → G ↦
        ∑ k ∈ Finset.range n, 1 / (k.factorial : ℝ) * X U ^ k +
          B ^ n / (n.factorial : ℝ) * Real.exp B) := hcontS.add hcontC
    have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N hexp hcontR hpt
    have hadd := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hcontS hcontC
    have hconst := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N
      (B ^ n / (n.factorial : ℝ) * Real.exp B)
    have hsumE := Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := N) (Finset.range n)
      (fun (k : ℕ) (U : Link4D N → G) ↦ 1 / (k.factorial : ℝ) * X U ^ k)
      (fun k _ ↦ hcontk k)
    have hk : ∀ k ∈ Finset.range n, ymExpect4D G s β N
        (fun U ↦ 1 / (k.factorial : ℝ) * X U ^ k) ≤ c * ρ ^ k := by
      intro k _
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
        (1 / (k.factorial : ℝ)) (fun U ↦ X U ^ k)]
      calc 1 / (k.factorial : ℝ) * ymExpect4D G s β N (fun U ↦ X U ^ k)
          ≤ 1 / (k.factorial : ℝ) * (c * ρ ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hmom k) (by positivity)
        _ = c * ρ ^ k := by field_simp
    have hgeom : ∑ k ∈ Finset.range n, c * ρ ^ k ≤ c / (1 - ρ) := by
      rw [← Finset.mul_sum, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hc
      rw [le_div_iff₀ h1ρ]
      have hg := geom_sum_mul_neg ρ n
      have hpow : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
      linarith
    have hsum_le : ∑ k ∈ Finset.range n, ymExpect4D G s β N
        (fun U ↦ 1 / (k.factorial : ℝ) * X U ^ k) ≤ c / (1 - ρ) :=
      (Finset.sum_le_sum hk).trans hgeom
    rw [hadd, hconst, hsumE] at hmono
    linarith
  have htend : Tendsto (fun n : ℕ ↦ c / (1 - ρ) + B ^ n / (n.factorial : ℝ) * Real.exp B)
      atTop (𝓝 (c / (1 - ρ))) := by
    have h0 := (FloorSemiring.tendsto_pow_div_factorial_atTop B).mul_const (Real.exp B)
    have h1 := (tendsto_const_nhds (x := c / (1 - ρ)) (f := (atTop : Filter ℕ))).add h0
    simpa using h1
  exact ge_of_tendsto' htend hn

end Expectation

/-! ## Section 3 (`C0`). Every fixed radius is in the range at large coupling -/

/-- **`C0` (`coupling_range_eventually`).** For `0 ≤ A`, `0 < c` and every radius `R`:
    eventually in `β`, `4 * A * (1 + log β) * R ^ 4 ≤ c * β`. -/
theorem coupling_range_eventually {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (R : ℕ) :
    ∀ᶠ β : ℝ in atTop, 4 * A * (1 + Real.log β) * (R : ℝ) ^ 4 ≤ c * β := by
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((8 * A * (R : ℝ) ^ 4 / c) ^ 2))] with β hβ
  have hβ1 : (1 : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβsq : (8 * A * (R : ℝ) ^ 4 / c) ^ 2 ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  set t : ℝ := Real.sqrt β with ht_def
  have ht0 : 0 ≤ t := Real.sqrt_nonneg β
  have htt : t * t = β := Real.mul_self_sqrt hβ0
  have ht1 : 1 ≤ t := by
    rw [ht_def]
    exact Real.one_le_sqrt.mpr hβ1
  have htpos : 0 < t := by linarith
  have hlog : Real.log β ≤ 2 * (t - 1) := by
    have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
    have h2 : Real.log β = 2 * Real.log t := by
      rw [← htt, Real.log_mul htpos.ne' htpos.ne']
      ring
    linarith
  have hK0 : 0 ≤ 8 * A * (R : ℝ) ^ 4 / c := by positivity
  have hKt : 8 * A * (R : ℝ) ^ 4 / c ≤ t := by
    rw [ht_def]
    exact Real.le_sqrt_of_sq_le hβsq
  have hKt' : 8 * A * (R : ℝ) ^ 4 ≤ c * t := by
    have h := (div_le_iff₀ hc).mp hKt
    linarith
  have hAR : 0 ≤ A * (R : ℝ) ^ 4 := by positivity
  calc 4 * A * (1 + Real.log β) * (R : ℝ) ^ 4
      = 4 * (A * (R : ℝ) ^ 4) * (1 + Real.log β) := by ring
    _ ≤ 4 * (A * (R : ℝ) ^ 4) * (2 * t) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 8 * A * (R : ℝ) ^ 4 * t := by ring
    _ ≤ c * t * t := mul_le_mul_of_nonneg_right hKt' ht0
    _ = c * β := by rw [mul_assoc, htt]

/-! ## Section 4 (`C1`). The exponential moment of the annulus mean -/

/-- **`C1`, the general form (`annulus_expMoment_le_of_field_moments`).** For a continuous
    plaquette function with `|s u| ≤ s 1` and `0 < s 1`: if the centred cube field at the site
    zero has `k`-th absolute moment at most `6 * q ^ k * k!` at every `k ≥ 1`, then for
    `1 ≤ R`, `0 ≤ a` and `a * q ≤ 1 / 2` the expectation of `exp (a * |annulus mean|)` is at
    most `12`. -/
theorem annulus_expMoment_le_of_field_moments
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℝ) (M : ℕ) [NeZero M] {R : ℕ} (hR : 1 ≤ R) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (haq : a * q ≤ 1 / 2)
    (hfield : ∀ k : ℕ, 1 ≤ k →
      ymExpect4D G s β (cube4 M)
          (fun U ↦ |plaqCubeCellField s (0 : Site4D (cube4 M)) U -
            fieldMean s β (cube4 M) (plaqCubeCellField s)| ^ k) ≤
        6 * q ^ k * (k.factorial : ℝ)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) ≤
      12 := by
  have hψ : ∀ z : Site4D (cube4 M), Continuous (plaqCubeCellField s z) :=
    fun z ↦ continuous_plaqCubeCellField hs z
  have hann : Continuous (fun U : Link4D (cube4 M) → G ↦
      annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) :=
    continuous_annulusCondCentred G hs β hψ 0
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) :=
    continuous_const.mul hann.abs
  have hX2 : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ≤ 2 := fun U ↦
    (abs_annulusCondCentred_le_collar_osc_and_two G hs β M R 0 0 (plaqCubeCellField s) hψ
      (fun x v W ↦ plaqCubeCellField_shift s x v W) U).2.2.2 habs hs1
  have hX0 : ∀ U : Link4D (cube4 M) → G,
      0 ≤ a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| :=
    fun U ↦ mul_nonneg ha (abs_nonneg _)
  have hXB : ∀ U : Link4D (cube4 M) → G,
      a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ≤ a * 2 :=
    fun U ↦ mul_le_mul_of_nonneg_left (hX2 U) ha
  have hmom : ∀ k : ℕ,
      ymExpect4D G s β (cube4 M)
          (fun U ↦ (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ^ k) ≤
        6 * (a * q) ^ k * (k.factorial : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1]
      norm_num
    · have hJ3 := ymExpect4D_abs_pow_annulusCondCentred_le G hs β hR
        (0 : Site4D (cube4 M)) (hψ 0) k
      have hJ2 := ymExpect4D_abs_pow_ballCondExpect_sub_const_le G hs β (R := R)
        (0 : Site4D (cube4 M)) (hψ 0) (fieldMean s β (cube4 M) (plaqCubeCellField s)) k
      have hF := hfield k hkpos
      have hfun : (fun U : Link4D (cube4 M) → G ↦
          (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ^ k) =
          fun U ↦ a ^ k * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ^ k := by
        funext U
        rw [mul_pow]
      rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (a ^ k)]
      calc a ^ k * ymExpect4D G s β (cube4 M)
            (fun U ↦ |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ^ k)
          ≤ a ^ k * (6 * q ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hJ3.trans (hJ2.trans hF)) (pow_nonneg ha k)
        _ = 6 * (a * q) ^ k * (k.factorial : ℝ) := by
            rw [mul_pow]
            ring
  have hR1 := ymExpect4D_exp_le_of_factorial_moments G hs β (cube4 M) hX
    (B := a * 2) (by positivity) hX0 hXB (c := 6) (ρ := a * q) (by norm_num)
    (mul_nonneg ha hq) (by linarith) hmom
  have h12 : (6 : ℝ) / (1 - a * q) ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact hR1.trans h12

/-- **`C1` (`bareWilson_annulus_expMoment_le`).** For a compact connected simple Lie group there
    is `A_G ≥ 1` with: on every cubic torus of even side, at every `β ≥ 1`, every radius
    `R ≥ 1` and every `a ≥ 0` with `4 * A_G * (1 + log β) * a ≤ d * β`, the expectation of
    `exp (a * |annulus mean of the cube field|)` is at most `12`. -/
theorem bareWilson_annulus_expMoment_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ (n M : ℕ) [NeZero M], M = 2 * n → ∀ {β : ℝ}, 1 ≤ β → ∀ {R : ℕ}, 1 ≤ R →
      ∀ {a : ℝ}, 0 ≤ a → 4 * A_G * (1 + Real.log β) * a ≤ (L.repDim : ℝ) * β →
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 M)
            (fun U ↦ Real.exp (a * |annulusCondCentred G L.carrier.wilsonPlaq β M R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U|)) ≤ 12 := by
  obtain ⟨A_G, hAG, hmomL⟩ := bareWilson_plaqCubeCell_and_centered_subexp_moments_le L
  refine ⟨A_G, hAG, fun n M _ hM {β} hβ {R} hR {a} ha hrange ↦ ?_⟩
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.carrier.two_le_dim)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hs1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) := by
    change charPlaq G L.carrier.rep 1 = (L.repDim : ℝ)
    exact charPlaq_one_dim L.carrier.rep
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := by
    rw [hs1]
    exact hd_pos
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 := fun u ↦ by
    rw [hs1]
    change |charPlaq G L.carrier.rep u| ≤ (L.repDim : ℝ)
    exact abs_charPlaq_le_dim G L.carrier.rep u
  have hq0 : 0 ≤ 2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β) := by positivity
  have haq : a * (2 * A_G * (1 + Real.log β) / ((L.repDim : ℝ) * β)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hd_pos hβ_pos)]
    linarith
  exact annulus_expMoment_le_of_field_moments G hs habs hs1_pos β M hR ha hq0 haq
    (fun k hk ↦ (hmomL (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hM) hβ
      (0 : Site4D (cube4 M)) hk).2)

/-! ## Section 5 (`C2`). The clause of `hmgf` at the radii of the range -/

/-- **`C2` (`spanningCutSet_mgf_coupling_radii`).** For a faithful carrier whose plaquette
    function is the group's own, `0 < C_ann₀` and `12 ≤ M_mgf`: at every `β ≥ 1`, on every
    cubic torus of even side and at every radius `R ≥ 1` with
    `4 * A_G * (1 + log β) * R ^ 4 ≤ c_R * C_ann₀ * d * β`, the moment bound of `hmgf` holds.
    The spanning-cut-set event enters through its indicator being at most one. -/
theorem spanningCutSet_mgf_coupling_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ (ε₀ : ℝ) {C_ann₀ M_mgf : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf →
      ∀ (n M : ℕ) [NeZero M], M = 2 * n → ∀ {β : ℝ}, 1 ≤ β → ∀ {R : ℕ}, 1 ≤ R →
        4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4 ≤ F.c_R * C_ann₀ * (L.repDim : ℝ) * β →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (spanningCutSetGoodEvent4D F ε₀ M R)
            (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq β M R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  obtain ⟨A_G, hAG, hC1⟩ := bareWilson_annulus_expMoment_le L
  refine ⟨A_G, hAG, fun {d} F hplaq ε₀ {C_ann₀ M_mgf} hC₀ hMmgf n M _ hMn {β} hβ {R} hR
    hrange ↦ ?_⟩
  have hc : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀
  have ha : 0 ≤ (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 :=
    mul_nonneg (inv_nonneg.mpr hc.le) (by positivity)
  have hrange' : 4 * A_G * (1 + Real.log β) * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ≤
      (L.repDim : ℝ) * β :=
    calc 4 * A_G * (1 + Real.log β) * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)
        = (F.c_R * C_ann₀)⁻¹ * (4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4) := by ring
      _ ≤ (F.c_R * C_ann₀)⁻¹ * (F.c_R * C_ann₀ * ((L.repDim : ℝ) * β)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
          linarith
      _ = (L.repDim : ℝ) * β := inv_mul_cancel_left₀ hc.ne' _
  rw [hplaq]
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hψ : ∀ z : Site4D (cube4 M), Continuous (plaqCubeCellField L.carrier.wilsonPlaq z) :=
    fun z ↦ continuous_plaqCubeCellField hs z
  have hann : Continuous (fun U : Link4D (cube4 M) → G ↦
      annulusCondCentred G L.carrier.wilsonPlaq β M R
        (plaqCubeCellField L.carrier.wilsonPlaq) 0 U) :=
    continuous_annulusCondCentred G hs β hψ 0
  have hE : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G L.carrier.wilsonPlaq β M R
          (plaqCubeCellField L.carrier.wilsonPlaq) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hann.abs)
  exact ((ymExpect4D_indicator_le G hs β (cube4 M) _ hE (fun U ↦ (Real.exp_pos _).le)).trans
    (hC1 n M hMn hβ hR ha hrange')).trans hMmgf

/-! ## Section 6 (`C3`, `C4`). What is left of `hmgf`: the radii above the range -/

/-- **`C3` (`spanningCutSet_hmgf_of_radii_above_coupling`).** Along a schedule with
    `1 ≤ β_sc m` eventually, the `hmgf` conjunct of `CoverSpanningCutSetLayer2AHyp` follows
    from its restriction to the radii with
    `c_R * C_ann₀ * d * β_sc m < 4 * A_G * (1 + log (β_sc m)) * R ^ 4`. -/
theorem spanningCutSet_hmgf_of_radii_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {C_ann₀ M_mgf ε₀ δ_uv ℓ_conf : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf →
      ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
        (∀ᶠ m : ℕ in atTop, 1 ≤ β_sc m) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) →
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  obtain ⟨A_G, hAG, hC2⟩ := spanningCutSet_mgf_coupling_radii L
  refine ⟨A_G, hAG, fun {d} F hplaq {C_ann₀ M_mgf ε₀ δ_uv ℓ_conf} hC₀ hMmgf {M₁} _ K β_sc
    hβ1 hlarge ↦ ?_⟩
  filter_upwards [hβ1, hlarge] with m hβm hm R hR1 hRa
  rcases le_or_gt (4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4)
    (F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m) with hfree | hbig
  · exact hC2 F hplaq ε₀ hC₀ hMmgf (2 ^ K m * dyadicConfBase M₁ m) (twoLoopTorusSide M₁ K m)
      rfl hβm hR1 hfree
  · exact hm R hR1 hbig hRa

/-- **`C4` (`coldPair_mgf_of_radii_above_coupling`).** The cold-pair moment bound at the
    couplings `β ≥ 1` follows from its restriction to the radii with
    `c_R * C_ann₀ * d * β < 4 * A_G * (1 + log β) * R ^ 4`. -/
theorem coldPair_mgf_of_radii_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {η C_ann₀ M_mgf ε₀ : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf →
        (∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            F.c_R * C_ann₀ * (L.repDim : ℝ) * β <
              4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4 →
            ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
                (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) →
        ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
                (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  obtain ⟨A_G, hAG, hC2⟩ := spanningCutSet_mgf_coupling_radii L
  refine ⟨A_G, hAG, fun {d} F hplaq {η C_ann₀ M_mgf ε₀} hC₀ hMmgf hlarge M₁ _ K m β hβ hcold
    R hR1 hRη ↦ ?_⟩
  rcases le_or_gt (4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4)
    (F.c_R * C_ann₀ * (L.repDim : ℝ) * β) with hfree | hbig
  · exact hC2 F hplaq ε₀ hC₀ hMmgf (2 ^ K m * dyadicConfBase M₁ m) (twoLoopTorusSide M₁ K m)
      rfl hβ hR1 hfree
  · exact hlarge M₁ K m β hβ hcold R hR1 hRη hbig

end

#print axioms exp_le_sum_range_add_tail
#print axioms ymExpect4D_exp_le_of_factorial_moments
#print axioms coupling_range_eventually
#print axioms annulus_expMoment_le_of_field_moments
#print axioms bareWilson_annulus_expMoment_le
#print axioms spanningCutSet_mgf_coupling_radii
#print axioms spanningCutSet_hmgf_of_radii_above_coupling
#print axioms coldPair_mgf_of_radii_above_coupling

end Aperanton.SpanningCutSetMomentCouplingRadii4D
