/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D

/-!
# The comparison of the two boxes of the Wilson lattice from the sixth power mean of the
normalized weight of one plaquette

Namespace
`Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D`.

* `integral_plaquetteHolonomy4D_update`: on a torus with no side `1`, the Haar integral over one
  link of a plaquette of a function of the holonomy of the plaquette is the Haar integral of
  the function.
* `haarMean G s β`: the Haar integral of `exp (β s)`; `nWeight G s β p U`: the weight
  `exp (β s (U_p))` of a plaquette divided by `haarMean G s β`.
* `localWeights_nWeight`, `meanOne_nWeight`: the normalized weights are local weights with
  integral one in each link of the plaquette.
* `mayerWt_nWeight_eq_zero_of_not_twiceCovered`: the Mayer weight of a set `Q` of plaquettes is
  zero unless every link of `Q` lies in at least two plaquettes of `Q`.
* `haarMeanPow G s β m`: the `m`-th root of the Haar integral of
  `|exp (β s) / haarMean G s β - 1| ^ m`; `meanPow_nWeight`: it is the `m`-th power mean of
  every normalized weight against one.
* `abs_swapDefect4D_le_of_meanPow`: for `lam ≥ 1`, `am ≥ 0`, `ω ≥ 1` with
  `lam exp am ≤ ω ^ 2` and `6 haarMeanPow 6 (ω exp (lam am)) ^ 4 ≤ lam am`, at every side
  `L ≥ 2`: `|swapDefect4D G s β L| ≤ (|links of the full box| + 2 |links of the half box|)
  lam am / lam ^ L`.
* `abs_swapDefect4D_le_two_pow_of_meanPow`: for `340 haarMeanPow G s (max β 0) 6 ≤ 1` and
  `L ≥ 2`: `|swapDefect4D G s β L| ≤ (128 / 5) L ^ 4 / 2 ^ L`.
* `haarMeanPow_le`: for `β ≥ 0` and `|s| ≤ C`: `haarMeanPow G s β m ≤ exp (2 β C) - 1`.
* `swapDefect4D_le_one_eightieth_of_coupling_le`: for `|s| ≤ C`, `β C ≤ 1 / 700` and
  `L ≥ 31`: `swapDefect4D G s β L ≤ 1 / 80`.
-/

set_option autoImplicit false

namespace Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D

open MeasureTheory
open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
open Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D
open Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D
open Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D
open Aperanton.MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
open Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D
open Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D

noncomputable section

/-- The weight `exp (β s (U_p))` of a plaquette. -/
local notation "plaqW" =>
  SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D.plaqWeight

/-! ## Section 1. The Haar integral over one link of a function of one plaquette -/

section Haar

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem integral_mul_mul (F : G → ℝ) (a c : G) :
    ∫ e, F (a * e * c) ∂(probHaar G) = ∫ g, F g ∂(probHaar G) := by
  have h1 := integral_mul_right_eq_self (μ := probHaar G) (fun g ↦ F (a * g)) c
  have h2 := integral_mul_left_eq_self (μ := probHaar G) F a
  have e : (fun e : G ↦ F (a * e * c)) = fun e ↦ F (a * (e * c)) := by
    funext e
    rw [mul_assoc]
  rw [e]
  exact h1.trans h2

theorem integral_mul_inv_mul (F : G → ℝ) (a c : G) :
    ∫ e, F (a * e⁻¹ * c) ∂(probHaar G) = ∫ g, F g ∂(probHaar G) :=
  (integral_inv_eq_self (fun g : G ↦ F (a * g * c)) (probHaar G)).trans
    (integral_mul_mul G F a c)

/-- **THE HAAR INTEGRAL OVER ONE LINK OF A FUNCTION OF ONE PLAQUETTE.** On a torus with no side
    `1`, for a link `ℓ` of the plaquette `p`: the Haar integral over the value at `ℓ` of `F` at
    the holonomy of `p` is the Haar integral of `F`. -/
theorem integral_plaquetteHolonomy4D_update {N : Fin 4 → ℕ} (hN : ∀ μ, N μ ≠ 1) (F : G → ℝ)
    (p : Plaquette4D N) {ℓ : Link4D N} (hℓ : ℓ ∈ plaqLinks p) (U : Link4D N → G) :
    ∫ e, F (plaquetteHolonomy4D (Function.update U ℓ e) p) ∂(probHaar G) =
      ∫ g, F g ∂(probHaar G) := by
  classical
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hμν : μ ≠ ν := ne_of_lt hlt
  have hshift : ∀ ρ : Fin 4, shiftSite4D x ρ ≠ x := by
    intro ρ h
    have h1 := congrFun h ρ
    unfold shiftSite4D at h1
    rw [Function.update_self] at h1
    exact hN ρ (ZMod.one_eq_zero_iff.mp (add_eq_left.mp h1))
  rw [mem_plaqLinks] at hℓ
  change ℓ = (x, μ) ∨ ℓ = (shiftSite4D x μ, ν) ∨ ℓ = (shiftSite4D x ν, μ) ∨ ℓ = (x, ν) at hℓ
  have hhol : ∀ V : Link4D N → G, plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩) =
      V (x, μ) * V (shiftSite4D x μ, ν) * (V (shiftSite4D x ν, μ))⁻¹ * (V (x, ν))⁻¹ :=
    fun V ↦ rfl
  have h12 : ((x, μ) : Link4D N) ≠ (shiftSite4D x μ, ν) := fun h ↦ hμν (Prod.mk.inj h).2
  have h13 : ((x, μ) : Link4D N) ≠ (shiftSite4D x ν, μ) := fun h ↦
    hshift ν (Prod.mk.inj h).1.symm
  have h14 : ((x, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hμν (Prod.mk.inj h).2
  have h23 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (shiftSite4D x ν, μ) := fun h ↦
    hμν (Prod.mk.inj h).2.symm
  have h24 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (x, ν) := fun h ↦ hshift μ (Prod.mk.inj h).1
  have h34 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hμν (Prod.mk.inj h).2
  rcases hℓ with rfl | rfl | rfl | rfl
  · have key : ∀ e : G,
        plaquetteHolonomy4D (Function.update U (x, μ) e) (x, ⟨(μ, ν), hlt⟩) =
          1 * e * (U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) := by
      intro e
      rw [hhol, Function.update_self, Function.update_of_ne h12.symm,
        Function.update_of_ne h13.symm, Function.update_of_ne h14.symm]
      simp only [one_mul, mul_assoc]
    simp only [key]
    exact integral_mul_mul G F _ _
  · have key : ∀ e : G,
        plaquetteHolonomy4D (Function.update U (shiftSite4D x μ, ν) e) (x, ⟨(μ, ν), hlt⟩) =
          U (x, μ) * e * ((U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) := by
      intro e
      rw [hhol, Function.update_self, Function.update_of_ne h12,
        Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
      simp only [mul_assoc]
    simp only [key]
    exact integral_mul_mul G F _ _
  · have key : ∀ e : G,
        plaquetteHolonomy4D (Function.update U (shiftSite4D x ν, μ) e) (x, ⟨(μ, ν), hlt⟩) =
          U (x, μ) * U (shiftSite4D x μ, ν) * e⁻¹ * (U (x, ν))⁻¹ := by
      intro e
      rw [hhol, Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23,
        Function.update_of_ne h34.symm]
    simp only [key]
    exact integral_mul_inv_mul G F _ _
  · have key : ∀ e : G,
        plaquetteHolonomy4D (Function.update U (x, ν) e) (x, ⟨(μ, ν), hlt⟩) =
          U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * e⁻¹ * 1 := by
      intro e
      rw [hhol, Function.update_self, Function.update_of_ne h14, Function.update_of_ne h24,
        Function.update_of_ne h34, mul_one]
    simp only [key]
    exact integral_mul_inv_mul G F _ _

end Haar

/-! ## Section 2. The normalized weights of the plaquettes -/

section Normalized

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
theorem integrable_exp_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Integrable (fun g : G ↦ Real.exp (β * s g)) (probHaar G) := by
  have hcont : Continuous fun g : G ↦ Real.exp (β * s g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.mono' (integrable_const B) hcont.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ hB g (Set.mem_univ g))

/-- The Haar integral of `exp (β s)`. -/
def haarMean (s : G → ℝ) (β : ℝ) : ℝ := ∫ g, Real.exp (β * s g) ∂(probHaar G)

omit [SecondCountableTopology G] in
theorem haarMean_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) : 0 < haarMean G s β :=
  integral_exp_pos (f := fun g ↦ β * s g) (integrable_exp_mul G hs β)

/-- The normalized weight of a plaquette: `exp (β s (U_p))` divided by its Haar integral. -/
def nWeight {N : Fin 4 → ℕ} (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) (U : Link4D N → G) : ℝ :=
  plaqW G s β p U / haarMean G s β

/-- **The normalized weights of the plaquettes are local weights** on the links. -/
theorem localWeights_nWeight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) :
    LocalWeights (plaqLinks (N := N)) (nWeight G (N := N) s β) := by
  have h := localWeights_plaq G (N := N) hs β
  have hc := haarMean_pos G hs β
  exact
    { nonempty := h.nonempty
      meas := fun p ↦ (h.meas p).div_const _
      dep := fun p U U' hU ↦ by
        unfold nWeight
        rw [h.dep p U U' hU]
      pos := fun p U ↦ div_pos (h.pos p U) hc
      bdd := fun p ↦ by
        obtain ⟨B, hB⟩ := h.bdd p
        exact ⟨B / haarMean G s β, fun U ↦ div_le_div_of_nonneg_right (hB U) hc.le⟩ }

omit [SecondCountableTopology G] in
/-- **The normalized weights have integral one in each link of the plaquette**, on a torus
    with no side `1`. -/
theorem meanOne_nWeight {N : Fin 4 → ℕ} (hN : ∀ μ, N μ ≠ 1) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) : MeanOne (probHaar G) (plaqLinks (N := N)) (nWeight G (N := N) s β) := by
  intro p ℓ hℓ U
  have h1 : ∫ e, Real.exp (β * s (plaquetteHolonomy4D (Function.update U ℓ e) p))
      ∂(probHaar G) = haarMean G s β :=
    integral_plaquetteHolonomy4D_update G hN (fun g ↦ Real.exp (β * s g)) p hℓ U
  unfold nWeight
  rw [integral_div]
  change (∫ e, Real.exp (β * s (plaquetteHolonomy4D (Function.update U ℓ e) p))
    ∂(probHaar G)) / haarMean G s β = 1
  rw [h1]
  exact div_self (haarMean_pos G hs β).ne'

/-- **CLOSED SETS OF PLAQUETTES.** On a torus with no side `1`, the Mayer weight of a set `Q`
    of plaquettes for the normalized weights is zero unless every link of the plaquettes of `Q`
    lies in at least two plaquettes of `Q`. -/
theorem mayerWt_nWeight_eq_zero_of_not_twiceCovered {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ, N μ ≠ 1) {s : G → ℝ} (hs : Continuous s) (β : ℝ) {Q : Finset (Plaquette4D N)}
    (hQ : ¬ TwiceCovered (plaqLinks (N := N)) Q) :
    mayerWt (probHaar G) (nWeight G (N := N) s β) Q = 0 :=
  mayerWt_eq_zero_of_not_twiceCovered (probHaar G) (localWeights_nWeight G hs β)
    (meanOne_nWeight G hN hs β) hQ

/-- The `m`-th root of the Haar integral of `|exp (β s) / haarMean G s β - 1| ^ m`. -/
def haarMeanPow (s : G → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  (∫ g, |Real.exp (β * s g) / haarMean G s β - 1| ^ m ∂(probHaar G)) ^ ((1 : ℝ) / m)

omit [SecondCountableTopology G] in
theorem haarMeanPow_nonneg (s : G → ℝ) (β : ℝ) (m : ℕ) : 0 ≤ haarMeanPow G s β m :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m) _

/-- **The `m`-th power mean of every normalized weight against one** is `haarMeanPow G s β m`,
    on a torus with no side `1`. -/
theorem meanPow_nWeight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ, N μ ≠ 1) {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (m : ℕ) (p : Plaquette4D N) :
    meanPow (probHaar G) (nWeight G (N := N) s β) m p = haarMeanPow G s β m := by
  have hℓ : ((p.1, p.2.1.1) : Link4D N) ∈ plaqLinks p := (mem_plaqLinks p _).mpr (Or.inl rfl)
  have hH : Measurable fun U : Link4D N → G ↦ |nWeight G s β p U - 1| ^ m :=
    (continuous_abs.measurable.comp
      (((localWeights_nWeight G hs β).meas p).sub_const 1)).pow_const m
  have hinner : ∀ U : Link4D N → G,
      ∫ e, |nWeight G s β p (Function.update U (p.1, p.2.1.1) e) - 1| ^ m ∂(probHaar G) =
        ∫ g, |Real.exp (β * s g) / haarMean G s β - 1| ^ m ∂(probHaar G) := fun U ↦
    integral_plaquetteHolonomy4D_update G hN
      (fun g ↦ |Real.exp (β * s g) / haarMean G s β - 1| ^ m) p hℓ U
  have hint : ∫ U, |nWeight G s β p U - 1| ^ m ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      ∫ g, |Real.exp (β * s g) / haarMean G s β - 1| ^ m ∂(probHaar G) := by
    rw [integral_eq_integral_integral_update (probHaar G) (p.1, p.2.1.1) hH
      (integrable_abs_sub_one_pow (probHaar G) (localWeights_nWeight G hs β) m p)]
    simp_rw [hinner]
    simp
  unfold meanPow haarMeanPow
  rw [hint]

end Normalized

/-! ## Section 3. The comparison of the two boxes -/

section Bound

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- The integral of the product of the normalized weights is the partition function divided by
    a power of the Haar integral of `exp (β s)`. -/
theorem integral_prod_nWeight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) :
    ∫ U, ∏ p : Plaquette4D N, nWeight G s β p U
        ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      wilsonPartition4D G s β N / haarMean G s β ^ Fintype.card (Plaquette4D N) := by
  rw [wilsonPartition4D_eq_integral_prod G s β N, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change ∏ p : Plaquette4D N, plaqW G s β p U / haarMean G s β =
    (∏ p : Plaquette4D N, plaqW G s β p U) / haarMean G s β ^ Fintype.card (Plaquette4D N)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

theorem log_integral_prod_nWeight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) :
    Real.log (∫ U, ∏ p : Plaquette4D N, nWeight G s β p U
        ∂(Measure.pi fun _ : Link4D N ↦ probHaar G)) =
      Real.log (wilsonPartition4D G s β N) -
        (Fintype.card (Plaquette4D N) : ℝ) * Real.log (haarMean G s β) := by
  have hZ : 0 < wilsonPartition4D G s β N := by
    rw [wilsonPartition4D_eq_integral_prod G s β N,
      ← setZ_univ (probHaar G) plaqLinks (plaqW G (N := N) s β)]
    exact (localWeights_plaq G hs β).setZ_pos (probHaar G) Finset.univ
  rw [integral_prod_nWeight G s β,
    Real.log_div hZ.ne' (pow_ne_zero _ (haarMean_pos G hs β).ne'), Real.log_pow]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem boxFull4D_ne_one (L : ℕ) (μ : Fin 4) : boxFull4D L μ ≠ 1 := by
  fin_cases μ <;> simp [boxFull4D]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem boxHalf4D_ne_one {L : ℕ} (hL : 2 ≤ L) (μ : Fin 4) : boxHalf4D L μ ≠ 1 := by
  fin_cases μ <;> simp [boxHalf4D]
  omega

/-- **THE COMPARISON OF THE TWO BOXES FROM THE SIXTH POWER MEAN OF THE NORMALIZED WEIGHT.** For
    a continuous `s`, `lam ≥ 1`, `am ≥ 0`, `ω ≥ 1` with `lam exp am ≤ ω ^ 2` and
    `6 haarMeanPow G s (max β 0) 6 (ω exp (lam am)) ^ 4 ≤ lam am`, at every side `L ≥ 2`:
    `|swapDefect4D G s β L| ≤ (|links of the full box| + 2 |links of the half box|)
      lam am / lam ^ L`. -/
theorem abs_swapDefect4D_le_of_meanPow {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ)
    [NeZero L] (hL2 : 2 ≤ L) {lam am ω : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am) (hω : 1 ≤ ω)
    (hlω : lam * Real.exp am ≤ ω ^ 2)
    (hsmall : 6 * (haarMeanPow G s (max β 0) 6 * (ω * Real.exp (lam * am)) ^ 4) ≤ lam * am) :
    |swapDefect4D G s β L| ≤
      (Fintype.card (Link4D (boxFull4D L)) : ℝ) * (lam * am / lam ^ L) +
        2 * ((Fintype.card (Link4D (boxHalf4D L)) : ℝ) * (lam * am / lam ^ L)) := by
  have hL : 0 < L := NeZero.pos L
  have hlam0 : 0 ≤ lam := le_trans zero_le_one hl
  have hM0 : 0 ≤ haarMeanPow G s (max β 0) 6 := haarMeanPow_nonneg G s (max β 0) 6
  have hρ1 : 1 ≤ ω * Real.exp (lam * am) :=
    one_le_mul_of_one_le_of_one_le hω (Real.one_le_exp (mul_nonneg hlam0 ham))
  have hκ : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (_hN : ∀ μ, N μ ≠ 1) (c : Link4D N),
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ plaqLinks p),
        meanPow (probHaar G) (nWeight G (N := N) s (max β 0)) 6 p *
          (ω * Real.exp (lam * am)) ^ (plaqLinks p).card ≤ lam * am := by
    intro N _ hN c
    have hterm : ∀ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ plaqLinks p),
        meanPow (probHaar G) (nWeight G (N := N) s (max β 0)) 6 p *
          (ω * Real.exp (lam * am)) ^ (plaqLinks p).card ≤
        haarMeanPow G s (max β 0) 6 * (ω * Real.exp (lam * am)) ^ 4 := fun p _ ↦ by
      rw [meanPow_nWeight G hN hs (max β 0) 6 p]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (card_plaqLinks_le p)) hM0
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Finset.univ.filter
        (fun p : Plaquette4D N ↦ c ∈ plaqLinks p)).card : ℝ) ≤ 6 := by
      exact_mod_cast card_filter_mem_plaqLinks_le c
    have hnn : 0 ≤ haarMeanPow G s (max β 0) 6 * (ω * Real.exp (lam * am)) ^ 4 :=
      mul_nonneg hM0 (pow_nonneg (le_trans zero_le_one hρ1) _)
    exact (mul_le_mul_of_nonneg_right hcard hnn).trans hsmall
  have hNf : ∀ μ, boxFull4D L μ ≠ 1 := boxFull4D_ne_one L
  have hNh : ∀ μ, boxHalf4D L μ ≠ 1 := boxHalf4D_ne_one hL2
  have hmain := abs_log_integral_cover_sub_two_mul_log_integral_base_le (probHaar G) hL
    (slabCover_links L) (plaqCover_links L) (localWeights_nWeight G hs (max β 0))
    (localWeights_nWeight G hs (max β 0))
    (fun p U V hV ↦ by
      unfold nWeight
      rw [plaqWeight_redPlaq G L s (max β 0) p U V hV])
    (fun p a ha b hb ↦ near_of_mem_plaqLinks L p ha hb)
    (fun b ↦ sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow (probHaar G)
      (localWeights_nWeight G hs (max β 0)) (fun p ↦ two_le_card_plaqLinks p)
      (meanOne_nWeight G hNh hs (max β 0)) (by norm_num : 0 < 6)
      (fun i ↦ card_filter_mem_plaqLinks_le i) hl ham hω hlω (fun c ↦ hκ hNh c) b L)
    (fun b ↦ sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow (probHaar G)
      (localWeights_nWeight G hs (max β 0)) (fun p ↦ two_le_card_plaqLinks p)
      (meanOne_nWeight G hNf hs (max β 0)) (by norm_num : 0 < 6)
      (fun i ↦ card_filter_mem_plaqLinks_le i) hl ham hω hlω (fun c ↦ hκ hNf c) b L)
  rw [log_integral_prod_nWeight G hs (max β 0), log_integral_prod_nWeight G hs (max β 0),
    card_plaquette4D_full, card_plaquette4D_half] at hmain
  unfold swapDefect4D
  rw [dite_eq_left hL]
  change |2 * Real.log (wilsonPartition4D G s (max β 0) (boxHalf4D L)) -
    Real.log (wilsonPartition4D G s (max β 0) (boxFull4D L))| ≤ _
  have e : 2 * Real.log (wilsonPartition4D G s (max β 0) (boxHalf4D L)) -
      Real.log (wilsonPartition4D G s (max β 0) (boxFull4D L)) =
      -(Real.log (wilsonPartition4D G s (max β 0) (boxFull4D L)) -
          ((96 * L ^ 4 : ℕ) : ℝ) * Real.log (haarMean G s (max β 0)) -
        2 * (Real.log (wilsonPartition4D G s (max β 0) (boxHalf4D L)) -
          ((48 * L ^ 4 : ℕ) : ℝ) * Real.log (haarMean G s (max β 0)))) := by
    push_cast
    ring
  rw [e, abs_neg]
  exact hmain

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem exp_one_fifth_le : Real.exp (1 / 5) ≤ 1.2215 := by
  by_contra hcon
  have hlt : (1.2215 : ℝ) < Real.exp (1 / 5) := lt_of_not_ge hcon
  have h5 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 : (1.2215 : ℝ) ^ 5 < Real.exp (1 / 5) ^ 5 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  have h2 : (2.7182818286 : ℝ) < (1.2215 : ℝ) ^ 5 := by norm_num
  linarith [Real.exp_one_lt_d9]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem exp_one_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have hneg : 1 - (1 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hone : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 10)).le
  linarith

/-- **THE COMPARISON OF THE TWO BOXES DECAYS LIKE `2 ^ (-L)` WHEN THE SIXTH POWER MEAN IS AT MOST
    `1 / 340`.** For a continuous `s` with `340 haarMeanPow G s (max β 0) 6 ≤ 1`, at every side
    `L ≥ 2`: `|swapDefect4D G s β L| ≤ (128 / 5) L ^ 4 / 2 ^ L`. -/
theorem abs_swapDefect4D_le_two_pow_of_meanPow {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (hL2 : 2 ≤ L) (hM : 340 * haarMeanPow G s (max β 0) 6 ≤ 1) :
    |swapDefect4D G s β L| ≤ 128 / 5 * (L : ℝ) ^ 4 / 2 ^ L := by
  have hM0 : 0 ≤ haarMeanPow G s (max β 0) 6 := haarMeanPow_nonneg G s (max β 0) 6
  have he5 : Real.exp (2 * (1 / 10)) ≤ 1.2215 := by
    have e : (2 : ℝ) * (1 / 10) = 1 / 5 := by norm_num
    rw [e]
    exact exp_one_fifth_le
  have hρ : ((3 / 2 : ℝ) * Real.exp (2 * (1 / 10))) ^ 4 ≤ 11.271 := by
    have h1 : (3 / 2 : ℝ) * Real.exp (2 * (1 / 10)) ≤ 3 / 2 * 1.2215 :=
      mul_le_mul_of_nonneg_left he5 (by norm_num)
    have h0 : (0 : ℝ) ≤ 3 / 2 * Real.exp (2 * (1 / 10)) :=
      mul_nonneg (by norm_num) (Real.exp_pos _).le
    calc ((3 / 2 : ℝ) * Real.exp (2 * (1 / 10))) ^ 4 ≤ (3 / 2 * 1.2215) ^ 4 :=
          pow_le_pow_left₀ h0 h1 4
      _ ≤ 11.271 := by norm_num
  have hlω : (2 : ℝ) * Real.exp (1 / 10) ≤ (3 / 2 : ℝ) ^ 2 := by
    have := exp_one_tenth_le
    norm_num
    linarith
  have hsmall : 6 * (haarMeanPow G s (max β 0) 6 *
      ((3 / 2 : ℝ) * Real.exp (2 * (1 / 10))) ^ 4) ≤ 2 * (1 / 10) := by
    have h1 : haarMeanPow G s (max β 0) 6 * ((3 / 2 : ℝ) * Real.exp (2 * (1 / 10))) ^ 4 ≤
        haarMeanPow G s (max β 0) 6 * 11.271 := mul_le_mul_of_nonneg_left hρ hM0
    linarith
  have h := abs_swapDefect4D_le_of_meanPow G hs β L hL2 (lam := 2) (am := 1 / 10)
    (ω := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hlω hsmall
  rw [card_link4D_full, card_link4D_half] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

omit [SecondCountableTopology G] in
/-- **The power means of the normalized weight are at most `exp (2 β C) - 1`**, for `β ≥ 0`, a
    continuous `s` with `|s| ≤ C`, and `m > 0`. -/
theorem haarMeanPow_le {s : G → ℝ} (hs : Continuous s) {C : ℝ} (hC : ∀ u, |s u| ≤ C)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) :
    haarMeanPow G s β m ≤ Real.exp (2 * (β * C)) - 1 := by
  have hC0 : 0 ≤ C := (abs_nonneg (s 1)).trans (hC 1)
  have hx0 : 0 ≤ β * C := mul_nonneg hβ hC0
  have hc := haarMean_pos G hs β
  have hup : ∀ g : G, Real.exp (β * s g) ≤ Real.exp (β * C) := fun g ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC g)) hβ)
  have hlo : ∀ g : G, Real.exp (-(β * C)) ≤ Real.exp (β * s g) := fun g ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -C ≤ s g := (abs_le.mp (hC g)).1
    nlinarith
  have hcup : haarMean G s β ≤ Real.exp (β * C) := by
    have h1 := integral_mono (integrable_exp_mul G hs β) (integrable_const _) hup
    simpa [haarMean] using h1
  have hclo : Real.exp (-(β * C)) ≤ haarMean G s β := by
    have h1 := integral_mono (integrable_const _) (integrable_exp_mul G hs β) hlo
    simpa [haarMean] using h1
  have hprod : Real.exp (β * C) * Real.exp (-(β * C)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2x : Real.exp (2 * (β * C)) = Real.exp (β * C) * Real.exp (β * C) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm2x : Real.exp (-(2 * (β * C))) = Real.exp (-(β * C)) * Real.exp (-(β * C)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hη0 : 0 ≤ Real.exp (2 * (β * C)) - 1 := by
    linarith [Real.add_one_le_exp (2 * (β * C))]
  have hpt : ∀ g : G, |Real.exp (β * s g) / haarMean G s β - 1| ≤
      Real.exp (2 * (β * C)) - 1 := by
    intro g
    have hupper : Real.exp (β * s g) / haarMean G s β ≤ Real.exp (2 * (β * C)) := by
      rw [div_le_iff₀ hc, h2x]
      calc Real.exp (β * s g) ≤ Real.exp (β * C) := hup g
        _ = Real.exp (β * C) * (Real.exp (β * C) * Real.exp (-(β * C))) := by
            rw [hprod, mul_one]
        _ ≤ Real.exp (β * C) * (Real.exp (β * C) * haarMean G s β) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hclo (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (β * C) * Real.exp (β * C) * haarMean G s β := by ring
    have hlower : Real.exp (-(2 * (β * C))) ≤ Real.exp (β * s g) / haarMean G s β := by
      rw [le_div_iff₀ hc, hm2x]
      calc Real.exp (-(β * C)) * Real.exp (-(β * C)) * haarMean G s β
          ≤ Real.exp (-(β * C)) * Real.exp (-(β * C)) * Real.exp (β * C) :=
            mul_le_mul_of_nonneg_left hcup
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (-(β * C)) * (Real.exp (β * C) * Real.exp (-(β * C))) := by ring
        _ = Real.exp (-(β * C)) := by rw [hprod, mul_one]
        _ ≤ Real.exp (β * s g) := hlo g
    have hsum : 2 ≤ Real.exp (2 * (β * C)) + Real.exp (-(2 * (β * C))) := by
      linarith [Real.add_one_le_exp (2 * (β * C)), Real.add_one_le_exp (-(2 * (β * C)))]
    rw [abs_le]
    constructor <;> linarith
  have hintle : ∫ g, |Real.exp (β * s g) / haarMean G s β - 1| ^ m ∂(probHaar G) ≤
      (Real.exp (2 * (β * C)) - 1) ^ m := by
    have hcont : Continuous fun g : G ↦ |Real.exp (β * s g) / haarMean G s β - 1| ^ m :=
      ((((Real.continuous_exp.comp (continuous_const.mul hs)).div_const _).sub
        continuous_const).abs).pow m
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    have hint : Integrable (fun g : G ↦ |Real.exp (β * s g) / haarMean G s β - 1| ^ m)
        (probHaar G) :=
      Integrable.mono' (integrable_const B) hcont.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ hB g (Set.mem_univ g))
    have h1 := integral_mono hint (integrable_const ((Real.exp (2 * (β * C)) - 1) ^ m))
      (fun g ↦ pow_le_pow_left₀ (abs_nonneg _) (hpt g) m)
    simpa using h1
  unfold haarMeanPow
  have hm' : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  calc (∫ g, |Real.exp (β * s g) / haarMean G s β - 1| ^ m ∂(probHaar G)) ^ ((1 : ℝ) / m)
      ≤ ((Real.exp (2 * (β * C)) - 1) ^ m) ^ ((1 : ℝ) / m) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m) hintle
          (by positivity)
    _ = Real.exp (2 * (β * C)) - 1 := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast hη0 hm'

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem mul_pow_four_le_two_pow_of_le {L : ℕ} (hL : 31 ≤ L) : 2048 * L ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 31 * n ^ 3 ≤ n ^ 4 := by
      have e4 : n ^ 4 = n * n ^ 3 := by ring
      rw [e4]
      exact Nat.mul_le_mul_right _ hn
    have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h0 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
    have e : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e, e2]
    linarith

/-- **A COLD BOX FROM THE SIDE `31` ON FOR `β C ≤ 1 / 700`.** For a continuous `s` with
    `|s| ≤ C`, `β C ≤ 1 / 700` and `L ≥ 31`: `swapDefect4D G s β L ≤ 1 / 80`. -/
theorem swapDefect4D_le_one_eightieth_of_coupling_le {s : G → ℝ} (hs : Continuous s) {C : ℝ}
    (hC : ∀ u, |s u| ≤ C) {β : ℝ} (hβ : β * C ≤ 1 / 700) {L : ℕ} [NeZero L] (hL : 31 ≤ L) :
    swapDefect4D G s β L ≤ 1 / 80 := by
  have hC0 : 0 ≤ C := (abs_nonneg (s 1)).trans (hC 1)
  have hb0 : 0 ≤ max β 0 := le_max_right β 0
  have hx0 : 0 ≤ max β 0 * C := mul_nonneg hb0 hC0
  have hx : max β 0 * C ≤ 1 / 700 := by
    rcases le_total β 0 with h | h
    · rw [max_eq_right h, zero_mul]
      norm_num
    · rw [max_eq_left h]
      exact hβ
  have hneg : 1 - 2 * (max β 0 * C) ≤ Real.exp (-(2 * (max β 0 * C))) := by
    linarith [Real.add_one_le_exp (-(2 * (max β 0 * C)))]
  have hone : Real.exp (2 * (max β 0 * C)) * Real.exp (-(2 * (max β 0 * C))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp (2 * (max β 0 * C)) * (1 - 2 * (max β 0 * C)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (2 * (max β 0 * C))).le
    linarith
  have hη : Real.exp (2 * (max β 0 * C)) - 1 ≤ 1 / 349 := by
    have h4 : Real.exp (2 * (max β 0 * C)) * (349 / 350) ≤
        Real.exp (2 * (max β 0 * C)) * (1 - 2 * (max β 0 * C)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    linarith
  have hM : 340 * haarMeanPow G s (max β 0) 6 ≤ 1 := by
    have h6 := haarMeanPow_le G hs hC hb0 (m := 6) (by norm_num)
    linarith
  have h := abs_swapDefect4D_le_two_pow_of_meanPow G hs β L (by omega) hM
  have h5 : (2048 : ℝ) * (L : ℝ) ^ 4 ≤ 2 ^ L := by
    exact_mod_cast mul_pow_four_le_two_pow_of_le hL
  have hpos : (0 : ℝ) < 2 ^ L := by positivity
  have hle : 128 / 5 * (L : ℝ) ^ 4 / 2 ^ L ≤ 1 / 80 := by
    rw [div_le_iff₀ hpos]
    linarith
  exact (le_abs_self _).trans (h.trans hle)

end Bound

end

end Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D
