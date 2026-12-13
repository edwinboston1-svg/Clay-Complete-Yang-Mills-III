/-
  Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
  The one-rung conditional weight that every cell of a set is bad is at most the exponential of
  ((1 + θ) times the cost of ANY reference patch of the region, minus the gain of the bad
  cells), times one polynomial constant for each active coarse link and each non-tree link.
-/
import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

/-!
# A Peierls bound for a set of bad cells, at any reference patch of the region

## What it binds

The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed coarse field,
through the one-rung conditional mean `stepSetCondExpect` over the non-tree fine links of a
region of blocks (roots 894, 898), root 920's regional bound of a conditional weight, the mean
path deficit `stapledPathDeficit` of root 918, the plaquette holonomies and the 192 stapled
paths of a coarse link, the plaquettes `cellPlaqFinset` of a cell, and root 852's bad cell event
`cellBadStepEvent`.

## What the module proves

* `RPP0` (`pairDeficit`, `pairDeficit_nonneg`, `pairDeficit_self`, `pairDeficit_one_left`,
  `pairDeficit_comm`, `pairDeficit_mul_left`, `pairDeficit_mul_right`, `pairDeficit_inv`,
  `normSq_sub_le_weighted`, `pairDeficit_triangle_weighted`, `pairDeficit_triangle`,
  `pairDeficit_mul_mul_le`, `pairDeficit_mul4_le`). The deficit `d - s(g⁻¹ h)` of a pair of
  group elements is nonnegative, symmetric, unchanged by a common factor on the left or on the
  right and by taking inverses; for `θ τ = 1`, `θ > 0`:
  `D(g, k) ≤ (1 + θ) D(g, h) + (1 + τ) D(h, k)`; the deficit of two products of two factors is
  at most twice the sum of the deficits of the factors, of four factors at most `16 ε`.
* `RPP1` (`pairDeficit_plaquetteHolonomy4D_le`, `pairDeficit_condStepHol_le`,
  `pairDeficit_fwdTransPath_le`, `pairDeficit_longTwoStep_le`,
  `pairDeficit_stapledPathHolonomy_le`). For two fine fields whose values at every link have a
  deficit at most `ε`: the two holonomies of every plaquette have a deficit at most `16 ε`, and
  the two holonomies of every stapled path of every coarse link at most `112 ε`.
* `RPP2` (`regionalCost`, `plaquetteDeficit_le_of_linkwise`, `stapledPathDeficit_le_of_linkwise`,
  `regionalCost_le_of_linkwise`). THE COST OF A REGION AT A FIELD NEAR A REFERENCE FIELD: with
  `regionalCost = β Σ (plaquette deficits of the region's 1-collar) + a Σ (mean path deficits of
  the coarse values over the region's active coarse links)`,
  `regionalCost U₁ ≤ (1 + θ) regionalCost U₂ + (1 + τ) (16 β |P| + 112 a |A|) ε`.
* `RPP3` (`stapledPathHolonomy_cellLocal_corner_deficit_le`, `stapledPathDeficit_corner_le`,
  `fineBlock4D_of_mem_cellPlaqFinset`, `cellSum_le_of_cellwise`, `smoothCellWireBad`,
  `badCellSet_gain_le`). In a cell whose 96 plaquettes have a deficit at most `δ_f`, every
  stapled path of an outgoing coarse link is within `64 δ_f` of the corner path (the cell-local
  form of the library's corner lemma, here in public form), so the mean path deficit of the
  corner path is at most `64 δ_f`. THE GAIN OF A SET OF BAD CELLS: if every cell of `B` has a
  plaquette of deficit at least `δ_f` or an outgoing coarse link whose value is at least `δ_w`
  from the corner path, `256 δ_f ≤ δ_w`, then for some reference values `v₀`
  `|B| min (β δ_f) (a (δ_w / 2 - 128 δ_f)) ≤ β Σ_P (plaquette deficits) + a Σ_A (Δ(V_ℓ) -
  Δ(v₀_ℓ))` for every plaquette set `P` and link set `A` that hold the cells' own.
* `RPP4` (`regional_badCellSet_stepSetCondExpect_le`, `simple_badCellSet_stepSetCondExpect_le`).
  THE PEIERLS BOUND AT A REFERENCE PATCH: for a region `Λ`, a set `B ⊆ Λ` of cells, a measurable
  event `A` on which every cell of `B` is bad, and ANY patch `c` of the region's non-tree links:
  the one-rung conditional weight of `A` is at most
  `C_K^|active| exp((1 + θ) regionalCost(c) + (1 + τ) (16 β |P| + 112 a |A|) ε
     - |B| min (β δ_f) (a (δ_w / 2 - 128 δ_f))) (M^(2 d²))^|non-tree links|`,
  at every coarse field and every configuration outside the region; and the same for a compact
  connected simple Lie group with the event that every cell of `B` is in `cellBadStepEvent`.

## How it meets the other roots

It is root 920's bound with its two hypotheses discharged down to ONE number: the cost
`regionalCost` of a single reference patch of the region, glued to the configuration outside.
The gain is proved for the library's own bad cell event; the cost near the reference is proved
from the cost at the reference. What the statement `(CW)` of the proof line then asks of a
region is a patch whose cost is below half the gain.

## The domain of the theorems

`RPP0` to `RPP2`: every group with a topology and every continuous unitary representation of
dimension `d`; every pair of lattices, `β ≥ 0`, `a ≥ 0`, `θ > 0`, `θ τ = 1`. `RPP3`, `RPP4`: every
compact group with its Haar measure, `d ≥ 1`, every doubled 4D torus `Nf = 2 Nc`, every region,
coarse field and fine configuration; `0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `M ≥ 1`, `4 d² < ε M²`.
-/

set_option autoImplicit false

namespace Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

noncomputable section

/-! ## Section 0 (`RPP0`). The deficit of a pair of group elements -/

/-- The deficit of the pair `(g, h)`: `d - s(g⁻¹ h)`, half the squared Frobenius distance of the
    two matrices of the representation. -/
def pairDeficit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h : G) : ℝ :=
  (d : ℝ) - charPlaq G R (g⁻¹ * h)

/-- The deficit of a pair is nonnegative. -/
theorem pairDeficit_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h : G) : 0 ≤ pairDeficit R g h := by
  have h1 := (abs_le.mp (abs_charPlaq_le_dim G R (g⁻¹ * h))).2
  unfold pairDeficit
  linarith

/-- The deficit of a pair of equal elements is zero. -/
theorem pairDeficit_self {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) : pairDeficit R g g = 0 := by
  unfold pairDeficit
  rw [inv_mul_cancel, charPlaq_one_dim R, sub_self]

/-- The deficit from the identity is the deficit of the element. -/
theorem pairDeficit_one_left {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (h : G) : pairDeficit R 1 h = (d : ℝ) - charPlaq G R h := by
  unfold pairDeficit
  rw [inv_one, one_mul]

/-- The deficit of a pair is symmetric. -/
theorem pairDeficit_comm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h : G) : pairDeficit R g h = pairDeficit R h g := by
  unfold pairDeficit
  rw [← charPlaq_inv G R (h⁻¹ * g), mul_inv_rev, inv_inv]

/-- A common factor on the left does not change the deficit of a pair. -/
theorem pairDeficit_mul_left {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x g h : G) :
    pairDeficit R (x * g) (x * h) = pairDeficit R g h := by
  unfold pairDeficit
  have e : (x * g)⁻¹ * (x * h) = g⁻¹ * h := by group
  rw [e]

/-- A common factor on the right does not change the deficit of a pair. -/
theorem pairDeficit_mul_right {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h x : G) :
    pairDeficit R (g * x) (h * x) = pairDeficit R g h := by
  unfold pairDeficit
  have e : (g * x)⁻¹ * (h * x) = x⁻¹ * (g⁻¹ * h) * (x⁻¹)⁻¹ := by group
  rw [e, charPlaq_conj G R x⁻¹ (g⁻¹ * h)]

/-- The deficit of the pair of the inverses is the deficit of the pair. -/
theorem pairDeficit_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h : G) : pairDeficit R g⁻¹ h⁻¹ = pairDeficit R g h := by
  unfold pairDeficit
  have e : (g⁻¹)⁻¹ * h⁻¹ = h * (h⁻¹ * g) * h⁻¹ := by group
  rw [e, charPlaq_conj G R h (h⁻¹ * g), ← charPlaq_inv G R (h⁻¹ * g), mul_inv_rev, inv_inv]

/-- The squared distance of complex numbers obeys the triangle inequality with the weights
    `1 + θ` and `1 + τ`, `θ τ = 1`. -/
theorem normSq_sub_le_weighted (x y z : ℂ) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    Complex.normSq (x - z) ≤
      (1 + θ) * Complex.normSq (x - y) + (1 + τ) * Complex.normSq (y - z) := by
  have key : ∀ p q : ℝ,
      (p + q) * (p + q) ≤ (1 + θ) * (p * p) + (1 + τ) * (q * q) := fun p q ↦ by
    have hid : (1 + θ) * (p * p) + (1 + τ) * (q * q) - (p + q) * (p + q) =
        θ * (p - τ * q) ^ 2 := by
      have h1 : θ * (p - τ * q) ^ 2 =
          θ * (p * p) - 2 * (θ * τ) * (p * q) + (θ * τ) * (τ * (q * q)) := by ring
      rw [h1, hθτ]
      ring
    have hnn : 0 ≤ θ * (p - τ * q) ^ 2 := mul_nonneg hθ.le (sq_nonneg _)
    linarith
  have hr := key (x.re - y.re) (y.re - z.re)
  have hi := key (x.im - y.im) (y.im - z.im)
  have er : x.re - y.re + (y.re - z.re) = x.re - z.re := by ring
  have ei : x.im - y.im + (y.im - z.im) = x.im - z.im := by ring
  rw [er] at hr
  rw [ei] at hi
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [hr, hi]

/-- If `θ > 0` and `θ τ = 1` then `τ > 0`. -/
theorem tau_pos_of_mul_eq_one {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) : 0 < τ := by
  by_contra hneg
  have hτ : τ ≤ 0 := not_lt.mp hneg
  have h0 : θ * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le hτ
  linarith

/-- **`RPP0` (`pairDeficit_triangle_weighted`).** The triangle inequality of the deficit with the
    weights `1 + θ` and `1 + τ`, `θ τ = 1`. -/
theorem pairDeficit_triangle_weighted {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) (g h k : G) :
    pairDeficit R g k ≤ (1 + θ) * pairDeficit R g h + (1 + τ) * pairDeficit R h k := by
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have hτθ : τ * θ = 1 := by rw [mul_comm]; exact hθτ
  have h1 := two_deficit_eq R g k
  have h2 := two_deficit_eq R g h
  have h3 := two_deficit_eq R h k
  have hle : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ k i j - R.ρ g i j) ≤
      (1 + τ) * ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ k i j - R.ρ h i j) +
        (1 + θ) * ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ h i j - R.ρ g i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ normSq_sub_le_weighted _ _ _ hτ hτθ
  rw [← h1, ← h2, ← h3] at hle
  unfold pairDeficit
  linarith

/-- The triangle inequality of the deficit, up to the factor `2`. -/
theorem pairDeficit_triangle {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h k : G) :
    pairDeficit R g k ≤ 2 * pairDeficit R g h + 2 * pairDeficit R h k := by
  unfold pairDeficit
  exact deficit_triangle R g h k

/-- The deficit of two products of two factors is at most twice the sum of the deficits of the
    factors. -/
theorem pairDeficit_mul_mul_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g₁ g₂ h₁ h₂ : G) :
    pairDeficit R (g₁ * g₂) (h₁ * h₂) ≤
      2 * pairDeficit R g₁ h₁ + 2 * pairDeficit R g₂ h₂ := by
  have ht := pairDeficit_triangle R (g₁ * g₂) (h₁ * g₂) (h₁ * h₂)
  rw [pairDeficit_mul_right R g₁ h₁ g₂, pairDeficit_mul_left R h₁ g₂ h₂] at ht
  exact ht

/-- The deficit of two products of four factors, each pair of factors of deficit at most `ε`,
    is at most `16 ε`. -/
theorem pairDeficit_mul4_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {ε : ℝ} {g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ : G}
    (e₁ : pairDeficit R g₁ h₁ ≤ ε) (e₂ : pairDeficit R g₂ h₂ ≤ ε)
    (e₃ : pairDeficit R g₃ h₃ ≤ ε) (e₄ : pairDeficit R g₄ h₄ ≤ ε) :
    pairDeficit R (g₁ * g₂ * g₃ * g₄) (h₁ * h₂ * h₃ * h₄) ≤ 16 * ε := by
  have a12 := pairDeficit_mul_mul_le R g₁ g₂ h₁ h₂
  have a34 := pairDeficit_mul_mul_le R g₃ g₄ h₃ h₄
  have a := pairDeficit_mul_mul_le R (g₁ * g₂) (g₃ * g₄) (h₁ * h₂) (h₃ * h₄)
  have eg : g₁ * g₂ * (g₃ * g₄) = g₁ * g₂ * g₃ * g₄ := (mul_assoc (g₁ * g₂) g₃ g₄).symm
  have eh : h₁ * h₂ * (h₃ * h₄) = h₁ * h₂ * h₃ * h₄ := (mul_assoc (h₁ * h₂) h₃ h₄).symm
  rw [eg, eh] at a
  linarith

/-! ## Section 1 (`RPP1`). Two fine fields that are close link by link -/

/-- **`RPP1` (`pairDeficit_plaquetteHolonomy4D_le`).** Two fine fields whose values at every
    link have a deficit at most `ε` have plaquette holonomies of deficit at most `16 ε`. -/
theorem pairDeficit_plaquetteHolonomy4D_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ}
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε) (p : Plaquette4D Nf) :
    pairDeficit R (plaquetteHolonomy4D U₂ p) (plaquetteHolonomy4D U₁ p) ≤ 16 * ε := by
  unfold plaquetteHolonomy4D
  dsimp only
  refine pairDeficit_mul4_le R (hU _) (hU _) ?_ ?_
  · rw [pairDeficit_inv]
    exact hU _
  · rw [pairDeficit_inv]
    exact hU _

/-- The conditional step of two link-wise close fields. -/
theorem pairDeficit_condStepHol_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    pairDeficit R (condStepHol U₂ y ν b) (condStepHol U₁ y ν b) ≤ ε := by
  cases b
  · simp only [condStepHol, Bool.cond_false]
    rw [pairDeficit_self]
    exact hε
  · simp only [condStepHol, Bool.cond_true]
    exact hU _

/-- The transverse path of two link-wise close fields. -/
theorem pairDeficit_fwdTransPath_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    pairDeficit R (fwdTransPath U₂ z η σ) (fwdTransPath U₁ z η σ) ≤ 16 * ε := by
  unfold fwdTransPath
  dsimp only
  exact pairDeficit_mul4_le R (pairDeficit_condStepHol_le R hε hU _ _ _)
    (pairDeficit_condStepHol_le R hε hU _ _ _) (pairDeficit_condStepHol_le R hε hU _ _ _)
    (pairDeficit_condStepHol_le R hε hU _ _ _)

/-- The long step of two link-wise close fields. -/
theorem pairDeficit_longTwoStep_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ}
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε) (z : Site4D Nf) (μ : Fin 4) :
    pairDeficit R (longTwoStep U₂ z μ) (longTwoStep U₁ z μ) ≤ 4 * ε := by
  unfold longTwoStep
  have h := pairDeficit_mul_mul_le R (U₂ (z, μ)) (U₂ (shiftSite4D z μ, μ)) (U₁ (z, μ))
    (U₁ (shiftSite4D z μ, μ))
  have h1 := hU (z, μ)
  have h2 := hU (shiftSite4D z μ, μ)
  linarith

/-- **`RPP1` (`pairDeficit_stapledPathHolonomy_le`).** Two fine fields whose values at every
    link have a deficit at most `ε` have stapled path holonomies of deficit at most `112 ε`, at
    every coarse link and every path. -/
theorem pairDeficit_stapledPathHolonomy_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    pairDeficit R (stapledPathHolonomy U₂ ℓ η σ) (stapledPathHolonomy U₁ ℓ η σ) ≤ 112 * ε := by
  unfold stapledPathHolonomy
  have hT := pairDeficit_fwdTransPath_le R hε hU (dblSite4D ℓ.1) η σ
  have hL := pairDeficit_longTwoStep_le R hU (blockSite4D ℓ.1 η) ℓ.2
  have hT' : pairDeficit R (fwdTransPath U₂ (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹
      (fwdTransPath U₁ (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹ ≤ 16 * ε := by
    rw [pairDeficit_inv]
    exact pairDeficit_fwdTransPath_le R hε hU (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ
  have h1 := pairDeficit_mul_mul_le R (fwdTransPath U₂ (dblSite4D ℓ.1) η σ)
    (longTwoStep U₂ (blockSite4D ℓ.1 η) ℓ.2) (fwdTransPath U₁ (dblSite4D ℓ.1) η σ)
    (longTwoStep U₁ (blockSite4D ℓ.1 η) ℓ.2)
  have h2 := pairDeficit_mul_mul_le R
    (fwdTransPath U₂ (dblSite4D ℓ.1) η σ * longTwoStep U₂ (blockSite4D ℓ.1 η) ℓ.2)
    (fwdTransPath U₂ (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹
    (fwdTransPath U₁ (dblSite4D ℓ.1) η σ * longTwoStep U₁ (blockSite4D ℓ.1 η) ℓ.2)
    (fwdTransPath U₁ (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹
  refine h2.trans ?_
  linarith

/-! ## Section 2 (`RPP2`). The cost of a region at a field near a reference field -/

/-- The cost of a fine field on a region of blocks, at a coarse field: `β` times the sum of the
    plaquette deficits over the plaquettes of the region's 1-collar, plus `a` times the sum of
    the mean path deficits of the coarse values over the region's active coarse links. -/
def regionalCost {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  β * ∑ p ∈ regCollarPlaquettes hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
    a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U ℓ (Vc ℓ)

/-- The plaquette deficit at a field link-wise within `ε` of a reference field. -/
theorem plaquetteDeficit_le_of_linkwise {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {Nf : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ}
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε) (p : Plaquette4D Nf) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p) ≤
      (1 + θ) * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) + (1 + τ) * (16 * ε) := by
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have ht := pairDeficit_triangle_weighted R hθ hθτ 1 (plaquetteHolonomy4D U₂ p)
    (plaquetteHolonomy4D U₁ p)
  rw [pairDeficit_one_left, pairDeficit_one_left] at ht
  have hp := pairDeficit_plaquetteHolonomy4D_le R hU p
  have h3 := mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ 1 + τ)
  linarith

/-- The mean path deficit at a field link-wise within `ε` of a reference field. -/
theorem stapledPathDeficit_le_of_linkwise {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {Nf Nc : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → G} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε) (ℓ : Link4D Nc) (v : G) :
    stapledPathDeficit R U₁ ℓ v ≤
      (1 + θ) * stapledPathDeficit R U₂ ℓ v + (1 + τ) * (112 * ε) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have hτθ : τ * θ = 1 := by rw [mul_comm]; exact hθτ
  have hterm : ∀ (η' : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      (1 + θ) * charPlaq G R ((stapledPathHolonomy U₂ ℓ η' σ)⁻¹ * v) -
          charPlaq G R ((stapledPathHolonomy U₁ ℓ η' σ)⁻¹ * v) ≤
        θ * (d : ℝ) + (1 + τ) * (112 * ε) := fun η' σ ↦ by
    have ht := pairDeficit_triangle_weighted R hτ hτθ (stapledPathHolonomy U₁ ℓ η' σ)
      (stapledPathHolonomy U₂ ℓ η' σ) v
    rw [pairDeficit_comm R (stapledPathHolonomy U₁ ℓ η' σ) (stapledPathHolonomy U₂ ℓ η' σ)]
      at ht
    have hp := pairDeficit_stapledPathHolonomy_le R hε hU ℓ η' σ
    have h3 := mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ 1 + τ)
    have e1 : pairDeficit R (stapledPathHolonomy U₁ ℓ η' σ) v =
        (d : ℝ) - charPlaq G R ((stapledPathHolonomy U₁ ℓ η' σ)⁻¹ * v) := rfl
    have e2 : pairDeficit R (stapledPathHolonomy U₂ ℓ η' σ) v =
        (d : ℝ) - charPlaq G R ((stapledPathHolonomy U₂ ℓ η' σ)⁻¹ * v) := rfl
    rw [e1, e2] at ht
    linarith
  have hsum := Finset.sum_le_sum (s := faceOffsets4D ℓ.2) fun η' _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) fun σ _ ↦ hterm η' σ
  have hR : ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
      (θ * (d : ℝ) + (1 + τ) * (112 * ε)) =
      192 * (θ * (d : ℝ) + (1 + τ) * (112 * ε)) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hR] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold stapledPathDeficit
  linarith

/-- **`RPP2` (`regionalCost_le_of_linkwise`).** THE COST OF A REGION AT A FIELD NEAR A REFERENCE
    FIELD: if the values of `U₁` and `U₂` at every link have a deficit at most `ε`, the cost of
    `U₁` is at most `(1 + θ)` times the cost of `U₂` plus
    `(1 + τ) (16 β |P| + 112 a |A|) ε`. -/
theorem regionalCost_le_of_linkwise {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε) :
    regionalCost R hNf a β Λ Vc U₁ ≤
      (1 + θ) * regionalCost R hNf a β Λ Vc U₂ +
        (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := by
  have hP := Finset.sum_le_sum (s := regCollarPlaquettes hNf Λ) fun p _ ↦
    plaquetteDeficit_le_of_linkwise R hθ hθτ hU p
  have hA := Finset.sum_le_sum (s := regActiveCoarseLinks Nc Λ) fun ℓ _ ↦
    stapledPathDeficit_le_of_linkwise R hθ hθτ hε hU ℓ (Vc ℓ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hP
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hA
  have h1 := mul_le_mul_of_nonneg_left hP hβ
  have h2 := mul_le_mul_of_nonneg_left hA ha
  unfold regionalCost
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## Section 3 (`RPP3`). The corner lemma of a smooth cell; the gain of a set of bad cells -/

private lemma deficit_conj_eq_rpp {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h * u * h⁻¹) = (d : ℝ) - charPlaq G R u := by
  rw [charPlaq_conj G R h u]

private lemma deficit_conj_inv_eq_rpp {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h⁻¹ * u * h) = (d : ℝ) - charPlaq G R u := by
  have heq : h⁻¹ * u * h = h⁻¹ * u * (h⁻¹)⁻¹ := by group
  rw [heq, charPlaq_conj G R h⁻¹ u]

private lemma orientedPlaqHol4D_localCell_deficit_le_rpp
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {U : Link4D Nf → G} {z : Site4D Nc} {δ_f : ℝ}
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (ξ : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) -
      charPlaq G R (orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν) ≤ δ_f := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let q₀ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(μ, ν), hlt⟩)
    have hmem : q₀ ∈ cellPlaqFinset (Nf := Nf) z :=
      Finset.mem_image.mpr ⟨(ξ, ⟨(μ, ν), hlt⟩), Finset.mem_univ _, rfl⟩
    exact hU_cell q₀ hmem
  · let q₁ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(ν, μ), hgt⟩)
    have hinv : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν =
        (plaquetteHolonomy4D U q₁)⁻¹ := by
      unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only [q₁]; group
    rw [hinv, charPlaq_inv G R]
    exact hU_cell q₁ (Finset.mem_image.mpr ⟨(ξ, ⟨(ν, μ), hgt⟩), Finset.mem_univ _,
      rfl⟩)

private lemma shiftSite4D_blockSite4D_false_rpp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_rpp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ζ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    have hupd : Function.update ζ ν (ζ ν) = ζ := Function.update_eq_self ν ζ
    rw [hupd]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_rpp z (hb rfl)

private lemma condStepSite_shift_shift_comm_rpp {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D (shiftSite4D y μ) μ) ν b =
      shiftSite4D (shiftSite4D (condStepSite y ν b) μ) μ := by
  cases b
  · rfl
  · dsimp only [condStepSite, Bool.cond_true]
    funext α
    by_cases hμ : α = μ <;> by_cases hν : α = ν
    · subst hμ; subst hν; simp [shiftSite4D]
    · subst hμ; simp [shiftSite4D, hν]
    · subst hν; simp [shiftSite4D, hμ]
    · simp [shiftSite4D, hμ, hν]

private lemma shift2_dblSite4D_rpp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

private lemma condStepSite_four_from_dbl_rpp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite (condStepSite (condStepSite
      (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)))
      (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) =
      blockSite4D (Nf := Nf) z η := by
  have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · funext ρ
      by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · unfold condStepSite shiftSite4D
        rw [Bool.cond_true, Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  simp only [hcs]
  have hsum : (∑ i : Fin 4,
      Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ; simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  unfold blockSite4D; rw [← hsum, Fin.sum_univ_four]; abel

/-- **`RPP3` (`stapledPathHolonomy_cellLocal_corner_deficit_le`).** In a cell whose 96
    plaquettes have a deficit at most `δ_f`, every stapled path of an outgoing coarse link is
    within the deficit `64 δ_f` of the corner path (the library's cell-local corner lemma,
    restated in public form). -/
theorem stapledPathHolonomy_cellLocal_corner_deficit_le
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {δ_f : ℝ} (hδf : 0 ≤ δ_f)
    (ℓ : Link4D Nc)
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    (d : ℝ) - charPlaq G R
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤
      64 * δ_f := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hstep_lasso : ∀ (ζ : Fin 4 → Bool) (_hζμ : ζ ℓ.2 = false)
      (P Q : G) (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) →
      let y := blockSite4D (Nf := Nf) ℓ.1 ζ
      let z := shiftSite4D (shiftSite4D y ℓ.2) ℓ.2
      let Γ_a := P * longTwoStep U y ℓ.2 * Q⁻¹
      let Γ_b := (P * condStepHol U y ν b) * longTwoStep U (condStepSite y ν b) ℓ.2 *
        (Q * condStepHol U z ν b)⁻¹
      (d : ℝ) - charPlaq G R (Γ_b⁻¹ * Γ_a) ≤ 4 * δ_f := by
    intro ζ hζμ P Q ν b hb_ne y z Γ_a Γ_b
    let W_A := longTwoStep U y ℓ.2
    let W_B := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) ℓ.2 *
      (condStepHol U z ν b)⁻¹
    have hconj : Γ_b⁻¹ * Γ_a = Q * (W_B⁻¹ * W_A) * Q⁻¹ := by
      dsimp only [Γ_a, Γ_b, W_A, W_B]; group
    rw [hconj, deficit_conj_eq_rpp R Q]
    have hlasso := lasso_two_step_wire_ratio_eq U y (μ := ℓ.2) (ν := ν) b hb_ne
    dsimp only at hlasso; rw [hlasso]
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, charPlaq_one_dim, sub_self]
      linarith only [hδf]
    · simp only [↓reduceIte]
      have hne : ℓ.2 ≠ ν := (hb_ne hb).symm
      have hm := deficit_mul_le R
        ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
          orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
          U (shiftSite4D y ℓ.2, ℓ.2))
        (W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A)
      rw [deficit_conj_inv_eq_rpp R, deficit_conj_inv_eq_rpp R] at hm
      have hsh_y : shiftSite4D y ℓ.2 =
          blockSite4D (Nf := Nf) ℓ.1 (Function.update ζ ℓ.2 true) :=
        shiftSite4D_blockSite4D_false_rpp ℓ.1 hζμ
      have hp1 : (d : ℝ) -
          charPlaq G R (orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν) ≤ δ_f := by
        rw [hsh_y]; exact orientedPlaqHol4D_localCell_deficit_le_rpp R hU_cell _ hne
      have hp2 := orientedPlaqHol4D_localCell_deficit_le_rpp R hU_cell ζ hne
      linarith only [hm, hp1, hp2]
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    dsimp only [ζ1]
    by_cases h : σ 0 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ0_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    dsimp only [ζ2]
    by_cases h : σ 1 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ1_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ1_μ
  have hζ3_μ : ζ3 ℓ.2 = false := by
    dsimp only [ζ3]
    by_cases h : σ 2 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ2_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ2_μ
  let y0 := dblSite4D (Nf := Nf) ℓ.1
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let y4 := condStepSite y3 (σ 3) (η (σ 3))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_rpp ℓ.1 _ (fun _ ↦ rfl)
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_rpp ℓ.1 _ h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_rpp ℓ.1 _ h2_ν
  have hy4 : y4 = blockSite4D (Nf := Nf) ℓ.1 η := condStepSite_four_from_dbl_rpp ℓ.1 η σ
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_rpp hNf ℓ.1 ℓ.2).symm
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 := by
    dsimp only [z1, y1]; rw [hz0, condStepSite_shift_shift_comm_rpp]
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 := by
    dsimp only [z2, y2]; rw [hz1, condStepSite_shift_shift_comm_rpp]
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 := by
    dsimp only [z3, y3]; rw [hz2, condStepSite_shift_shift_comm_rpp]
  let c0 := condStepHol U y0 (σ 0) (η (σ 0))
  let c1 := condStepHol U y1 (σ 1) (η (σ 1))
  let c2 := condStepHol U y2 (σ 2) (η (σ 2))
  let c3 := condStepHol U y3 (σ 3) (η (σ 3))
  let d0 := condStepHol U z0 (σ 0) (η (σ 0))
  let d1 := condStepHol U z1 (σ 1) (η (σ 1))
  let d2 := condStepHol U z2 (σ 2) (η (σ 2))
  let d3 := condStepHol U z3 (σ 3) (η (σ 3))
  let Γ0 := (1 : G) * longTwoStep U y0 ℓ.2 * (1 : G)⁻¹
  let Γ1 := ((1 : G) * c0) * longTwoStep U y1 ℓ.2 * ((1 : G) * d0)⁻¹
  let Γ2 := (((1 : G) * c0) * c1) * longTwoStep U y2 ℓ.2 * (((1 : G) * d0) * d1)⁻¹
  let Γ3 := ((((1 : G) * c0) * c1) * c2) * longTwoStep U y3 ℓ.2 *
    ((((1 : G) * d0) * d1) * d2)⁻¹
  let Γ4 := (((((1 : G) * c0) * c1) * c2) * c3) * longTwoStep U y4 ℓ.2 *
    (((((1 : G) * d0) * d1) * d2) * d3)⁻¹
  have hne_of_true : ∀ i : Fin 4, η (σ i) = true → σ i ≠ ℓ.2 := fun i hi heq ↦ by
    rw [heq, hημ] at hi; cases hi
  have hs0 : (d : ℝ) - charPlaq G R (Γ1⁻¹ * Γ0) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ0 hζ0_μ 1 1 (σ 0) (η (σ 0)) (hne_of_true 0)
    dsimp only at h; rw [← hy0, ← hz0] at h; exact h
  have hs1 : (d : ℝ) - charPlaq G R (Γ2⁻¹ * Γ1) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ1 hζ1_μ (1 * c0) (1 * d0) (σ 1) (η (σ 1)) (hne_of_true 1)
    dsimp only at h; rw [← hy1, ← hz1] at h; exact h
  have hs2 : (d : ℝ) - charPlaq G R (Γ3⁻¹ * Γ2) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ2 hζ2_μ (1 * c0 * c1) (1 * d0 * d1) (σ 2) (η (σ 2)) (hne_of_true 2)
    dsimp only at h; rw [← hy2, ← hz2] at h; exact h
  have hs3 : (d : ℝ) - charPlaq G R (Γ4⁻¹ * Γ3) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ3 hζ3_μ (1 * c0 * c1 * c2) (1 * d0 * d1 * d2)
      (σ 3) (η (σ 3)) (hne_of_true 3)
    dsimp only at h; rw [← hy3, ← hz3] at h; exact h
  have hΓ4_eq : Γ4 = stapledPathHolonomy U ℓ η σ := by
    dsimp only [Γ4, c0, c1, c2, c3, d0, d1, d2, d3]
    rw [hy4]; unfold stapledPathHolonomy fwdTransPath
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]; group
  have htel : (stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U y0 ℓ.2 =
      ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) * ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0)) := by
    rw [← hΓ4_eq]; dsimp only [Γ0]; group
  rw [htel]
  have hm1 := deficit_mul_le R ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ *
    Γ0))
  have hm2 := deficit_mul_le R (Γ4⁻¹ * Γ3) (Γ3⁻¹ * Γ2)
  have hm3 := deficit_mul_le R (Γ2⁻¹ * Γ1) (Γ1⁻¹ * Γ0)
  linarith only [hm1, hm2, hm3, hs0, hs1, hs2, hs3]

/-- The mean path deficit of the corner path of a coarse link whose cell has plaquettes of
    deficit at most `δ_f` is at most `64 δ_f`. -/
theorem stapledPathDeficit_corner_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {U : Link4D Nf → G} {δ_f : ℝ} (hδf : 0 ≤ δ_f)
    (ℓ : Link4D Nc)
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f) :
    stapledPathDeficit R U ℓ (longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤ 64 * δ_f := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hsum : ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), ((d : ℝ) - 64 * δ_f) ≤
      ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G R
          ((stapledPathHolonomy U ℓ η' σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) :=
    Finset.sum_le_sum fun η' hη' ↦ Finset.sum_le_sum fun σ _ ↦ by
      have h := stapledPathHolonomy_cellLocal_corner_deficit_le R hNf hδf ℓ hU_cell hη' σ
      linarith
  have hR : ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), ((d : ℝ) - 64 * δ_f) =
      192 * ((d : ℝ) - 64 * δ_f) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hR] at hsum
  unfold stapledPathDeficit
  linarith

/-- A plaquette of the cell `z` is based in the block `z`. -/
theorem fineBlock4D_of_mem_cellPlaqFinset {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {q : Plaquette4D Nf}
    (hq : q ∈ cellPlaqFinset (Nf := Nf) z) : fineBlock4D hNf q.1 = z := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
  exact fineBlock4D_blockSite4D hNf z x.1

/-- Nonnegative plaquette terms and nonnegative coarse link terms: if every cell of `B` has
    `m ≤ β (sum over the cell's plaquettes) + a (sum over its four outgoing links)`, then
    `|B| m ≤ β (sum over P) + a (sum over A)` for every `P`, `A` that hold the cells' own. -/
theorem cellSum_le_of_cellwise {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β a m : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (B : Finset (Site4D Nc)) (P : Finset (Plaquette4D Nf)) (A : Finset (Link4D Nc))
    (hP : ∀ z ∈ B, cellPlaqFinset (Nf := Nf) z ⊆ P)
    (hA : ∀ z ∈ B, ∀ μ : Fin 4, (z, μ) ∈ A)
    (D : Plaquette4D Nf → ℝ) (T : Link4D Nc → ℝ) (hD : ∀ p, 0 ≤ D p) (hT : ∀ ℓ, 0 ≤ T ℓ)
    (hcell : ∀ z ∈ B,
      m ≤ β * ∑ q ∈ cellPlaqFinset (Nf := Nf) z, D q + a * ∑ μ : Fin 4, T (z, μ)) :
    (B.card : ℝ) * m ≤ β * ∑ p ∈ P, D p + a * ∑ ℓ ∈ A, T ℓ := by
  classical
  have h1 : ∑ z ∈ B, ∑ q ∈ cellPlaqFinset (Nf := Nf) z, D q ≤ ∑ p ∈ P, D p := by
    have hdisj : (↑B : Set (Site4D Nc)).PairwiseDisjoint
        (fun z ↦ cellPlaqFinset (Nf := Nf) z) := by
      intro z _ z' _ hne
      change Disjoint (cellPlaqFinset (Nf := Nf) z) (cellPlaqFinset (Nf := Nf) z')
      exact Finset.disjoint_left.mpr fun q hq hq' ↦ hne
        ((fineBlock4D_of_mem_cellPlaqFinset hNf hq).symm.trans
          (fineBlock4D_of_mem_cellPlaqFinset hNf hq'))
    calc ∑ z ∈ B, ∑ q ∈ cellPlaqFinset (Nf := Nf) z, D q
        = ∑ p ∈ B.biUnion (fun z ↦ cellPlaqFinset (Nf := Nf) z), D p :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p ∈ P, D p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hP)
            fun p _ _ ↦ hD p
  have h2 : ∑ z ∈ B, ∑ μ : Fin 4, T (z, μ) ≤ ∑ ℓ ∈ A, T ℓ := by
    calc ∑ z ∈ B, ∑ μ : Fin 4, T (z, μ)
        = ∑ ℓ ∈ B ×ˢ (Finset.univ : Finset (Fin 4)), T ℓ := by
          rw [Finset.sum_product]
      _ ≤ ∑ ℓ ∈ A, T ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ ↦ hA ℓ.1 (Finset.mem_product.mp hℓ).1 ℓ.2) fun ℓ _ _ ↦ hT ℓ
  have h3 := Finset.sum_le_sum hcell
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hβ
  have h5 := mul_le_mul_of_nonneg_left h2 ha
  linarith

/-- The coarse link `ℓ` leaves a cell whose 96 plaquettes have a deficit at most `δ_f`, and its
    coarse value is at least `δ_w` from the corner path of the cell. -/
def smoothCellWireBad {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (δ_f δ_w : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) (ℓ : Link4D Nc) : Prop :=
  (∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f) ∧
    δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ)

/-- **`RPP3` (`badCellSet_gain_le`).** THE GAIN OF A SET OF BAD CELLS. If every cell of `B` has
    a plaquette of deficit at least `δ_f` or an outgoing coarse link whose value is at least
    `δ_w` from the corner path, and `256 δ_f ≤ δ_w`, then for some reference values `v₀`:
    `|B| min (β δ_f) (a (δ_w / 2 - 128 δ_f))` is at most `β` times the plaquette deficits over
    `P` plus `a` times the sum over `A` of `Δ(V_ℓ) - Δ(v₀_ℓ)`. -/
theorem badCellSet_gain_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β δ_f δ_w : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    (B : Finset (Site4D Nc)) (P : Finset (Plaquette4D Nf)) (A : Finset (Link4D Nc))
    (hP : ∀ z ∈ B, cellPlaqFinset (Nf := Nf) z ⊆ P)
    (hA : ∀ z ∈ B, ∀ μ : Fin 4, (z, μ) ∈ A)
    (U : Link4D Nf → G) (V : Link4D Nc → G)
    (hbad : ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U (dblSite4D z) μ)⁻¹ * V (z, μ)))) :
    ∃ v₀ : Link4D Nc → G,
      (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
        β * ∑ p ∈ P, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
          a * ∑ ℓ ∈ A,
            (stapledPathDeficit R U ℓ (V ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) := by
  classical
  obtain ⟨v₀, hv₀p, hv₀n⟩ : ∃ v₀ : Link4D Nc → G,
      (∀ ℓ : Link4D Nc, smoothCellWireBad R δ_f δ_w U V ℓ →
        v₀ ℓ = longTwoStep U (dblSite4D ℓ.1) ℓ.2) ∧
      (∀ ℓ : Link4D Nc, ¬ smoothCellWireBad R δ_f δ_w U V ℓ → v₀ ℓ = V ℓ) :=
    ⟨fun ℓ ↦ if smoothCellWireBad R δ_f δ_w U V ℓ then longTwoStep U (dblSite4D ℓ.1) ℓ.2
        else V ℓ,
      fun ℓ h ↦ ite_eq_left h, fun ℓ h ↦ ite_eq_right h⟩
  refine ⟨v₀, ?_⟩
  have hg₀ : 0 ≤ δ_w / 2 - 128 * δ_f := by linarith
  have ht_cond : ∀ ℓ : Link4D Nc, smoothCellWireBad R δ_f δ_w U V ℓ →
      δ_w / 2 - 128 * δ_f ≤
        stapledPathDeficit R U ℓ (V ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ) := fun ℓ hc ↦ by
    have hv := hv₀p ℓ hc
    have h1 := half_deficit_sub_le_stapledPathDeficit G R U ℓ (V ℓ) (v₀ ℓ)
    have h2 := stapledPathDeficit_corner_le R hNf hδf ℓ hc.1
    have h3 := hc.2
    rw [hv] at h1 ⊢
    linarith
  have ht_nn : ∀ ℓ : Link4D Nc,
      0 ≤ stapledPathDeficit R U ℓ (V ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ) := fun ℓ ↦ by
    by_cases hc : smoothCellWireBad R δ_f δ_w U V ℓ
    · exact hg₀.trans (ht_cond ℓ hc)
    · rw [hv₀n ℓ hc, sub_self]
  have hd_nn : ∀ p : Plaquette4D Nf,
      0 ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) := fun p ↦ by
    have h := (abs_le.mp (abs_charPlaq_le_dim G R (plaquetteHolonomy4D U p))).2
    linarith
  refine cellSum_le_of_cellwise hNf hβ ha B P A hP hA
    (fun p ↦ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))
    (fun ℓ ↦ stapledPathDeficit R U ℓ (V ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ))
    hd_nn ht_nn fun z hz ↦ ?_
  show min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
    β * ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) +
      a * ∑ μ : Fin 4, (stapledPathDeficit R U (z, μ) (V (z, μ)) -
        stapledPathDeficit R U (z, μ) (v₀ (z, μ)))
  have hplaq_nn : 0 ≤ ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) :=
    Finset.sum_nonneg fun q _ ↦ hd_nn q
  have hlink_nn : 0 ≤ ∑ μ : Fin 4, (stapledPathDeficit R U (z, μ) (V (z, μ)) -
      stapledPathDeficit R U (z, μ) (v₀ (z, μ))) :=
    Finset.sum_nonneg fun μ _ ↦ ht_nn (z, μ)
  have hrough : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) →
      min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
        β * ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) +
          a * ∑ μ : Fin 4, (stapledPathDeficit R U (z, μ) (V (z, μ)) -
            stapledPathDeficit R U (z, μ) (v₀ (z, μ))) := fun q hq hqδ ↦ by
    have hsingle : (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤
        ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) :=
      Finset.single_le_sum
        (f := fun q ↦ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q))
        (fun q _ ↦ hd_nn q) hq
    have h1 := mul_le_mul_of_nonneg_left (hqδ.trans hsingle) hβ
    have h2 := mul_nonneg ha hlink_nn
    have h3 := min_le_left (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))
    linarith
  by_cases hsm : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f
  · rcases hbad z hz with ⟨q, hq, hqδ⟩ | ⟨μ, hμ⟩
    · exact hrough q hq hqδ
    · have hc : smoothCellWireBad R δ_f δ_w U V (z, μ) := And.intro hsm hμ
      have hsingle : stapledPathDeficit R U (z, μ) (V (z, μ)) -
          stapledPathDeficit R U (z, μ) (v₀ (z, μ)) ≤
          ∑ μ : Fin 4, (stapledPathDeficit R U (z, μ) (V (z, μ)) -
            stapledPathDeficit R U (z, μ) (v₀ (z, μ))) :=
        Finset.single_le_sum
          (f := fun μ : Fin 4 ↦ stapledPathDeficit R U (z, μ) (V (z, μ)) -
            stapledPathDeficit R U (z, μ) (v₀ (z, μ)))
          (fun μ _ ↦ ht_nn (z, μ)) (Finset.mem_univ μ)
      have h1 := mul_le_mul_of_nonneg_left ((ht_cond (z, μ) hc).trans hsingle) ha
      have h2 := mul_nonneg hβ hplaq_nn
      have h3 := min_le_right (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))
      linarith
  · have hex : ∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) := by
      by_contra hno
      refine hsm fun q hq ↦ ?_
      by_contra hgt
      exact hno ⟨q, hq, (not_le.mp hgt).le⟩
    obtain ⟨q, hq, hqδ⟩ := hex
    exact hrough q hq hqδ

/-! ## Section 4 (`RPP4`). The Peierls bound at a reference patch -/

/-- **`RPP4` (`regional_badCellSet_stepSetCondExpect_le`).** THE PEIERLS BOUND AT A REFERENCE
    PATCH. For a region `Λ` of blocks, a set `B ⊆ Λ` of cells, a measurable event `A` on which
    every cell of `B` is bad (a plaquette of deficit at least `δ_f`, or an outgoing coarse link
    at least `δ_w` from the corner path), and ANY patch `c` of the region's non-tree links, the
    one-rung conditional weight of `A` is at most
    `C_K^|active| exp((1 + θ) regionalCost(c) + (1 + τ) (16 β |P| + 112 a |A|) ε
       - |B| min (β δ_f) (a (δ_w / 2 - 128 δ_f))) (M^(2 d²))^|non-tree links|`,
    at every coarse field and every configuration outside the region. -/
theorem regional_badCellSet_stepSetCondExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c : Subtype (regNonTreeLinkSet hNf Λ) → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β (regNonTreeLinkSet hNf Λ)
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + θ) *
              regionalCost R hNf a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) c U) +
            (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) -
          (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) := by
  have hε : 0 < ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := not_lt.mp hneg
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
    linarith
  have hPsub : ∀ z ∈ B, cellPlaqFinset (Nf := Nf) z ⊆ regCollarPlaquettes hNf Λ :=
    fun z hz q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, by
      show fineBlock4D hNf q.1 ∈ regCollarBlocks Nc 1 Λ
      rw [fineBlock4D_of_mem_cellPlaqFinset hNf hq]
      exact subset_regCollarBlocks 1 Λ (hB hz)⟩
  have hAsub : ∀ z ∈ B, ∀ μ : Fin 4, (z, μ) ∈ regActiveCoarseLinks Nc Λ :=
    fun z hz μ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hB hz)⟩
  refine regional_stepSetCondExpect_indicator_le G R hd hNf ha β Λ hM hMε hA Vc U c
    (fun u hu ↦ ?_) (fun u' hu' ↦ ?_)
  · exact badCellSet_gain_le G R hNf ha hβ hδf hgap B (regCollarPlaquettes hNf Λ)
      (regActiveCoarseLinks Nc Λ) hPsub hAsub (patchLinks (regNonTreeLinkSet hNf Λ) u U) Vc
      (hAbad _ hu)
  · have hlink : ∀ e : Link4D Nf,
        pairDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) c U e)
          (patchLinks (regNonTreeLinkSet hNf Λ) u' U e) ≤ ε := fun e ↦ by
      by_cases hS : regNonTreeLinkSet hNf Λ e
      · rw [patchLinks_of_pos _ c U hS, patchLinks_of_pos _ u' U hS]
        exact (hu' ⟨e, hS⟩).le
      · rw [patchLinks_of_neg _ c U hS, patchLinks_of_neg _ u' U hS, pairDeficit_self]
        exact hε.le
    exact regionalCost_le_of_linkwise R hNf ha hβ hθ hθτ hε.le Λ Vc hlink

/-- **`RPP4` (`simple_badCellSet_stepSetCondExpect_le`).** The Peierls bound at a reference
    patch for a compact connected simple Lie group, with the event that every cell of `B` is in
    the library's bad cell event `cellBadStepEvent` at the coarse field. -/
theorem simple_badCellSet_stepSetCondExpect_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : Subtype (regNonTreeLinkSet hNf Λ) → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Λ)
        ((⋂ z ∈ B, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + θ) *
              regionalCost L.carrier.rep hNf a β Λ Vc
                (patchLinks (regNonTreeLinkSet hNf Λ) c U) +
            (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) -
          (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^
          Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) := by
  have hmeas : MeasurableSet
      (⋂ z ∈ B, {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) :=
    Finset.measurableSet_biInter B fun z _ ↦
      measurableSet_preimage (measurable_const.prodMk measurable_id)
        (measurableSet_cellBadStepEvent L hNf δ_f δ_w z)
  exact regional_badCellSet_stepSetCondExpect_le G L.carrier.rep
    (le_trans (by norm_num) L.hrepDim) hNf ha hβ Λ B hB hδf hgap hM hMε hθ hθτ hmeas Vc U
    (fun U' hU' z hz ↦ Set.mem_iInter₂.mp hU' z hz) c

end

end Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
