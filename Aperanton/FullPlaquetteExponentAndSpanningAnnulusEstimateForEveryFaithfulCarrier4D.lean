/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D

/-!
# The full plaquette exponent and the spanning annulus estimate of every faithful carrier

The order of work of 2026-12-19, item 38: the source estimates of the test case, for the chosen
carrier of every group.

A continuous class function `s` with `s u⁻¹ = s u` and a map `ι` of the group into a Euclidean
space with `s (B A⁻¹) = s 1 − ‖ι A − ι B‖²` has the deficit `s 1 − s g` equal to the squared
distance of `ι g` from `ι 1`.  The deficit of a product is then at most the square of the sum of
the roots of the deficits of its factors, and the product of the six faces of a cube gives the
deficit of one face at most five times the sum of the deficits of the other five.  With the
positivity under one reflection of the Wilson measure this bounds the exponential of the deficit
of one plaquette at the full strength `β` by `exp (25 r)`, the image lying in dimension `2 r`.

Every continuous unitary representation of dimension `d` is such a map with `r = d²`: its matrix
entries, real and imaginary parts, divided by `√2`.  So the bound `exp (25 d²)` holds at every
coupling for the plaquette function of every carrier (`carrier_exp_plaquette_deficit_le`; for
a compact connected simple datum `simple_exp_plaquette_deficit_le`), where
`CarrierSmallBallRate4D` holds `carrierRateConst d * β ^ (16 d²)`, and with it

* the probability of a deficit of at least `δ` at most `exp (25 d²) exp (−β δ)`
  (`carrier_plaquette_largeField`, `simple_plaquette_largeField`);

* the exponential of the annulus mean of the cube field at every strength up to `d β`
  (`carrier_annulus`), on every even cube of side at least four;
* on the diagonal two-loop sequence of a faithful carrier the first clause of the scalar
  statement `CoverSpanningCutSetLayer2AHyp` at the radii below the crossover
  (`carrier_diagonal`), with no further hypothesis;
* that clause at every radius of the ultraviolet window from the finite restricted orders above
  the crossover (`carrier_spanning_estimate`).

For the group SU(2) the last two are `su2_diagonal` and `su2_spanning_estimate`, with the
constant `exp 100` in the place of `exp 50`.
-/
namespace Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D

open MeasureTheory Filter Topology
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open private orientedLoop4D cube_bianchi_product_4D plaquetteHolonomy4D_mkOrderedPlaq4D
  wilson_exp_plaquette_deficit_le_exp25r_of_embedding five_term_sq_le from
  Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false
noncomputable section

/-! ## A class function that is a squared distance -/

section Embedded

variable {G : Type*} [Group G] {s : G → ℝ} {r : ℕ} {ι : G → Fin (2 * r) → ℝ}

/-- The root of a sum of squares is subadditive. -/
theorem sqrt_sum_sq_add_le {m : ℕ} (f g : Fin m → ℝ) :
    Real.sqrt (∑ k, (f k + g k) ^ 2) ≤
      Real.sqrt (∑ k, f k ^ 2) + Real.sqrt (∑ k, g k ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  have hf : Real.sqrt (∑ k, f k ^ 2) ^ 2 = ∑ k, f k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg : Real.sqrt (∑ k, g k ^ 2) ^ 2 = ∑ k, g k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have he : ∑ k, (f k + g k) ^ 2 = ∑ k, f k ^ 2 + 2 * ∑ k, f k * g k + ∑ k, g k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [he, add_sq, hf, hg]
  linarith only [hcs]

/-- The deficit is the squared distance from the image of the unit. -/
theorem embedded_deficit_eq
    (hι : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2) (g : G) :
    s 1 - s g = ∑ k : Fin (2 * r), (ι 1 k - ι g k) ^ 2 := by
  have h := hι 1 g
  rw [inv_one, mul_one] at h
  rw [h, sub_sub_cancel]

theorem embedded_deficit_nonneg
    (hι : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2) (g : G) :
    0 ≤ s 1 - s g := by
  rw [embedded_deficit_eq hι g]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The root of the deficit of a product is at most the sum of the roots of the deficits. -/
theorem sqrt_deficit_mul_le (hc : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hι : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2) (g h : G) :
    Real.sqrt (s 1 - s (g * h)) ≤ Real.sqrt (s 1 - s g) + Real.sqrt (s 1 - s h) := by
  have e1 : s 1 - s (g * h) =
      ∑ k : Fin (2 * r), ((ι 1 k - ι g k) + (ι g k - ι (g * h) k)) ^ 2 := by
    rw [embedded_deficit_eq hι (g * h)]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have e3 : s 1 - s h = ∑ k : Fin (2 * r), (ι g k - ι (g * h) k) ^ 2 := by
    have h0 := hι g (g * h)
    rw [hc g h] at h0
    rw [h0, sub_sub_cancel]
  rw [e1, embedded_deficit_eq hι g, e3]
  exact sqrt_sum_sq_add_le _ _

/-- The deficit of one face of a cube is at most five times the sum of the deficits of the
other five. -/
theorem embedded_cube_bianchi {N : Fin 4 → ℕ}
    (hc : ∀ h u : G, s (h * u * h⁻¹) = s u) (hi : ∀ u : G, s u⁻¹ = s u)
    (hι : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2)
    (U : Link4D N → G) (p : Plaquette4D N) (ρ : Fin 4)
    (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) :
    s 1 - s (plaquetteHolonomy4D U p) ≤
      5 * ∑ i : Fin 5,
        (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hμν : μ ≠ ν := ne_of_lt hlt
  have hbi := cube_bianchi_product_4D U x hμν hρ1.symm hρ2.symm
  obtain ⟨F2, hF2⟩ : ∃ F2 : G,
      F2 = U (x, μ) * orientedLoop4D U (shiftSite4D x μ) ν ρ * (U (x, μ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : G,
      F3 = U (x, ν) * orientedLoop4D U (shiftSite4D x ν) μ ρ * (U (x, ν))⁻¹ := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : G,
      F4 = U (x, ρ) * orientedLoop4D U (shiftSite4D x ρ) μ ν * (U (x, ρ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ F5 : G, F5 = orientedLoop4D U x μ ρ := ⟨_, rfl⟩
  obtain ⟨F6, hF6⟩ : ∃ F6 : G, F6 = orientedLoop4D U x ν ρ := ⟨_, rfl⟩
  rw [← hF2, ← hF3, ← hF4, ← hF5, ← hF6] at hbi
  have hnn : ∀ g : G, 0 ≤ s 1 - s g := embedded_deficit_nonneg hι
  have hmk : ∀ (y : Site4D N) (a b : Fin 4) (hab : a ≠ b),
      s (plaquetteHolonomy4D U (mkOrderedPlaq4D y a b hab)) = s (orientedLoop4D U y a b) := by
    intro y a b hab
    rcases plaquetteHolonomy4D_mkOrderedPlaq4D U y a b hab with h | h
    · rw [h]
    · rw [h, hi]
  have e1 : s (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩)) = s (F2 * F5 * F4 * F6⁻¹ * F3⁻¹) :=
    congrArg s hbi
  have e2 : s F2 =
      s (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 0)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 0 =
        mkOrderedPlaq4D (shiftSite4D x μ) ν ρ hρ2.symm := rfl
    rw [hface, hmk, hF2]
    exact hc _ _
  have e3 : s F3⁻¹ =
      s (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 1)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 1 =
        mkOrderedPlaq4D (shiftSite4D x ν) μ ρ hρ1.symm := rfl
    rw [hface, hmk, hi, hF3]
    exact hc _ _
  have e4 : s F4 =
      s (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 2)) := by
    have hface : plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 2) =
        orientedLoop4D U (shiftSite4D x ρ) μ ν := rfl
    rw [hface, hF4]
    exact hc _ _
  have e5 : s F5 =
      s (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 3)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 3 =
        mkOrderedPlaq4D x μ ρ hρ1.symm := rfl
    rw [hface, hmk, hF5]
  have e6 : s F6⁻¹ =
      s (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 4)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 4 =
        mkOrderedPlaq4D x ν ρ hρ2.symm := rfl
    rw [hface, hmk, hi, hF6]
  have h1' := sqrt_deficit_mul_le hc hι (F2 * F5 * F4 * F6⁻¹) F3⁻¹
  have h2' := sqrt_deficit_mul_le hc hι (F2 * F5 * F4) F6⁻¹
  have h3' := sqrt_deficit_mul_le hc hι (F2 * F5) F4
  have h4' := sqrt_deficit_mul_le hc hι F2 F5
  have hsum : Real.sqrt (s 1 - s (F2 * F5 * F4 * F6⁻¹ * F3⁻¹)) ≤
      Real.sqrt (s 1 - s F2) + Real.sqrt (s 1 - s F3⁻¹) + Real.sqrt (s 1 - s F4) +
        Real.sqrt (s 1 - s F5) + Real.sqrt (s 1 - s F6⁻¹) := by
    linarith only [h1', h2', h3', h4']
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
  rw [Real.sq_sqrt (hnn _)] at hsq
  have hcs := five_term_sq_le (Real.sqrt (s 1 - s F2)) (Real.sqrt (s 1 - s F3⁻¹))
    (Real.sqrt (s 1 - s F4)) (Real.sqrt (s 1 - s F5)) (Real.sqrt (s 1 - s F6⁻¹))
  rw [Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _),
    Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _)] at hcs
  rw [Fin.sum_univ_five, e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  linarith only [hsq, hcs]

/-- The exponential of the deficit of one plaquette at the full strength, for every class
function that is a squared distance. -/
theorem embedded_exp_plaquette_deficit_le
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    (hs : Continuous s) (hc : ∀ h u : G, s (h * u * h⁻¹) = s u) (hi : ∀ u : G, s u⁻¹ = s u)
    (hιc : ∀ k, Continuous (fun g ↦ ι g k))
    (hι : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * (r : ℝ)) :=
  wilson_exp_plaquette_deficit_le_exp25r_of_embedding p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    hs hc hi ι hιc hι (fun U ↦ embedded_cube_bianchi hc hi hι U p ρ hρ1 hρ2) hβ hθ0 hθβ

end Embedded

/-! ## The matrix entries of a unitary representation -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- The entries of a square matrix with a tag for the real and the imaginary part. -/
def entryIdx (d : ℕ) : (Fin d × Fin d) × Fin 2 ≃ Fin (2 * (d * d)) :=
  ((Equiv.prodCongr (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)) (Equiv.refl (Fin 2))).trans
    (finProdFinEquiv : Fin (d * d) × Fin 2 ≃ Fin (d * d * 2))).trans
      (finCongr (Nat.mul_comm (d * d) 2))

/-- The real and imaginary parts of the matrix entries, divided by `√2`. -/
def carrierEmbed (R : ContUnitaryRep G d) (g : G) : Fin (2 * (d * d)) → ℝ :=
  fun k ↦
    if ((entryIdx d).symm k).2 = 0
    then (R.ρ g ((entryIdx d).symm k).1.1 ((entryIdx d).symm k).1.2).re / Real.sqrt 2
    else (R.ρ g ((entryIdx d).symm k).1.1 ((entryIdx d).symm k).1.2).im / Real.sqrt 2

theorem carrierEmbed_continuous (R : ContUnitaryRep G d) (k : Fin (2 * (d * d))) :
    Continuous (fun g : G ↦ carrierEmbed R g k) := by
  unfold carrierEmbed
  by_cases h : ((entryIdx d).symm k).2 = 0
  · simp only [ite_eq_left h]
    exact (Complex.continuous_re.comp (R.ρ_cont _ _)).div_const _
  · simp only [ite_eq_right h]
    exact (Complex.continuous_im.comp (R.ρ_cont _ _)).div_const _

/-- The character of `B A⁻¹` is the dimension less the squared distance of the images. -/
theorem carrierEmbed_dist_sq (R : ContUnitaryRep G d) (A B : G) :
    charPlaq G R (B * A⁻¹) =
      charPlaq G R 1 - ∑ k : Fin (2 * (d * d)), (carrierEmbed R A k - carrierEmbed R B k) ^ 2 := by
  have htr1 : charPlaq G R 1 = (d : ℝ) := charPlaq_one_dim R
  have htrBA : charPlaq G R (B * A⁻¹) =
      ∑ i : Fin d, ∑ j : Fin d,
        ((R.ρ B i j).re * (R.ρ A i j).re + (R.ρ B i j).im * (R.ρ A i j).im) := by
    unfold charPlaq ContUnitaryRep.char
    rw [R.ρ_mul, ρ_inv_eq_conjTranspose G R A]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_unit : ∀ U : G,
      ∑ i : Fin d, ∑ j : Fin d, ((R.ρ U i j).re ^ 2 + (R.ρ U i j).im ^ 2) = (d : ℝ) := by
    intro U
    have htr : (Matrix.trace (R.ρ U * (R.ρ U)ᴴ)).re = (d : ℝ) := by
      rw [R.ρ_unitary U, Matrix.trace_one]
      simp
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_pair :
      ∑ k : Fin (2 * (d * d)), (carrierEmbed R A k - carrierEmbed R B k) ^ 2 =
      ∑ p : Fin d × Fin d,
        (((R.ρ A p.1 p.2).re - (R.ρ B p.1 p.2).re) ^ 2 +
          ((R.ρ A p.1 p.2).im - (R.ρ B p.1 p.2).im) ^ 2) / 2 := by
    have hval : ∀ (U : G) (x : (Fin d × Fin d) × Fin 2),
        carrierEmbed R U (entryIdx d x) =
          if x.2 = 0 then (R.ρ U x.1.1 x.1.2).re / Real.sqrt 2
          else (R.ρ U x.1.1 x.1.2).im / Real.sqrt 2 := by
      intro U x
      change (if ((entryIdx d).symm (entryIdx d x)).2 = 0 then _ else _) = _
      rw [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (entryIdx d), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    have hc0 : ((p, (0 : Fin 2)) : (Fin d × Fin d) × Fin 2).2 = 0 := rfl
    have hc1 : ¬ (((p, (1 : Fin 2)) : (Fin d × Fin d) × Fin 2).2 = 0) := h10
    rw [Fin.sum_univ_two, hval A (p, 0), hval B (p, 0), hval A (p, 1), hval B (p, 1),
      ite_eq_left hc0, ite_eq_left hc0, ite_eq_right hc1, ite_eq_right hc1]
    change ((R.ρ A p.1 p.2).re / Real.sqrt 2 - (R.ρ B p.1 p.2).re / Real.sqrt 2) ^ 2 +
        ((R.ρ A p.1 p.2).im / Real.sqrt 2 - (R.ρ B p.1 p.2).im / Real.sqrt 2) ^ 2 =
      (((R.ρ A p.1 p.2).re - (R.ρ B p.1 p.2).re) ^ 2 +
        ((R.ρ A p.1 p.2).im - (R.ρ B p.1 p.2).im) ^ 2) / 2
    rw [← sub_div, ← sub_div, div_pow, div_pow, hsq2, ← add_div]
  rw [htr1, htrBA, hsum_pair, Fintype.sum_prod_type]
  have hAn := hnorm_unit A
  have hBn := hnorm_unit B
  have hexp : ∑ i : Fin d, ∑ j : Fin d,
      (((R.ρ A i j).re - (R.ρ B i j).re) ^ 2 + ((R.ρ A i j).im - (R.ρ B i j).im) ^ 2) / 2 =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ((R.ρ A i j).re ^ 2 + (R.ρ A i j).im ^ 2)) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ((R.ρ B i j).re ^ 2 + (R.ρ B i j).im ^ 2)) -
      ∑ i : Fin d, ∑ j : Fin d,
        ((R.ρ B i j).re * (R.ρ A i j).re + (R.ρ B i j).im * (R.ρ A i j).im) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hAn, hBn]
  ring

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The exponential of the deficit of one plaquette at every strength up to `β`, for the
plaquette function of every continuous unitary representation. -/
theorem carrier_exp_plaquette_deficit_le (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.exp (θ * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * (d : ℝ) ^ 2) := by
  have h1 : charPlaq G R 1 = (d : ℝ) := charPlaq_one_dim R
  have h := embedded_exp_plaquette_deficit_le (ι := carrierEmbed R) (r := d * d)
    p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R)
    (carrierEmbed_continuous R) (carrierEmbed_dist_sq R) hβ hθ0 hθβ
  rw [h1] at h
  have hcast : 25 * ((d * d : ℕ) : ℝ) = 25 * ((d : ℝ) ^ 2) := by
    push_cast
    ring
  rwa [hcast] at h

/-- The probability of a deficit of at least `δ` at one plaquette, with a constant that does
not depend on the coupling. -/
theorem carrier_plaquette_largeField (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    MonopoleFreeOpenCylinder4D.wilsonProb4D G (charPlaq G R) β N
        {U | δ ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)} ≤
      Real.exp (25 * (d : ℝ) ^ 2) * Real.exp (-(β * δ)) := by
  have hmom := carrier_exp_plaquette_deficit_le R p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    hβ hβ.le le_rfl
  have hch := PlaquetteChessboard4D.wilsonProb4D_deficit_le_of_expMoment
    (continuous_charPlaq G R)
    β p (θ := β) (δ := δ) (K := Real.exp (25 * (d : ℝ) ^ 2)) hβ.le
    (by rw [charPlaq_one_dim]; exact hmom)
  rw [charPlaq_one_dim] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

/-- The moment at the full strength for the plaquette function of every compact connected
simple datum. -/
theorem simple_exp_plaquette_deficit_le (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ Real.exp (θ * ((L.repDim : ℝ) -
          L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * (L.repDim : ℝ) ^ 2) :=
  carrier_exp_plaquette_deficit_le L.carrier.rep p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ hβ hθ0 hθβ

/-- The large-field probability for the plaquette function of every compact connected simple
datum, with a constant that does not depend on the coupling. -/
theorem simple_plaquette_largeField (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    MonopoleFreeOpenCylinder4D.wilsonProb4D G L.carrier.wilsonPlaq β N
        {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
      Real.exp (25 * (L.repDim : ℝ) ^ 2) * Real.exp (-(β * δ)) :=
  carrier_plaquette_largeField L.carrier.rep p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ hβ δ

theorem third_axis (i j : Fin 4) : ∃ k : Fin 4, k ≠ i ∧ k ≠ j :=
  (show ∀ a b : Fin 4, ∃ k : Fin 4, k ≠ a ∧ k ≠ b by decide) i j

/-- The exponential of the annulus mean of the cube field at every strength up to `d β`, on
every even cube of side at least four and at every annulus radius. -/
theorem carrier_annulus (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {M m r : ℕ} [NeZero M] {a β : ℝ} (he : M = 2 * m) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (hβ : 0 < β) (ha : 0 ≤ a) (hmax : a ≤ d * β) :
    let s := charPlaq G R
    ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a * |annulusCondCentred G s β M r
        (plaqCubeCellField s) 0 U|)) ≤ 1 + Real.exp (25 * (d : ℝ) ^ 2) := by
  intro s
  have h1 : s 1 = (d : ℝ) := charPlaq_one_dim R
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : ∀ g, |s g| ≤ s 1 := fun g ↦ by
    rw [h1]
    exact abs_charPlaq_le_dim G R g
  refine annulus_from_faces (continuous_charPlaq G R)
    (show 0 < s 1 by rw [h1]; exact hd') ht ha ?_ hr
  intro p
  obtain ⟨ρ, hρ, hρ'⟩ := third_axis p.2.1.1 p.2.1.2
  change ymExpect4D G s β (cube4 M)
    (fun U ↦ Real.exp (a / s 1 * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ _
  rw [h1]
  have hM : 2 ≤ cube4 M ρ := by unfold cube4; omega
  exact carrier_exp_plaquette_deficit_le R p he hm he hm ρ hρ hρ' hM hβ
    (by positivity) ((div_le_iff₀ hd').mpr (by linarith))

end Carrier

/-! ## The first clause of the scalar statement, for every faithful carrier -/

section Faithful

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- On the diagonal two-loop sequence the annulus clause at the radii below the crossover. -/
theorem carrier_diagonal (M : ℕ) [NeZero M] (C : ℝ) (hC : 1 ≤ C)
    (ε₀ : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope F ≤ δ j) :
    let β := faithfulTwoLoopBetaSchedule F b δ
    ∀ j : ℕ, 1 ≤ j → ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) ^ 4 ≤ F.c_R * C * (2 * β j) →
      ymExpect4D G F.wilsonPlaq (β j) (box M j)
        (annulusWeight F (twoLoopTorusSide M (fun i ↦ i) j) (β j)
          (F.c_R * C)⁻¹ ε₀ R) ≤ 1 + Real.exp (25 * (d : ℝ) ^ 2) := by
  intro β j hj R hR hr
  let L := twoLoopTorusSide M (fun i ↦ i) j
  have hm : 2 ≤ 2 ^ j * dyadicConfBase M j := by
    have hd := dyadicConfBase_pos (NeZero.pos M) j
    have ht : 2 ≤ (2:ℕ)^j := by
      simpa using Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) hj
    exact ht.trans (Nat.le_mul_of_pos_right _ hd)
  have hβ : 0 < β j := lt_of_lt_of_le
    (mul_pos (slope_pos F) (Nat.cast_pos.mpr hj)) (schedule_floor F hb hδ j)
  have hpos : 0 < F.c_R * C := mul_pos F.hc_R_pos (zero_lt_one.trans_le hC)
  let a := (F.c_R * C)⁻¹ * (R : ℝ) ^ 4
  have ha : 0 ≤ a := by unfold a; positivity
  have hmax : a ≤ 2 * β j := (inv_mul_le_iff₀ hpos).mpr hr
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast F.two_le_dim
  have hmax' : a ≤ d * β j := hmax.trans (mul_le_mul_of_nonneg_right hd2 hβ.le)
  have hd1 : 1 ≤ d := le_trans (by norm_num) F.two_le_dim
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hφ := continuous_plaqCubeCellField hs (N := cube4 L)
  have hw : Continuous (annulusIntegrand F L (β j) (F.c_R * C)⁻¹ R) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_annulusCondCentred G hs (β j) (R := R) hφ 0).abs)
  apply le_trans (le_abs_self _)
  refine (abs_ymExpect4D_le hs (β j) _ hw ?_).trans
    (carrier_annulus F.rep hd1 (M := L) rfl hm hR hβ ha hmax')
  intro U
  unfold annulusWeight
  by_cases h : U ∈ All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀ L R
  · rw [Set.indicator_of_mem h]
    exact (abs_of_pos (Real.exp_pos _)).le
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact (Real.exp_pos _).le

/-- The finite restricted orders, asked above the crossover only. -/
def ordersAbove (M : ℕ) [NeZero M] (ε ε₀ B : ℝ) (j R : ℕ) (β : ℝ) : Prop :=
  2 * β < F.c_R⁻¹ * (R : ℝ) ^ 4 →
    dyadicBound F.wilsonPlaq β R
      (sparse F ε (2 * R) (annulusCap F ε F.c_R⁻¹ j R) (box M j))
      (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M (fun i ↦ i) j) R)
      (plaqCubeCellField F.wilsonPlaq 0) B

theorem carrier_orders_all_radii (M : ℕ) [NeZero M] {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B)
    (ε₀ : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope F ≤ δ j) :
    let β := faithfulTwoLoopBetaSchedule F b δ
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → ordersAbove F M ε ε₀ B j R (β j) →
        ymExpect4D G F.wilsonPlaq (β j) (box M j)
          (annulusWeight F (twoLoopTorusSide M (fun i ↦ i) j) (β j)
            (F.c_R * C)⁻¹ ε₀ R) ≤ A := by
  intro β
  obtain ⟨C, hC, hc, hcc, hRate⟩ := select_strength F.hc_R_pos hB
  let c := (F.c_R * C)⁻¹
  let K := (2 + 8 * c) * (2 * (M : ℝ)) ^ 4
  have hK : 0 ≤ K := by unfold K c; positivity
  refine ⟨C, max (1 + Real.exp (25 * (d : ℝ) ^ 2)) (1 + Real.sqrt 2 + K), hC,
    le_max_of_le_left (le_add_of_nonneg_right (Real.exp_pos _).le), ?_⟩
  filter_upwards [fixed_sparse_change F M hε (inv_nonneg.mpr F.hc_R_pos.le),
    eventually_ge_atTop 1] with j he hj
  intro R hR hA
  rcases le_or_gt (c * (R : ℝ) ^ 4) (2 * β j) with h|h
  · have hpos := mul_pos F.hc_R_pos (zero_lt_one.trans_le hC)
    exact le_max_of_le_left (carrier_diagonal F M C hC ε₀ hb hδ j hj R hR
      ((inv_mul_le_iff₀ hpos).mp h))
  refine le_max_of_le_right ?_
  let L := twoLoopTorusSide M (fun i ↦ i) j
  let S := sparse F ε (2 * R) (annulusCap F ε F.c_R⁻¹ j R) (box M j)
  let D := spanningCutSetGoodEvent4D F ε₀ L R
  have hS : MeasurableSet S := sparse_meas F ε _ _
  have hD : MeasurableSet D := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    F ε₀ (M := L) (R := R)).2.1
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hf : Continuous (plaqCubeCellField F.wilsonPlaq (N := box M j) 0) :=
    continuous_plaqCubeCellField hs _
  have hφ := abs_wilsonPlaq_le_and_one_pos F
  have hO := hA (h.trans_le (mul_le_mul_of_nonneg_right hcc (by positivity)))
  have hm := restricted_mgf_of_dyadic hs (β j) hR hS hD hf.measurable
    (abs_plaqCubeCellField_le _ hφ.1 hφ.2 0) hB hO hc hRate
  have hx := (he (β j) (schedule_floor F hb hδ j) R hR).2 c hc.le hcc ε₀
  have hz : Real.exp (-((R : ℝ) ^ 4) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hh := (le_abs_self _).trans (hx.trans (mul_le_of_le_one_right hK hz))
  rw [add_comm _ K]
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl hm)

/-- The annulus clause of the scalar statement at every radius of the ultraviolet window, from
the finite restricted orders above the crossover, for every faithful carrier. -/
theorem carrier_spanning_estimate (M : ℕ) [NeZero M] {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B)
    (ε₀ ℓ δuv : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope F ≤ δ j)
    (ho : ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ordersAbove F M ε ε₀ B j R (faithfulTwoLoopBetaSchedule F b δ j)) :
    let β := faithfulTwoLoopBetaSchedule F b δ
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
        let L := twoLoopTorusSide M (fun i ↦ i) j
        ymExpect4D G F.wilsonPlaq (β j) (cube4 L)
          ((spanningCutSetGoodEvent4D F ε₀ L R).indicator
            (fun U ↦ Real.exp (((F.c_R * C)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq (β j) L R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ A := by
  intro β
  obtain ⟨C, A, hC, hA, he⟩ := carrier_orders_all_radii F M hε hB ε₀ hb hδ
  refine ⟨C, A, hC, hA, ?_⟩
  filter_upwards [he, ho] with j hj h
  exact fun R hR hu ↦ hj R hR (h R hR hu)

end Faithful

end
end Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D
