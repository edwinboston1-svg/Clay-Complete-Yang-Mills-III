/-
  Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  Part (d1) of the rung tool, the form on all four directions (the second half of the
  operator's Catch 2 of 2026-12-10): the Hessian form of the integrated slice on a plane-wave
  link field with a cosine and a sine amplitude in every direction is the 4×4 symbol of the
  cross kernels on the amplitudes, and the symbol annihilates the gauge mode, with any weight
  of the fine field that is unchanged by the gauge transformations and the doubled shifts,
  so at every rung of the ladder.
-/
import Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D

set_option linter.style.header false

/-!
# The 4×4 symbol of the Hessian form on plane-wave link fields, and its transversality

Root 1065 reads the Hessian form on a cosine wave of ONE direction. A link field has four
directions; on the plane-wave link field with the amplitudes `α_μ` (cosine) and `β_μ` (sine)
the form is a quadratic form in the eight amplitudes whose coefficients are the cosine and
sine transforms of the sixteen cross kernels `K_{μ'μ}(z) = q((0, μ'), (z, μ))`. The
gauge-null law, read on the cosine and on the sine wave, is the transversality of that
symbol.

* `FBS0` (`unitSite`, `shiftSite4D_eq_add_unitSite`, `crossKernel`,
  `sum_link_eq_sum_dir_sum_site`, `sum_sum_pair_eq_sum_crossKernel`). The unit site, the cross
  kernels, the sums over links by directions and sites, and the form between the links of
  two directions as the cross kernel against the shifted products.
* `FBS1` (`waveSin_add`, `sum_shift_cosSinPair`, `sum_mul_shift_cosSinPair`). The shifted
  products of a cosine and sine pair summed over the torus.
* `FBS2` (`waveLinkField`, `linkForm_waveLinkField`). A TRANSLATION-INVARIANT FORM ON A
  PLANE-WAVE LINK FIELD IS THE 4×4 SYMBOL ON THE AMPLITUDES.
* `FBS3` (`transversality_cosSinPair`). THE SYMBOL ANNIHILATES THE GAUGE MODE: FROM the
  gauge-null law, the two real forms of `Σ_μ K̂_{μ'μ}(p) (e^{i p_μ} − 1) = 0` in every row.
* `FBS4` (`hessFormW_waveLinkField`, `hessKernelW_transversality` and their forms `_ladder`).
  THE HESSIAN FORM OF THE INTEGRATED SLICE: both statements with any weight that is
  continuous, positive and unchanged by the gauge transformations and the doubled shifts,
  and at every rung of the ladder with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D

open Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D

noncomputable section

/-! ## Section 0 (`FBS0`). The unit site, the cross kernels and the sums over links -/

/-- **`FBS0` (`unitSite`).** The site with the coordinate `1` in the direction `μ` and `0` in
    the others. -/
def unitSite {N : Fin 4 → ℕ} (μ : Fin 4) : Site4D N := fun ν ↦ if ν = μ then 1 else 0

/-- **`FBS0` (`shiftSite4D_eq_add_unitSite`).** The shift of a site by one step is the sum
    with the unit site. -/
theorem shiftSite4D_eq_add_unitSite {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ = x + unitSite μ := by
  funext ν
  have hadd : (x + unitSite (N := N) μ : Site4D N) ν = x ν + unitSite (N := N) μ ν := rfl
  rw [hadd]
  unfold shiftSite4D unitSite
  by_cases h : ν = μ
  · subst h
    simp
  · simp [h]

/-- **`FBS0` (`crossKernel`).** The kernel between the link `(0, μ')` and the links of the
    direction `μ`. -/
def crossKernel {N : Fin 4 → ℕ} (q : Link4D N → Link4D N → ℝ) (μ' μ : Fin 4)
    (z : Site4D N) : ℝ :=
  q ((0 : Site4D N), μ') (z, μ)

/-- **`FBS0` (`sum_link_eq_sum_dir_sum_site`).** A sum over the links is the sum over the
    directions of the sums over the sites. -/
theorem sum_link_eq_sum_dir_sum_site {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (g : Link4D N → ℝ) :
    ∑ e : Link4D N, g e = ∑ μ : Fin 4, ∑ x : Site4D N, g (x, μ) :=
  (Fintype.sum_prod_type (fun e : Site4D N × Fin 4 ↦ g e)).trans Finset.sum_comm

/-- **`FBS0` (`sum_sum_pair_eq_sum_crossKernel`).** FROM the translations: the form between
    the links of two directions is the cross kernel against the shifted products. -/
theorem sum_sum_pair_eq_sum_crossKernel {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ' μ : Fin 4) (u v : Site4D N → ℝ) :
    ∑ y : Site4D N, ∑ x : Site4D N, q (y, μ') (x, μ) * v x * u y =
      ∑ z : Site4D N, crossKernel q μ' μ z * ∑ y : Site4D N, u y * v (y + z) := by
  have hy : ∀ y : Site4D N, ∑ x : Site4D N, q (y, μ') (x, μ) * v x * u y =
      ∑ z : Site4D N, crossKernel q μ' μ z * (u y * v (y + z)) := by
    intro y
    have h1 : ∑ z : Site4D N, q (y, μ') (z + y, μ) * v (z + y) * u y =
        ∑ x : Site4D N, q (y, μ') (x, μ) * v x * u y :=
      Equiv.sum_comp (Equiv.addRight y) (fun x ↦ q (y, μ') (x, μ) * v x * u y)
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hq : q (y, μ') (z + y, μ) = crossKernel q μ' μ z := by
      have h := hT y 0 z μ' μ
      rw [zero_add] at h
      exact h
    rw [hq, add_comm z y]
    ring
  have hsum : ∑ y : Site4D N, ∑ x : Site4D N, q (y, μ') (x, μ) * v x * u y =
      ∑ y : Site4D N, ∑ z : Site4D N, crossKernel q μ' μ z * (u y * v (y + z)) :=
    Finset.sum_congr rfl fun y _ ↦ hy y
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]

/-! ## Section 1 (`FBS1`). The shifted products of a cosine and sine pair -/

/-- **`FBS1` (`waveSin_add`).** The addition formula of the sine wave. -/
theorem waveSin_add {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) (x z : Site4D N) :
    waveSin n (x + z) = waveSin n x * waveCos n z + waveCos n x * waveSin n z := by
  obtain ⟨K, hK⟩ := wavePhase_add n x z
  unfold waveCos waveSin
  rw [hK, Real.sin_add_int_mul_two_pi, Real.sin_add]

/-- **`FBS1` (`sum_shift_cosSinPair`).** The four shifted products of a cosine and sine pair
    summed over the torus. -/
theorem sum_shift_cosSinPair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c s : Site4D N → ℝ}
    (hadd_c : ∀ x z, c (x + z) = c x * c z - s x * s z)
    (hadd_s : ∀ x z, s (x + z) = s x * c z + c x * s z)
    (hc : ∀ x, c (-x) = c x) (hs : ∀ x, s (-x) = -s x) (z : Site4D N) :
    (∑ y : Site4D N, c y * c (y + z) = c z * ∑ x : Site4D N, c x ^ 2) ∧
    (∑ y : Site4D N, c y * s (y + z) = s z * ∑ x : Site4D N, c x ^ 2) ∧
    (∑ y : Site4D N, s y * c (y + z) = -(s z) * ∑ x : Site4D N, s x ^ 2) ∧
    (∑ y : Site4D N, s y * s (y + z) = c z * ∑ x : Site4D N, s x ^ 2) := by
  have hcs := sum_mul_eq_zero_of_even_odd hc hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ∑ y : Site4D N, c y * c (y + z) =
        ∑ y : Site4D N, (c z * c y ^ 2 + -(s z) * (c y * s y)) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hadd_c y z]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcs, mul_zero,
      add_zero]
  · have h1 : ∑ y : Site4D N, c y * s (y + z) =
        ∑ y : Site4D N, (s z * c y ^ 2 + c z * (c y * s y)) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hadd_s y z]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcs, mul_zero,
      add_zero]
  · have h1 : ∑ y : Site4D N, s y * c (y + z) =
        ∑ y : Site4D N, (-(s z) * s y ^ 2 + c z * (c y * s y)) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hadd_c y z]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcs, mul_zero,
      add_zero]
  · have h1 : ∑ y : Site4D N, s y * s (y + z) =
        ∑ y : Site4D N, (c z * s y ^ 2 + s z * (c y * s y)) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hadd_s y z]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcs, mul_zero,
      add_zero]

/-- **`FBS1` (`sum_mul_shift_cosSinPair`).** The shifted product of two combinations of a
    cosine and sine pair summed over the torus. -/
theorem sum_mul_shift_cosSinPair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c s : Site4D N → ℝ}
    (hadd_c : ∀ x z, c (x + z) = c x * c z - s x * s z)
    (hadd_s : ∀ x z, s (x + z) = s x * c z + c x * s z)
    (hc : ∀ x, c (-x) = c x) (hs : ∀ x, s (-x) = -s x) (α' β' α β : ℝ) (z : Site4D N) :
    ∑ y : Site4D N, (α' * c y + β' * s y) * (α * c (y + z) + β * s (y + z)) =
      c z * (α' * α * ∑ x : Site4D N, c x ^ 2 + β' * β * ∑ x : Site4D N, s x ^ 2) +
        s z * (α' * β * ∑ x : Site4D N, c x ^ 2 - β' * α * ∑ x : Site4D N, s x ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := sum_shift_cosSinPair hadd_c hadd_s hc hs z
  have hexp : ∑ y : Site4D N, (α' * c y + β' * s y) * (α * c (y + z) + β * s (y + z)) =
      ∑ y : Site4D N, (α' * α * (c y * c (y + z)) + α' * β * (c y * s (y + z)) +
        β' * α * (s y * c (y + z)) + β' * β * (s y * s (y + z))) :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, h3, h4]
  ring

/-! ## Section 2 (`FBS2`). A translation-invariant form on a plane-wave link field -/

/-- **`FBS2` (`waveLinkField`).** The link field with the cosine amplitude `α μ` and the sine
    amplitude `β μ` on the links of the direction `μ`. -/
def waveLinkField {N : Fin 4 → ℕ} (c s : Site4D N → ℝ) (α β : Fin 4 → ℝ) : Link4D N → ℝ :=
  fun e ↦ α e.2 * c e.1 + β e.2 * s e.1

/-- **`FBS2` (`linkForm_waveLinkField`).** A TRANSLATION-INVARIANT FORM ON A PLANE-WAVE LINK
    FIELD IS THE 4×4 SYMBOL ON THE AMPLITUDES: the cosine transforms of the cross kernels on
    `α_μ' α_μ Σc² + β_μ' β_μ Σs²` plus the sine transforms on `α_μ' β_μ Σc² − β_μ' α_μ Σs²`. -/
theorem linkForm_waveLinkField {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    {c s : Site4D N → ℝ} (hadd_c : ∀ x z, c (x + z) = c x * c z - s x * s z)
    (hadd_s : ∀ x z, s (x + z) = s x * c z + c x * s z)
    (hc : ∀ x, c (-x) = c x) (hs : ∀ x, s (-x) = -s x) (α β : Fin 4 → ℝ) :
    ∑ e' : Link4D N, (∑ e : Link4D N, q e' e * waveLinkField c s α β e) *
        waveLinkField c s α β e' =
      ∑ μ' : Fin 4, ∑ μ : Fin 4,
        ((∑ z : Site4D N, crossKernel q μ' μ z * c z) *
            (α μ' * α μ * ∑ x : Site4D N, c x ^ 2 + β μ' * β μ * ∑ x : Site4D N, s x ^ 2) +
          (∑ z : Site4D N, crossKernel q μ' μ z * s z) *
            (α μ' * β μ * ∑ x : Site4D N, c x ^ 2 -
              β μ' * α μ * ∑ x : Site4D N, s x ^ 2)) := by
  have h1 : ∑ e' : Link4D N, (∑ e : Link4D N, q e' e * waveLinkField c s α β e) *
        waveLinkField c s α β e' =
      ∑ μ' : Fin 4, ∑ y : Site4D N,
        (∑ μ : Fin 4, ∑ x : Site4D N, q (y, μ') (x, μ) * waveLinkField c s α β (x, μ)) *
          waveLinkField c s α β (y, μ') := by
    rw [sum_link_eq_sum_dir_sum_site]
    refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sum_link_eq_sum_dir_sum_site]
  have h2 : ∀ μ' : Fin 4, ∑ y : Site4D N,
      (∑ μ : Fin 4, ∑ x : Site4D N, q (y, μ') (x, μ) * waveLinkField c s α β (x, μ)) *
        waveLinkField c s α β (y, μ') =
      ∑ μ : Fin 4, ∑ y : Site4D N, ∑ x : Site4D N,
        q (y, μ') (x, μ) * (α μ * c x + β μ * s x) * (α μ' * c y + β μ' * s y) := by
    intro μ'
    have hy : ∀ y : Site4D N,
        (∑ μ : Fin 4, ∑ x : Site4D N, q (y, μ') (x, μ) * waveLinkField c s α β (x, μ)) *
          waveLinkField c s α β (y, μ') =
        ∑ μ : Fin 4, ∑ x : Site4D N,
          q (y, μ') (x, μ) * (α μ * c x + β μ * s x) * (α μ' * c y + β μ' * s y) := by
      intro y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      exact Finset.sum_mul _ _ _
    have hsum : ∑ y : Site4D N,
        (∑ μ : Fin 4, ∑ x : Site4D N, q (y, μ') (x, μ) * waveLinkField c s α β (x, μ)) *
          waveLinkField c s α β (y, μ') =
        ∑ y : Site4D N, ∑ μ : Fin 4, ∑ x : Site4D N,
          q (y, μ') (x, μ) * (α μ * c x + β μ * s x) * (α μ' * c y + β μ' * s y) :=
      Finset.sum_congr rfl fun y _ ↦ hy y
    rw [hsum, Finset.sum_comm]
  have h3 : ∀ μ' μ : Fin 4, ∑ y : Site4D N, ∑ x : Site4D N,
      q (y, μ') (x, μ) * (α μ * c x + β μ * s x) * (α μ' * c y + β μ' * s y) =
      (∑ z : Site4D N, crossKernel q μ' μ z * c z) *
          (α μ' * α μ * ∑ x : Site4D N, c x ^ 2 + β μ' * β μ * ∑ x : Site4D N, s x ^ 2) +
        (∑ z : Site4D N, crossKernel q μ' μ z * s z) *
          (α μ' * β μ * ∑ x : Site4D N, c x ^ 2 - β μ' * α μ * ∑ x : Site4D N, s x ^ 2) := by
    intro μ' μ
    rw [sum_sum_pair_eq_sum_crossKernel q hT μ' μ (fun y ↦ α μ' * c y + β μ' * s y)
      (fun x ↦ α μ * c x + β μ * s x)]
    have hz : ∀ z : Site4D N, crossKernel q μ' μ z *
        ∑ y : Site4D N, (α μ' * c y + β μ' * s y) * (α μ * c (y + z) + β μ * s (y + z)) =
        crossKernel q μ' μ z * c z *
            (α μ' * α μ * ∑ x : Site4D N, c x ^ 2 + β μ' * β μ * ∑ x : Site4D N, s x ^ 2) +
          crossKernel q μ' μ z * s z *
            (α μ' * β μ * ∑ x : Site4D N, c x ^ 2 -
              β μ' * α μ * ∑ x : Site4D N, s x ^ 2) := by
      intro z
      rw [sum_mul_shift_cosSinPair hadd_c hadd_s hc hs (α μ') (β μ') (α μ) (β μ) z]
      ring
    have hsumz : ∑ z : Site4D N, crossKernel q μ' μ z *
        ∑ y : Site4D N, (α μ' * c y + β μ' * s y) * (α μ * c (y + z) + β μ * s (y + z)) =
        ∑ z : Site4D N, (crossKernel q μ' μ z * c z *
            (α μ' * α μ * ∑ x : Site4D N, c x ^ 2 + β μ' * β μ * ∑ x : Site4D N, s x ^ 2) +
          crossKernel q μ' μ z * s z *
            (α μ' * β μ * ∑ x : Site4D N, c x ^ 2 -
              β μ' * α μ * ∑ x : Site4D N, s x ^ 2)) :=
      Finset.sum_congr rfl fun z _ ↦ hz z
    rw [hsumz, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun μ' _ ↦ ?_
  rw [h2 μ']
  exact Finset.sum_congr rfl fun μ _ ↦ h3 μ' μ

/-! ## Section 3 (`FBS3`). The transversality of the symbol -/

/-- **`FBS3` (`transversality_cosSinPair`).** THE SYMBOL ANNIHILATES THE GAUGE MODE: FROM the
    gauge-null law, in every row `μ'` the cosine and sine transforms of the cross kernels
    against the step of the wave sum to zero over the directions, in both of the real forms
    of `Σ_μ K̂_{μ'μ}(p) (e^{i p_μ} − 1) = 0`. -/
theorem transversality_cosSinPair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    {c s : Site4D N → ℝ} (hadd_c : ∀ x z, c (x + z) = c x * c z - s x * s z)
    (hadd_s : ∀ x z, s (x + z) = s x * c z + c x * s z) (μ' : Fin 4) :
    (∑ μ : Fin 4, ((∑ z : Site4D N, crossKernel q μ' μ z * c z) * (c (unitSite μ) - 1) -
        (∑ z : Site4D N, crossKernel q μ' μ z * s z) * s (unitSite μ)) = 0) ∧
    (∑ μ : Fin 4, ((∑ z : Site4D N, crossKernel q μ' μ z * s z) * (c (unitSite μ) - 1) +
        (∑ z : Site4D N, crossKernel q μ' μ z * c z) * s (unitSite μ)) = 0) := by
  constructor
  · have h := hG c ((0 : Site4D N), μ')
    rw [sum_link_eq_sum_dir_sum_site] at h
    refine Eq.trans (Finset.sum_congr rfl fun μ _ ↦ ?_) h
    have hx : ∀ x : Site4D N,
        q ((0 : Site4D N), μ') (x, μ) * (c (shiftSite4D x μ) - c x) =
        crossKernel q μ' μ x * c x * (c (unitSite μ) - 1) -
          crossKernel q μ' μ x * s x * s (unitSite μ) := by
      intro x
      rw [shiftSite4D_eq_add_unitSite, hadd_c x (unitSite μ)]
      unfold crossKernel
      ring
    have hsum : ∑ x : Site4D N,
        q ((0 : Site4D N), μ') (x, μ) * (c (shiftSite4D x μ) - c x) =
        ∑ x : Site4D N, (crossKernel q μ' μ x * c x * (c (unitSite μ) - 1) -
          crossKernel q μ' μ x * s x * s (unitSite μ)) :=
      Finset.sum_congr rfl fun x _ ↦ hx x
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    exact hsum.symm
  · have h := hG s ((0 : Site4D N), μ')
    rw [sum_link_eq_sum_dir_sum_site] at h
    refine Eq.trans (Finset.sum_congr rfl fun μ _ ↦ ?_) h
    have hx : ∀ x : Site4D N,
        q ((0 : Site4D N), μ') (x, μ) * (s (shiftSite4D x μ) - s x) =
        crossKernel q μ' μ x * s x * (c (unitSite μ) - 1) +
          crossKernel q μ' μ x * c x * s (unitSite μ) := by
      intro x
      rw [shiftSite4D_eq_add_unitSite, hadd_s x (unitSite μ)]
      unfold crossKernel
      ring
    have hsum : ∑ x : Site4D N,
        q ((0 : Site4D N), μ') (x, μ) * (s (shiftSite4D x μ) - s x) =
        ∑ x : Site4D N, (crossKernel q μ' μ x * s x * (c (unitSite μ) - 1) +
          crossKernel q μ' μ x * c x * s (unitSite μ)) :=
      Finset.sum_congr rfl fun x _ ↦ hx x
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    exact hsum.symm

/-! ## Section 4 (`FBS4`). The Hessian form of the integrated slice -/

/-- **`FBS4` (`hessFormW_waveLinkField`).** THE HESSIAN FORM ON A PLANE-WAVE LINK FIELD IS THE
    4×4 SYMBOL ON THE AMPLITUDES, with any continuous weight of the fine field that is
    unchanged by the doubled shifts. -/
theorem hessFormW_waveLinkField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (n : Fin 4 → ℤ) (α₁ β₁ : Fin 4 → ℝ) :
    hessFormW G a β Nf ω R (waveLinkField (N := Nc) (waveCos n) (waveSin n) α₁ β₁)
        (waveLinkField (N := Nc) (waveCos n) (waveSin n) α₁ β₁) =
      ∑ μ' : Fin 4, ∑ μ : Fin 4,
        ((∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' μ z * waveCos n z) *
            (α₁ μ' * α₁ μ * ∑ x : Site4D Nc, waveCos n x ^ 2 +
              β₁ μ' * β₁ μ * ∑ x : Site4D Nc, waveSin n x ^ 2) +
          (∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' μ z * waveSin n z) *
            (α₁ μ' * β₁ μ * ∑ x : Site4D Nc, waveCos n x ^ 2 -
              β₁ μ' * α₁ μ * ∑ x : Site4D Nc, waveSin n x ^ 2)) := by
  rw [hessFormW_eq_sum_hessKernelW G hs a β hω R]
  exact linkForm_waveLinkField (hessKernelW G a β Nf ω R)
    (fun z x y μ ν ↦ hessKernelW_translation G hNf a β hω_shift R z x y μ ν)
    (c := waveCos n) (s := waveSin n) (waveCos_add n) (waveSin_add n) (waveCos_neg n)
    (waveSin_neg n) α₁ β₁

/-- **`FBS4` (`hessKernelW_transversality`).** THE SYMBOL OF THE HESSIAN FORM ANNIHILATES THE
    GAUGE MODE, with any continuous positive weight of the fine field that is unchanged by the
    gauge transformations. -/
theorem hessKernelW_transversality (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s) (n : Fin 4 → ℤ) (μ' : Fin 4) :
    (∑ μ : Fin 4,
        ((∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' μ z * waveCos n z) *
            (waveCos (N := Nc) n (unitSite μ) - 1) -
          (∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' μ z * waveSin n z) *
            waveSin (N := Nc) n (unitSite μ)) = 0) ∧
    (∑ μ : Fin 4,
        ((∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' μ z * waveSin n z) *
            (waveCos (N := Nc) n (unitSite μ) - 1) +
          (∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' μ z * waveCos n z) *
            waveSin (N := Nc) n (unitSite μ)) = 0) :=
  transversality_cosSinPair (hessKernelW G a β Nf ω R)
    (fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hω hωpos hω_inv R φ e')
    (c := waveCos n) (s := waveSin n) (waveCos_add n) (waveSin_add n) μ'

/-- **`FBS4` (`hessFormW_waveLinkField_ladder`).** AT EVERY RUNG OF THE LADDER the Hessian
    form on a plane-wave link field is the 4×4 symbol on the amplitudes. -/
theorem hessFormW_waveLinkField_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) (n : Fin 4 → ℤ) (α₁ β₁ : Fin 4 → ℝ) :
    hessFormW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R
        (waveLinkField (N := Nc) (waveCos n) (waveSin n) α₁ β₁)
        (waveLinkField (N := Nc) (waveCos n) (waveSin n) α₁ β₁) =
      ∑ μ' : Fin 4, ∑ μ : Fin 4,
        ((∑ z : Site4D Nc, crossKernel
              (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' μ z *
              waveCos n z) *
            (α₁ μ' * α₁ μ * ∑ x : Site4D Nc, waveCos n x ^ 2 +
              β₁ μ' * β₁ μ * ∑ x : Site4D Nc, waveSin n x ^ 2) +
          (∑ z : Site4D Nc, crossKernel
              (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' μ z *
              waveSin n z) *
            (α₁ μ' * β₁ μ * ∑ x : Site4D Nc, waveCos n x ^ 2 -
              β₁ μ' * α₁ μ * ∑ x : Site4D Nc, waveSin n x ^ 2)) := by
  obtain ⟨hc, _, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hessFormW_waveLinkField G hNf hs a β hc
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r
      (dblSite4D (Nf := Nf) v) U) R n α₁ β₁

/-- **`FBS4` (`hessKernelW_transversality_ladder`).** AT EVERY RUNG OF THE LADDER the symbol
    of the Hessian form annihilates the gauge mode. -/
theorem hessKernelW_transversality_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) (n : Fin 4 → ℤ) (μ' : Fin 4) :
    (∑ μ : Fin 4,
        ((∑ z : Site4D Nc, crossKernel
              (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' μ z *
              waveCos n z) *
            (waveCos (N := Nc) n (unitSite μ) - 1) -
          (∑ z : Site4D Nc, crossKernel
              (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' μ z *
              waveSin n z) *
            waveSin (N := Nc) n (unitSite μ)) = 0) ∧
    (∑ μ : Fin 4,
        ((∑ z : Site4D Nc, crossKernel
              (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' μ z *
              waveSin n z) *
            (waveCos (N := Nc) n (unitSite μ) - 1) +
          (∑ z : Site4D Nc, crossKernel
              (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' μ z *
              waveCos n z) *
            waveSin (N := Nc) n (unitSite μ)) = 0) := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hessKernelW_transversality G hNf hs hs_conj a β hc hpos hinv R n μ'

end

end Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
