/-
  Aperanton.PlaquetteEnergySumsClusterInTheVarianceFormOnEveryLargeTorus4D
  Sums of plaquette energies with arbitrary coefficients, their products after centring, and the
  variance form of the cluster bound for them on every cubic torus that holds one cold box.
-/
import Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# Sums of plaquette energies cluster in the variance form on every large torus

## What it binds
The plaquette energy `1 - Re χ / d` of a gauge carrier; the site time reflection
`reflLinkConfig0` and the time shift `shift0Conf` of a configuration; the polynomials of a time
window (`IsWinPoly`) and the variance form of the cluster bound from one cold box (`OCB5`).

## What it proves
* `PEC1` (`energySum_reflLinkConfig0`), `PEC2` (`energySum_shift0Conf`): the sum of the plaquette
  energies with the coefficients `c`, read on the reflected or on the shifted configuration, is the
  sum with the coefficients carried by the reflection or by the shift of the plaquettes.
* `PEC3` (`isWinPoly_energySum`): on a box with a time axis, a sum of plaquette energies whose
  coefficients vanish outside a time window is a polynomial of that window, with the constant
  `2 (2 d + 1) / d` times the sum of the absolute values of the coefficients.
* `PEC4` (`energyClusterAt_cons`, `energyClusterAt_cube`, `energy_variance_cluster_cube`): FROM one
  cold box of side `N₀` at a coupling `β > 0`, on the cubic torus of side `2 N` with
  `32 N₀ ≤ N`, for a product `F` of `n` centred sums of plaquette energies carried by a time
  window: the reflected pair of `F` at the shift `j` less the square of the mean is at most
  `(1 / 2) ^ (j / (64 N₀))` times the reflected pair at the shift `0` less the square of the
  mean, plus `(3 / 5) K ^ 2 (1 / 2) ^ (N / (64 N₀))`, `K` the product of the constants.

## From which hypotheses
One cold box at the coupling. No hypothesis on Wilson's weight beyond it.

## The domain
Every compact second countable Hausdorff group with a gauge carrier; every coupling `β > 0`;
every torus of side `2 N` with `32 N₀ ≤ N`; every number of factors.
-/

namespace Aperanton.PlaquetteEnergyCluster4D

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.WordVarianceCluster4D Aperanton.OneColdBoxClusteringRate4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The sum of the plaquette energies `1 - Re χ / d` with the coefficients `c`. -/
def energySum {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)]
    (c : Plaquette4D B → ℝ) (W : Link4D B → G) : ℝ :=
  ∑ p : Plaquette4D B, c p * (1 - charPlaq G R (plaquetteHolonomy4D W p) / (d : ℝ))

/-- The coefficients vanish outside the time window that starts at the slice `k₀` and has the
width `w`: slices `k₀, …, k₀ + w` for the plaquettes of a slice, layers `k₀, …, k₀ + w - 1` for
the plaquettes with a time side. -/
def InWindow {B : Fin 4 → ℕ} (k₀ w : ℕ) (c : Plaquette4D B → ℝ) : Prop :=
  ∀ p : Plaquette4D B, c p ≠ 0 → ∃ k : ℕ, p.1 0 = ((k₀ + k : ℕ) : ZMod (B 0)) ∧
    (if p.2.1.1 = 0 then k < w else k ≤ w)

theorem charPlaq_holonomy_reflLinkConfig0 {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ}
    (W : Link4D B → G) (p : Plaquette4D B) :
    charPlaq G R (plaquetteHolonomy4D (reflLinkConfig0 W) p) =
      charPlaq G R (plaquetteHolonomy4D W (reflPlaq0 p)) := by
  have h := congrFun (plaqW_reflLinkConfig0 G R 1 W) p
  simp only [plaqW, shiftedChar, one_mul] at h
  linarith

/-- **`PEC1`.** The energy sum on the reflected configuration. -/
theorem energySum_reflLinkConfig0 {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ}
    [∀ μ, NeZero (B μ)] (c : Plaquette4D B → ℝ) (W : Link4D B → G) :
    energySum R c (reflLinkConfig0 W) = energySum R (fun p ↦ c (reflPlaq0 p)) W := by
  unfold energySum
  simp only [charPlaq_holonomy_reflLinkConfig0]
  have key := Equiv.sum_comp (reflPlaq0 (N := B))
    (fun p ↦ c (reflPlaq0 p) * (1 - charPlaq G R (plaquetteHolonomy4D W p) / (d : ℝ)))
  simp only [reflPlaq0_reflPlaq0] at key
  exact key

/-- **`PEC2`.** The energy sum on the shifted configuration. -/
theorem energySum_shift0Conf {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ}
    [∀ μ, NeZero (B μ)] (c : Plaquette4D B → ℝ) (j : ℤ) (W : Link4D B → G) :
    energySum R c (shift0Conf j W) =
      energySum R (fun p ↦ c ((shift0PlaqEquiv j).symm p)) W := by
  unfold energySum
  simp only [plaquetteHolonomy4D_shift0Conf]
  have key := Equiv.sum_comp (shift0PlaqEquiv (N := B) j)
    (fun p ↦ c ((shift0PlaqEquiv j).symm p) *
      (1 - charPlaq G R (plaquetteHolonomy4D W p) / (d : ℝ)))
  simp only [Equiv.symm_apply_apply] at key
  exact key

section Window

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}

theorem isWinPoly_energyTerm (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {k₀ w : ℕ} (hwL : w + 1 ≤ L) (c : Plaquette4D (cons4 L Ms) → ℝ) (hc : InWindow k₀ w c)
    (x : (ZMod L × Link3D Ms) ⊕ (ZMod L × Plaquette3D Ms)) :
    IsWinPoly G R β k₀ w (2 * (2 * (d : ℝ) + 1) / (d : ℝ) * |c (plaqSplitEquiv L Ms x)|)
      (fun U : Link4D (cons4 L Ms) → G ↦ c (plaqSplitEquiv L Ms x) *
        ((2 * (d : ℝ) + 1) / (d : ℝ) -
          plaqW G R β U (plaqSplitEquiv L Ms x) / (β * (d : ℝ)))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hβne : β ≠ 0 := hβ.ne'
  by_cases h0 : c (plaqSplitEquiv L Ms x) = 0
  · have hz := IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL 0
    rw [abs_zero] at hz
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ c (plaqSplitEquiv L Ms x) *
        ((2 * (d : ℝ) + 1) / (d : ℝ) -
          plaqW G R β U (plaqSplitEquiv L Ms x) / (β * (d : ℝ)))) = fun _ ↦ (0 : ℝ) := by
      funext U
      rw [h0, zero_mul]
    rw [hfun, h0, abs_zero, mul_zero]
    exact hz
  · have hW : IsWinPoly G R β k₀ w (β * (2 * (d : ℝ) + 1))
        (fun U : Link4D (cons4 L Ms) → G ↦ plaqW G R β U (plaqSplitEquiv L Ms x)) := by
      obtain ⟨k, hk0, hk⟩ := hc _ h0
      rcases x with ⟨t, ⟨y, a⟩⟩ | ⟨t, ⟨y, ab⟩⟩
      · have ht : t = ((k₀ + k : ℕ) : ZMod L) := hk0
        have hkw : k < w := by
          have h' : (if (0 : Fin 4) = 0 then k < w else k ≤ w) := hk
          simpa using h'
        rw [ht]
        exact isWinPoly_layerPlaq R β k₀ hkw hwL (y, a)
      · have ht : t = ((k₀ + k : ℕ) : ZMod L) := hk0
        have hkw : k ≤ w := by
          have h' : (if (Fin.succ ab.1.1 : Fin 4) = 0 then k < w else k ≤ w) := hk
          simpa [Fin.succ_ne_zero] using h'
        rw [ht]
        exact isWinPoly_slicePlaq R β k₀ hkw hwL (y, ab)
    have h1 := IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL
      (c (plaqSplitEquiv L Ms x) * ((2 * (d : ℝ) + 1) / (d : ℝ)))
    have h2 := hW.smul (-(c (plaqSplitEquiv L Ms x) / (β * (d : ℝ))))
    have h3 := h1.add h2
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ c (plaqSplitEquiv L Ms x) *
        ((2 * (d : ℝ) + 1) / (d : ℝ) -
          plaqW G R β U (plaqSplitEquiv L Ms x) / (β * (d : ℝ)))) =
        fun U ↦ c (plaqSplitEquiv L Ms x) * ((2 * (d : ℝ) + 1) / (d : ℝ)) +
          -(c (plaqSplitEquiv L Ms x) / (β * (d : ℝ))) *
            plaqW G R β U (plaqSplitEquiv L Ms x) := by
      funext U
      ring
    rw [hfun]
    refine h3.mono (le_of_eq ?_)
    have hA : |c (plaqSplitEquiv L Ms x) * ((2 * (d : ℝ) + 1) / (d : ℝ))| =
        |c (plaqSplitEquiv L Ms x)| * ((2 * (d : ℝ) + 1) / (d : ℝ)) := by
      rw [abs_mul, abs_of_pos (div_pos (by positivity) hdR)]
    have hB : |-(c (plaqSplitEquiv L Ms x) / (β * (d : ℝ)))| =
        |c (plaqSplitEquiv L Ms x)| / (β * (d : ℝ)) := by
      rw [abs_neg, abs_div, abs_of_pos (mul_pos hβ hdR)]
    rw [hA, hB]
    field_simp
    ring

/-- **`PEC3`.** A sum of plaquette energies carried by a time window is a polynomial of that
window. -/
theorem isWinPoly_energySum (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {k₀ w : ℕ} (hwL : w + 1 ≤ L) (c : Plaquette4D (cons4 L Ms) → ℝ) (hc : InWindow k₀ w c) :
    IsWinPoly G R β k₀ w (2 * (2 * (d : ℝ) + 1) / (d : ℝ) * ∑ p, |c p|) (energySum R c) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have hsum := IsWinPoly.sum (G := G) (L := L) (Ms := Ms) R β k₀ w hwL
    (Finset.univ : Finset ((ZMod L × Link3D Ms) ⊕ (ZMod L × Plaquette3D Ms)))
    (fun x ↦ 2 * (2 * (d : ℝ) + 1) / (d : ℝ) * |c (plaqSplitEquiv L Ms x)|)
    (fun x U ↦ c (plaqSplitEquiv L Ms x) *
      ((2 * (d : ℝ) + 1) / (d : ℝ) - plaqW G R β U (plaqSplitEquiv L Ms x) / (β * (d : ℝ))))
    (fun x _ ↦ isWinPoly_energyTerm R hβ hd hwL c hc x)
  have hfun : energySum R c = fun U : Link4D (cons4 L Ms) → G ↦
      ∑ x : (ZMod L × Link3D Ms) ⊕ (ZMod L × Plaquette3D Ms), c (plaqSplitEquiv L Ms x) *
        ((2 * (d : ℝ) + 1) / (d : ℝ) -
          plaqW G R β U (plaqSplitEquiv L Ms x) / (β * (d : ℝ))) := by
    funext U
    have key := Equiv.sum_comp (plaqSplitEquiv L Ms) (fun p ↦ c p *
      ((2 * (d : ℝ) + 1) / (d : ℝ) - plaqW G R β U p / (β * (d : ℝ))))
    rw [key]
    unfold energySum
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hterm : (2 * (d : ℝ) + 1) / (d : ℝ) - plaqW G R β U p / (β * (d : ℝ)) =
        1 - charPlaq G R (plaquetteHolonomy4D U p) / (d : ℝ) := by
      unfold plaqW shiftedChar
      field_simp
      ring
    rw [hterm]
  have hw : (∑ x : (ZMod L × Link3D Ms) ⊕ (ZMod L × Plaquette3D Ms),
      2 * (2 * (d : ℝ) + 1) / (d : ℝ) * |c (plaqSplitEquiv L Ms x)|) =
      2 * (2 * (d : ℝ) + 1) / (d : ℝ) * ∑ p, |c p| := by
    have key := Equiv.sum_comp (plaqSplitEquiv L Ms)
      (fun p ↦ 2 * (2 * (d : ℝ) + 1) / (d : ℝ) * |c p|)
    rw [key, Finset.mul_sum]
  rw [hfun, ← hw]
  exact hsum

end Window

/-- The constant of a product of centred energy sums. -/
def energyConst (d : ℕ) {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] {n : ℕ}
    (c : Fin n → Plaquette4D B → ℝ) (m : Fin n → ℝ) : ℝ :=
  ∏ i, (2 * (2 * (d : ℝ) + 1) / (d : ℝ) * (∑ p, |c i p|) + |m i|)

/-- The product of the energy sums with the coefficients `c i`, each less the constant `m i`. -/
def centredProduct {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] {n : ℕ}
    (c : Fin n → Plaquette4D B → ℝ) (m : Fin n → ℝ) (W : Link4D B → G) : ℝ :=
  ∏ i, (energySum R (c i) W - m i)

theorem centredProduct_reflLinkConfig0 {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ}
    [∀ μ, NeZero (B μ)] {n : ℕ} (c : Fin n → Plaquette4D B → ℝ) (m : Fin n → ℝ)
    (W : Link4D B → G) :
    centredProduct R c m (reflLinkConfig0 W) =
      centredProduct R (fun i p ↦ c i (reflPlaq0 p)) m W := by
  unfold centredProduct
  simp only [energySum_reflLinkConfig0]

theorem centredProduct_shift0Conf {d : ℕ} (R : ContUnitaryRep G d) {B : Fin 4 → ℕ}
    [∀ μ, NeZero (B μ)] {n : ℕ} (c : Fin n → Plaquette4D B → ℝ) (m : Fin n → ℝ) (j : ℤ)
    (W : Link4D B → G) :
    centredProduct R c m (shift0Conf j W) =
      centredProduct R (fun i p ↦ c i ((shift0PlaqEquiv j).symm p)) m W := by
  unfold centredProduct
  simp only [energySum_shift0Conf]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The variance form of the cluster bound for the products of `n` centred energy sums carried by
the window that starts at the slice `k₀' + 1`, on the box `B`, at the shift `j`, with the rate
of a cold side `N₀` and the remainder of a half side `N`. -/
def EnergyClusterAt {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    (N₀ N n k₀' w j : ℕ) (B : Fin 4 → ℕ) : Prop :=
  ∀ [∀ μ, NeZero (B μ)] (c : Fin n → Plaquette4D B → ℝ) (m : Fin n → ℝ),
    (∀ i, InWindow (k₀' + 1) w (c i)) →
    |ymExpect4D G (charPlaq G C.rep) β B (fun W ↦
          centredProduct C.rep c m (reflLinkConfig0 W) *
            centredProduct C.rep c m (shift0Conf (j : ℤ) W)) -
        ymExpect4D G (charPlaq G C.rep) β B (centredProduct C.rep c m) ^ 2| ≤
      (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) *
          max (ymExpect4D G (charPlaq G C.rep) β B (fun W ↦
              centredProduct C.rep c m (reflLinkConfig0 W) * centredProduct C.rep c m W) -
            ymExpect4D G (charPlaq G C.rep) β B (centredProduct C.rep c m) ^ 2) 0 +
        (3 / 5) * energyConst d c m ^ 2 * (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ)))

/-- **`PEC4`, on the box with a time axis.** -/
theorem energyClusterAt_cons {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    (N : ℕ) [NeZero N] (hfar : 32 * N₀ ≤ N) (n k₀' w j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * N) (hg' : N ≤ g' + 1) :
    EnergyClusterAt C β N₀ N n k₀' w j (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) := by
  intro inst c m hc
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) C.two_le_dim
  have hwL : w + 1 ≤ 2 * N := by omega
  have hfac : ∀ i, IsWinPoly G C.rep β (k₀' + 1) w
      (2 * (2 * (d : ℝ) + 1) / (d : ℝ) * (∑ p, |c i p|) + |m i|)
      (fun W ↦ energySum C.rep (c i) W - m i) := by
    intro i
    have h1 := isWinPoly_energySum C.rep hβ hd hwL (c i) (hc i)
    have h2 := IsWinPoly.const (G := G) (L := 2 * N) (Ms := fun _ : Fin 3 ↦ 2 * N) C.rep β
      (k₀' + 1) w hwL (-(m i))
    have h3 := h1.add h2
    rw [abs_neg] at h3
    have hfun : (fun W : Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G ↦
        energySum C.rep (c i) W - m i) = fun W ↦ energySum C.rep (c i) W + -(m i) := by
      funext W
      ring
    rw [hfun]
    exact h3
  have hprod := IsWinPoly.prod (G := G) hβ.le hwL n _ _ hfac
  exact winPoly_variance_cluster_of_one_cold_box C hβ.le hN₀ hcold N hfar hprod j g' hL hg'

theorem cube4_eq_cons4 (L : ℕ) : cube4 L = cons4 L (fun _ : Fin 3 ↦ L) := by
  funext μ
  fin_cases μ <;> rfl

/-- **`PEC4`, on the cubic torus.** -/
theorem energyClusterAt_cube {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    (N : ℕ) [NeZero N] (hfar : 32 * N₀ ≤ N) (n k₀' w j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * N) (hg' : N ≤ g' + 1) :
    EnergyClusterAt C β N₀ N n k₀' w j (cube4 (2 * N)) := by
  rw [cube4_eq_cons4]
  exact energyClusterAt_cons C hβ hN₀ hcold N hfar n k₀' w j g' hL hg'

/-- **`PEC4`, read on the cubic torus.**  ONE COLD BOX, EVERY LARGER TORUS: THE REFLECTED PAIR OF
A PRODUCT OF CENTRED ENERGY SUMS DECAYS AT THE RATE OF THE COLD SIDE, NORMALISED BY ITS OWN
REFLECTED VARIANCE. -/
theorem energy_variance_cluster_cube {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    (N : ℕ) [NeZero N] (hfar : 32 * N₀ ≤ N) (n k₀' w j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * N) (hg' : N ≤ g' + 1)
    (c : Fin n → Plaquette4D (cube4 (2 * N)) → ℝ) (m : Fin n → ℝ)
    (hc : ∀ i, InWindow (k₀' + 1) w (c i)) :
    |ymExpect4D G (charPlaq G C.rep) β (cube4 (2 * N)) (fun W ↦
          centredProduct C.rep c m (reflLinkConfig0 W) *
            centredProduct C.rep c m (shift0Conf (j : ℤ) W)) -
        ymExpect4D G (charPlaq G C.rep) β (cube4 (2 * N)) (centredProduct C.rep c m) ^ 2| ≤
      (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) *
          max (ymExpect4D G (charPlaq G C.rep) β (cube4 (2 * N)) (fun W ↦
              centredProduct C.rep c m (reflLinkConfig0 W) * centredProduct C.rep c m W) -
            ymExpect4D G (charPlaq G C.rep) β (cube4 (2 * N)) (centredProduct C.rep c m) ^ 2) 0 +
        (3 / 5) * energyConst d c m ^ 2 * (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) :=
  energyClusterAt_cube C hβ hN₀ hcold N hfar n k₀' w j g' hL hg' c m hc

end

end Aperanton.PlaquetteEnergyCluster4D
