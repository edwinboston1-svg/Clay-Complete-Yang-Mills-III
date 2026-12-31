/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
import Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
/-!
# At every outside the field of a block step is one field, up to a turn, except with a small chance

Namespace `Aperanton.AtEveryOutsideTheFieldOfABlockStepIsOneFieldUpToATurnExceptWithASmallChance4D`.

## What it binds

One block step of the side `L = 2 ^ J` in SU(2) with frames on a torus of four dimensions, over a
held coarse field `V`. The variables are the fine links and the frames `r (y, z)` of the coarse
sites `y` at the fine sites `z`; a point `x` of the product over all of them has the field
`fieldOf x` and the frames `framesOf x`. The weight is Wilson's weight of the fine field at the
coupling `β` times the density of the frames and of the coarse links, in the letters `α₁`, `α₂` of
`TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D`. A window has `m`
coarse sites a side. `canSave` is the set of the points whose pair can lower the energy of the
window by more than `δ` through a change inside it. `OneUpToATurn C J m p y₀ δ U₁ U₂ r₁ r₂` says
that one turn of the fine lattice carries the second pair to the first at every coarse site at a
distance `p + R` from the wall, up to `s` with
`s ^ 2 ≤ C (J + 1) ^ 2 m ^ 4 (L ^ 6 δ + L ^ 4 exp (- R / (C (J + 1) ^ 2)))`.

## What it proves

1. `cannotSave_inner`: a pair that saves at most `δ` in a window saves at most `δ` in every window
   inside it.
2. `two_pairs_one_of_plaquettes`: TWO PAIRS OVER ONE COARSE FIELD OF SMALL PLAQUETTES. If the
   plaquettes of `V` are at most `t` in the window, both pairs save at most `δ` there, and
   `C (J + 1) ^ 6 (t ^ 2 m ^ 4 + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4) ≤ 1`, the two pairs are one up to a
   turn from `8 + 12 k` coarse sites inside the wall on. Their energies are free, and so is all they
   are outside the window.
3. `isOpen_canSave`, `chance_of_canSave`: to be able to save more than `δ` is an open condition, and
   at every outside its chance is at most `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4)`
   for `M` above a number times `β m ^ 4 L ^ 4`.
4. `one_field_at_every_outside`: AT EVERY OUTSIDE THE FIELD INSIDE A WINDOW IS ONE FIELD, UP TO A
   TURN, EXCEPT WITH A SMALL CHANCE. One open set `E`, free of the coupling and of the outside, has
   the chance of 3 at every outside, and any two points off `E` are one up to a turn, in the sense
   of 2.

## The proof

The energy of a pair that saves at most `δ` decays from the wall of the window down to the energy of
the coarse field, so in an inner window all its energies are small. There the two pairs exchange
parts, and what the exchange gives is paid by `δ` and the wall. The set of the points that can save
is a union, over the changed inner variables, of sets on which one continuous energy lies below
another by more than `δ`; and an event on which every point can save `δ` is rare, since the changed
point has a weight larger by `exp (β δ / 2)` up to counted numbers.

## The row

`TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D` compares two pairs of small
energies. `TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D` has the
chance of a large energy. This module joins them: the comparison needs the plaquettes of the coarse
field alone, and it holds off one rare set at every outside.

## The constants at the values the hypotheses force

With `δ` equal to `8160 m ^ 4 L ^ 4 log M / β` the chance of `E` is at most
`exp (2 b + 12 m ^ 4) M ^ (- 2040 m ^ 4 L ^ 4)`. AGAINST THE QUANTITY IT STANDS BESIDE: `s ^ 2` is
then a number times `(J + 1) ^ 2 m ^ 8 L ^ 10 log M / β` and the part of the wall, so the two fields
agree up to a power of `L` over the square root of `β`, the size of the noise of a plaquette.

## The controls

A pair and its turn: the two have the same energies, and `s = 0` is allowed with this turn. The
forged claim leaves the turn out of 2: over the coarse field one a flat pair and its turn by a
function of the fine sites refute it.

## The field it works towards

The means of the orders of the annulus (root 2371) ask at every level that the field near a place
reads the variables far away only through a small number, at every outside, in the second hypothesis
of the end theorem of SU(2) (root 2935).

## The names it supplies

`siteEnergy_outside`; `cannotSave_inner`; `OneUpToATurn`; `bound_mono`;
`two_pairs_one_of_plaquettes`; `canSave`; `isOpen_canSave`; `chance_of_canSave`;
`one_field_at_every_outside`.

## The domain of the statements

Every torus with `Nf = 2 ^ J Nc`, `J ≥ 1`, windows of `m ≥ 1` coarse sites a side with `m + 4 ≤ Nc`,
every coarse field with plaquettes at most `t` in the window, every `δ ≥ 0`; `α₁`, `α₂` positive,
`β ≥ 1`; in 4 every outside and every positive factor `h` with the bound stated.
-/

set_option autoImplicit false

namespace Aperanton.AtEveryOutsideTheFieldOfABlockStepIsOneFieldUpToATurnExceptWithASmallChance4D



noncomputable section

open MeasureTheory Finset
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks coarseOf)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D (smallBall
  smallBall_le_one smallBall_pos smallBall_ge)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (pt_inj)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy
  siteEnergy_nonneg siteEnergy_congr exists_place_near)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave window_energy_le)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D (turnedField
  turnedFrames pt_pt)
open Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D (two_pairs_one)

/-! ## Section 1. A window inside a window -/

section Inner

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ} {α₁ α₂ δ : ℝ}
  {y₀ : Site4D Nc} {m n : ℕ} {a : Pt} {U : Link4D Nf → SU2Group}
  {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

/-- A change inside an inner window leaves the energies of the coarse sites off this window. -/
theorem siteEnergy_outside (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 1 < Nc μ)
    (ha : ∀ μ, a μ + n ≤ m) {U' : Link4D Nf → SU2Group} {r' : Site4D Nc × Site4D Nf → SU2Group}
    (hU : ∀ z μ, (∀ c ∈ Win 2 (n - 1), (coarseOf L z : Site4D Nc) ≠ pt (pt y₀ a) c) →
      U' (z, μ) = U (z, μ))
    (hr : ∀ y, (∀ c ∈ Win 2 (n - 1), y ≠ pt (pt y₀ a) c) → ∀ z, r' (y, z) = r (y, z)) {c : Pt}
    (hc : c ∈ Win 1 m) (hout : ∀ b ∈ Win 1 n, c ≠ a + b) :
    siteEnergy α₁ α₂ L U' r' V (pt y₀ c) = siteEnergy α₁ α₂ L U r V (pt y₀ c) := by
  have hcN : ∀ μ, c μ < Nc μ := fun μ ↦ by
    have h1 := (mem_win.mp hc μ).2
    have h2 := hm μ
    omega
  have hbN : ∀ b ∈ Win 1 n, ∀ μ, (a + b) μ < Nc μ := fun b hb μ ↦ by
    have h1 := (mem_win.mp hb μ).2
    have h2 := hm μ
    have h3 := ha μ
    change a μ + b μ < Nc μ
    omega
  have key : ∀ b ∈ Win 1 n, (pt y₀ c : Site4D Nc) ≠ pt (pt y₀ a) b := fun b hb h ↦ by
    rw [pt_pt] at h
    exact hout b hb (pt_inj hcN (hbN b hb) h)
  have hin : ∀ b ∈ Win 2 (n - 1), b ∈ Win 1 n := fun b hb ↦ mem_win.mpr fun μ ↦ by
    have h1 := mem_win.mp hb μ
    omega
  refine siteEnergy_congr hL hNf α₁ α₂ V (fun z μ hz ↦ hU z μ fun b hb h ↦ ?_)
    (hr _ fun b hb h ↦ key b (hin b hb) h) fun ν ↦ hr _ fun b hb h ↦ ?_
  · obtain ⟨b', h1, h2⟩ := exists_place_near (pt y₀ a) (fun μ ↦ by
      have h3 := (mem_win.mp hb μ).1
      omega) hz h
    refine key b' (mem_win.mpr fun μ ↦ ?_) h1
    have h3 := mem_win.mp hb μ
    have h4 := h2 μ
    omega
  · rw [shift_pt, pt_pt] at h
    have hup : ∀ μ, Function.update c ν (c ν + 1) μ < Nc μ := fun μ ↦ by
      have h2 := hm μ
      have h3 := (mem_win.mp hc μ).2
      by_cases hμ : μ = ν
      · rw [hμ, Function.update_self]
        rw [hμ] at h2 h3
        omega
      · rw [Function.update_of_ne hμ]
        omega
    have h1 := pt_inj hup (hbN b (hin b hb)) h
    refine hout (Function.update b ν (b ν - 1)) (mem_win.mpr fun μ ↦ ?_) (funext fun μ ↦ ?_)
    · have h3 := mem_win.mp hb μ
      by_cases hμ : μ = ν
      · rw [hμ, Function.update_self]
        rw [hμ] at h3
        omega
      · rw [Function.update_of_ne hμ]
        omega
    · have h3 := (mem_win.mp hb μ).1
      have h4 : Function.update c ν (c ν + 1) μ = a μ + b μ := congrFun h1 μ
      change c μ = a μ + Function.update b ν (b ν - 1) μ
      by_cases hμ : μ = ν
      · rw [hμ, Function.update_self] at h4 ⊢
        rw [hμ] at h3
        omega
      · rw [Function.update_of_ne hμ] at h4 ⊢
        exact h4

/-- **(1) `cannotSave_inner`.** A PAIR THAT CANNOT SAVE IN A WINDOW CANNOT SAVE IN A WINDOW INSIDE
    IT, with the same number. -/
theorem cannotSave_inner (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 1 < Nc μ)
    (ha : ∀ μ, a μ + n ≤ m) (h : CannotSave α₁ α₂ L y₀ m δ U r V) :
    CannotSave α₁ α₂ L (pt y₀ a) n δ U r V := by
  intro U' r' hU hr
  have hin : ∀ b ∈ Win 2 (n - 1), a + b ∈ Win 2 (m - 1) := fun b hb ↦ mem_win.mpr fun μ ↦ by
    have h1 := mem_win.mp hb μ
    have h2 := ha μ
    change 2 ≤ a μ + b μ ∧ a μ + b μ ≤ m - 1
    omega
  have h1 := h U' r' (fun z μ hz ↦ hU z μ fun b hb h2 ↦ hz (a + b) (hin b hb) (by rw [h2, pt_pt]))
    fun y hy ↦ hr y fun b hb h2 ↦ hy (a + b) (hin b hb) (by rw [h2, pt_pt])
  obtain ⟨S, hS⟩ : ∃ S : Finset Pt, S = (Win 1 n).image fun b ↦ a + b := ⟨_, rfl⟩
  have hsub : S ⊆ Win 1 m := fun c hc ↦ by
    rw [hS] at hc
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
    refine mem_win.mpr fun μ ↦ ?_
    have h3 := mem_win.mp hb μ
    have h4 := ha μ
    change 1 ≤ a μ + b μ ∧ a μ + b μ ≤ m
    omega
  have hinj : Set.InjOn (fun b : Pt ↦ a + b) (Win 1 n : Set Pt) := fun b _ b' _ h4 ↦ by
    refine funext fun μ ↦ ?_
    have h5 : a μ + b μ = a μ + b' μ := congrFun h4 μ
    omega
  have hs : ∀ F : Site4D Nc → ℝ, ∑ c ∈ Win 1 m, F (pt y₀ c) =
      ∑ c ∈ Win 1 m \ S, F (pt y₀ c) + ∑ b ∈ Win 1 n, F (pt (pt y₀ a) b) := fun F ↦ by
    have h3 : ∑ c ∈ S, F (pt y₀ c) = ∑ b ∈ Win 1 n, F (pt (pt y₀ a) b) := by
      rw [hS, sum_image hinj]
      exact sum_congr rfl fun b _ ↦ by rw [pt_pt]
    rw [← sum_sdiff hsub, h3]
  have e1 := hs (siteEnergy α₁ α₂ L U r V)
  have e2 := hs (siteEnergy α₁ α₂ L U' r' V)
  have e3 : ∑ c ∈ Win 1 m \ S, siteEnergy α₁ α₂ L U' r' V (pt y₀ c) =
      ∑ c ∈ Win 1 m \ S, siteEnergy α₁ α₂ L U r V (pt y₀ c) := sum_congr rfl fun c hc ↦ by
    obtain ⟨hc1, hc2⟩ := mem_sdiff.mp hc
    refine siteEnergy_outside hL hNf hm ha hU hr hc1 fun b hb h2 ↦ hc2 ?_
    rw [hS, h2]
    exact mem_image_of_mem (fun b : Pt ↦ a + b) hb
  linarith only [h1, e1, e2, e3]

end Inner

/-! ## Section 2. Two pairs over one coarse field of small plaquettes -/

section Plaquettes

/-- **(2) `OneUpToATurn`.** Two pairs of a fine field and frames are one, up to one turn `g` of the
    fine lattice, deep in a window of `m` coarse sites a side: at every coarse site at a distance
    `p + R` from the wall the frames of the coarse sites near it differ by at most `s`, and the
    links of its cube by at most `s` in the fourth powers, where `s ^ 2` is at most
    `C (J + 1) ^ 2 m ^ 4 (L ^ 6 δ + L ^ 4 exp (- R / (C (J + 1) ^ 2)))` for the side `L = 2 ^ J`. -/
def OneUpToATurn {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (C : ℝ)
    (J m p : ℕ) (y₀ : Site4D Nc) (δ : ℝ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) : Prop :=
  ∃ g : Site4D Nf → SU2Group, ∀ (R : ℕ) (c₀ : Pt), c₀ ∈ Win (p + R) (m - p - R) →
    ∃ s : ℝ, 0 ≤ s ∧
      s ^ 2 ≤ C * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * (((2 ^ J : ℕ) : ℝ) ^ 6 * δ +
        ((2 ^ J : ℕ) : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))))) ∧
      (∀ y' z, NearBlock (2 ^ J) (pt y₀ c₀) z → NearBlock (2 ^ J) y' z →
        ‖quat (r₁ (y', z)) - quat (turnedFrames g r₂ (y', z))‖ ≤ s) ∧
      ∑ l ∈ cubeLinks (2 ^ J) (pt y₀ c₀), ‖quat (U₁ l) - quat (turnedField g U₂ l)‖ ^ 4 ≤ s ^ 4

theorem bound_mono {C₁ C₂ j n m A B R : ℝ} (C0 : 0 < C₁) (hC : C₁ ≤ C₂) (j0 : 0 < j) (n0 : 0 ≤ n)
    (hn : n ≤ m) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (R0 : 0 ≤ R) :
    C₁ * (j * (n ^ 4 * (A + B * Real.exp (-(R / (C₁ * j)))))) ≤
      C₂ * (j * (m ^ 4 * (A + B * Real.exp (-(R / (C₂ * j)))))) := by
  have h1 : R / (C₂ * j) ≤ R / (C₁ * j) :=
    div_le_div_of_nonneg_left R0 (mul_pos C0 j0) (mul_le_mul_of_nonneg_right hC j0.le)
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h1)) B0
  have h3 : 0 ≤ A + B * Real.exp (-(R / (C₁ * j))) :=
    add_nonneg A0 (mul_nonneg B0 (Real.exp_pos _).le)
  have h4 := mul_le_mul (pow_le_pow_left₀ n0 hn 4) (add_le_add le_rfl h2) h3
    (pow_nonneg (n0.trans hn) 4)
  exact mul_le_mul hC (mul_le_mul_of_nonneg_left h4 j0.le)
    (mul_nonneg j0.le (mul_nonneg (pow_nonneg n0 4) h3)) (C0.le.trans hC)

/-- **(2) `two_pairs_one_of_plaquettes`.** TWO PAIRS THAT CANNOT SAVE OVER A COARSE FIELD OF SMALL
    PLAQUETTES ARE ONE, UP TO A TURN. The numbers `C` and `θ < 1` depend on `α₁` and `α₂` alone. The
    plaquettes of the coarse field are at most `t` in a window of `m` coarse sites a side, two pairs
    over it cannot save more than `δ` there, and
    `C (J + 1) ^ 6 (t ^ 2 m ^ 4 + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4) ≤ 1` for the side `L = 2 ^ J` of the
    blocks. Then the two pairs are one from `8 + 12 k` coarse sites inside the wall on. The energies
    of the pairs are free, and so is all they are outside the window. -/
theorem two_pairs_one_of_plaquettes {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ (J m k : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t δ : ℝ), 0 < J →
        (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ →
          (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
            C * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
              θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ 1 →
                CannotSave α₁ α₂ (2 ^ J) y₀ m δ U₁ r₁ V → CannotSave α₁ α₂ (2 ^ J) y₀ m δ U₂ r₂ V →
                  OneUpToATurn C J m (8 + 12 * k) y₀ δ U₁ U₂ r₁ r₂ := by
  obtain ⟨C₁, θ, C₁0, θ0, θ1, h₁⟩ := window_energy_le a₁ a₂
  obtain ⟨C₂, C₂0, h₂⟩ := two_pairs_one a₁ a₂
  have hC1 : 0 < C₁ + 1 := by linarith only [C₁0]
  refine ⟨C₂ * (C₁ + 1), θ, mul_pos C₂0 hC1, θ0, θ1, ?_⟩
  intro J m k Nf Nc _ _ U₁ U₂ r₁ r₂ V y₀ t δ hJ hNf hm t0 d0 hV hX s₁ s₂
  unfold OneUpToATurn
  by_cases hmk : m < 24 * k + 2
  · refine ⟨fun _ ↦ 1, fun R c₀ hc₀ ↦ absurd (mem_win.mp hc₀ 0) fun h ↦ ?_⟩
    have h3 := h.1.trans h.2
    omega
  obtain ⟨n, hn⟩ : ∃ n, n = m - 24 * k - 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Pt, ∀ μ, a μ = 12 * k + 1 := ⟨fun _ ↦ 12 * k + 1, fun _ ↦ rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = C₁ * (t ^ 2 * (m : ℝ) ^ 4 + δ) +
      C₁ * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) := ⟨_, rfl⟩
  have hL0 : 0 < 2 ^ J := Nat.two_pow_pos J
  have hm1 : ∀ μ, m + 1 < Nc μ := fun μ ↦ by
    have h3 := hm μ
    omega
  have hnN : ∀ μ, n + 4 ≤ Nc μ := fun μ ↦ by
    have h3 := hm μ
    omega
  have han : ∀ μ, a μ + n ≤ m := fun μ ↦ by
    rw [ha]
    omega
  have L1 : 1 ≤ ℓ ^ 2 := by
    rw [hℓ]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_two_pow)
  have ℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg m) 4
  have P0 : 0 ≤ t ^ 2 * (m : ℝ) ^ 4 := mul_nonneg (sq_nonneg t) m0
  have Q0 : 0 ≤ θ ^ k * ((m : ℝ) ^ 4 * ℓ ^ 4) :=
    mul_nonneg (pow_nonneg θ0 k) (mul_nonneg m0 (pow_nonneg ℓ0 4))
  have hD : δ ≤ δ * ℓ ^ 2 := le_mul_of_one_le_right d0 L1
  -- the energies of a pair that cannot save, at the coarse sites of the inner window
  have low : ∀ (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      CannotSave α₁ α₂ (2 ^ J) y₀ m δ U r V → ∀ c ∈ Win 0 (n + 1),
        siteEnergy α₁ α₂ (2 ^ J) U r V (pt (pt y₀ a) c) ≤ e := by
    intro U r hs c hc
    have h3 := h₁ J Nf Nc y₀ m k t δ U r V hJ hNf hm t0 d0 hV hs
    rw [← he] at h3
    have h4 : a + c ∈ Win (1 + 12 * k) (m - 12 * k) := mem_win.mpr fun μ ↦ by
      have h5 := mem_win.mp hc μ
      have h6 := ha μ
      change 1 + 12 * k ≤ a μ + c μ ∧ a μ + c μ ≤ m - 12 * k
      omega
    rw [pt_pt]
    exact (single_le_sum (f := fun c ↦ siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c))
      (fun c _ ↦ siteEnergy_nonneg a₁.le a₂.le (2 ^ J) U r V _) h4).trans h3
  rw [← hℓ] at he hX
  have e0 : 0 ≤ e := by
    rw [he, mul_assoc]
    exact add_nonneg (mul_nonneg C₁0.le (add_nonneg P0 d0)) (mul_nonneg C₁0.le Q0)
  have h5 : e + δ * ℓ ^ 2 ≤ (C₁ + 1) * (t ^ 2 * (m : ℝ) ^ 4 + δ * ℓ ^ 2 +
      θ ^ k * ((m : ℝ) ^ 4 * ℓ ^ 4)) := by
    have h6 := mul_le_mul_of_nonneg_left hD C₁0.le
    rw [he]
    linarith only [h6, P0, Q0]
  have j1 : (0 : ℝ) < (J : ℝ) + 1 := Nat.cast_add_one_pos J
  have hX' : C₂ * (((J : ℝ) + 1) ^ 6 * (e + δ * ℓ ^ 2)) ≤ 1 := by
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (pow_pos j1 6).le) C₂0.le
    refine h6.trans (le_trans (le_of_eq ?_) hX)
    ring
  rw [hℓ] at hX'
  obtain ⟨g, hg⟩ := h₂ J (2 ^ J) n Nf Nc U₁ U₂ r₁ r₂ V (pt y₀ a) δ e rfl hJ hNf hnN d0 e0 hX'
    (cannotSave_inner hL0 hNf hm1 han s₁) (cannotSave_inner hL0 hNf hm1 han s₂)
      (low U₁ r₁ s₁) (low U₂ r₂ s₂)
  refine ⟨g, fun R c₀ hc₀ ↦ ?_⟩
  have hw := mem_win.mp hc₀
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Pt, ∀ μ, c₁ μ = c₀ μ - (12 * k + 1) :=
    ⟨fun μ ↦ c₀ μ - (12 * k + 1), fun _ ↦ rfl⟩
  have e1 : (pt (pt y₀ a) c₁ : Site4D Nc) = pt y₀ c₀ := by
    rw [pt_pt]
    refine congrArg (pt y₀) (funext fun μ ↦ ?_)
    have h3 := hw μ
    change a μ + c₁ μ = c₀ μ
    rw [ha, hc₁]
    omega
  obtain ⟨s, s0, s1, s2, s3⟩ := hg R c₁ (mem_win.mpr fun μ ↦ by
    have h3 := hw μ
    rw [hc₁]
    omega)
  rw [e1] at s2 s3
  have hnm : (n : ℝ) ≤ m := by
    have h3 : n ≤ m := by omega
    exact_mod_cast h3
  exact ⟨s, s0, s1.trans (bound_mono C₂0 (le_mul_of_one_le_right C₂0.le (by linarith only [C₁0]))
    (pow_pos j1 2) (Nat.cast_nonneg n) hnm (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) d0)
      (pow_nonneg (Nat.cast_nonneg _) 4) (Nat.cast_nonneg R)), s2, s3⟩

end Plaquettes

/-! ## Section 3. The chance that a pair can save, at every outside -/

section Chance

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(3) `canSave`.** The values of all links and frames whose pair can save more than `δ` by a
    change inside the window. -/
def canSave (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m : ℕ)
    (δ : ℝ) (V : Link4D Nc → SU2Group) : Set (StepCell Nf Nc → SU2Group) :=
  {x | ¬ CannotSave α₁ α₂ L y₀ m δ (fieldOf x) (framesOf x) V}

/-- **(3) `isOpen_canSave`.** To be able to save more than `δ` is an open condition. -/
theorem isOpen_canSave (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) (δ : ℝ)
    (V : Link4D Nc → SU2Group) : IsOpen (canSave Nf α₁ α₂ L y₀ m δ V) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : (StepCell Nf Nc → SU2Group) → ℝ, ∀ x, W x =
      ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V (pt y₀ c) := ⟨_, fun _ ↦ rfl⟩
  have hWc : Continuous W := by
    rw [funext hW]
    exact continuous_finsetSum _ fun c _ ↦ continuous_siteEnergy α₁ α₂ L V (pt y₀ c)
  -- the values `w` of the inner variables put into `x`
  obtain ⟨M, hM, hM'⟩ : ∃ M : (StepCell Nf Nc → SU2Group) → (StepCell Nf Nc → SU2Group) →
      StepCell Nf Nc → SU2Group, (∀ w x, ∀ i ∈ innerCells Nf L y₀ m, M w x i = w i) ∧
        ∀ w x, ∀ i ∉ innerCells Nf L y₀ m, M w x i = x i :=
    ⟨fun w x i ↦ if i ∈ innerCells Nf L y₀ m then w i else x i,
      fun w x i hi ↦ ite_eq_left hi, fun w x i hi ↦ ite_eq_right hi⟩
  have hMc : ∀ w, Continuous (M w) := fun w ↦ continuous_pi fun i ↦ by
    by_cases hi : i ∈ innerCells Nf L y₀ m
    · rw [funext fun x ↦ hM w x i hi]
      exact continuous_const
    · rw [funext fun x ↦ hM' w x i hi]
      exact continuous_apply i
  have h2 : canSave Nf α₁ α₂ L y₀ m δ V = ⋃ w, {x | W (M w x) + δ < W x} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      by_contra hno
      refine hx fun U' r' h3 h4 ↦ ?_
      by_contra h5
      refine hno ⟨Sum.elim U' r', ?_⟩
      have h6 : M (Sum.elim U' r') x = Sum.elim U' r' := funext fun i ↦ by
        by_cases hi : i ∈ innerCells Nf L y₀ m
        · exact hM _ x i hi
        · rw [hM' _ x i hi]
          rcases i with ⟨z, μ⟩ | ⟨y, z⟩
          · exact (h3 z μ fun c hc h7 ↦ hi (mem_innerCells.mpr ⟨c, hc, h7⟩)).symm
          · exact (h4 y (fun c hc h7 ↦ hi (mem_innerCells.mpr ⟨c, hc, h7⟩)) z).symm
      change W (M (Sum.elim U' r') x) + δ < W x
      rw [h6, hW, hW]
      exact not_le.mp h5
    · rintro ⟨w, hw⟩ hx
      have hw' : W (M w x) + δ < W x := hw
      rw [hW, hW] at hw'
      refine absurd (hx (fieldOf (M w x)) (framesOf (M w x)) (fun z μ h3 ↦ ?_)
        fun y h3 z ↦ ?_) (not_le.mpr hw')
      · refine hM' w x (Sum.inl (z, μ)) fun hi ↦ ?_
        obtain ⟨c, hc, h7⟩ := mem_innerCells.mp hi
        exact h3 c hc h7
      · refine hM' w x (Sum.inr (y, z)) fun hi ↦ ?_
        obtain ⟨c, hc, h7⟩ := mem_innerCells.mp hi
        exact h3 c hc h7
  rw [h2]
  exact isOpen_iUnion fun w ↦ isOpen_lt ((hWc.comp (hMc w)).add continuous_const) hWc

/-- **(3) `chance_of_canSave`.** THE CHANCE THAT A PAIR CAN SAVE, AT EVERY OUTSIDE. With the inner
    variables of the window free, and any others with them (the set `S`), all the rest held at any
    `x₀`, and a positive factor `h` of the other parts of a longer chain that changes by at most
    `exp b` when the inner variables move, the pair can save more than `δ` with a chance of at most
    `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 2 ^ (4 J))`, for every natural number `M` above
    `4 β (128 + 12 α₁ + 2592 α₂) m ^ 4 2 ^ (4 J)`. -/
theorem chance_of_canSave {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) {J m M : ℕ} {δ β b : ℝ}
    (y₀ : Site4D Nc) (V : Link4D Nc → SU2Group) {h : (StepCell Nf Nc → SU2Group) → ℝ}
    {S : Finset (StepCell Nf Nc)} (x₀ : StepCell Nf Nc → SU2Group) (hm0 : 0 < m)
    (hNf : ∀ μ, Nf μ = 2 ^ J * Nc μ) (hm : ∀ μ, m + 4 ≤ Nc μ) (hβ : 1 ≤ β)
    (hM : 4 * (β * (128 + 12 * α₁ + 2592 * α₂) * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)) < M)
    (hS : innerCells Nf (2 ^ J) y₀ m ⊆ S) (hhm : Measurable h) (h0 : ∀ x, 0 < h x)
    (hb : ∀ x x' : StepCell Nf Nc → SU2Group,
      (∀ i, i ∉ innerCells Nf (2 ^ J) y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x) :
    (∫⋯∫⁻_S, (canSave Nf α₁ α₂ (2 ^ J) y₀ m δ V).indicator
        (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x))
          ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (Real.exp (2 * b + 12 * (m : ℝ) ^ 4 - β / 2 * δ) *
        (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) *
        (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x))
          ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨L, hLd⟩ : ∃ L, L = 2 ^ J := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLd]
    exact Nat.two_pow_pos J
  rw [← hLd] at hNf hM hS hb ⊢
  -- the size of the moves
  obtain ⟨A, hA⟩ : ∃ A, A = 128 + 12 * α₁ + 2592 * α₂ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA]
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hm0)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have hβ0 : 0 < β := one_pos.trans_le hβ
  obtain ⟨X, hX⟩ : ∃ X, X = β * A * ((m : ℝ) ^ 4 * (L : ℝ) ^ 4) := ⟨_, rfl⟩
  have hw1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 * (L : ℝ) ^ 4 := one_le_mul_of_one_le_of_one_le hm1 hL4
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hβ hA1) hw1
  have hX0 : 0 < X := one_pos.trans_le hX1
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / X := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hXη : X * η = 1 := by
    rw [hη, mul_one_div, div_self hX0.ne']
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact (div_le_one hX0).mpr hX1
  have hsq : √(η ^ 2) = η := Real.sqrt_sq hη0.le
  have hcard : ((windowSites y₀ m).card : ℝ) ≤ (m : ℝ) ^ 4 := by
    exact_mod_cast card_windowSites_le y₀ m
  have hc0 : (0 : ℝ) ≤ (windowSites y₀ m).card := Nat.cast_nonneg _
  have hε₁ : α₁ * β / 4 * η ^ 2 ≤ 1 := by
    have h3 : α₁ * β / 4 ≤ X := by
      have h4 : α₁ / 4 ≤ A * ((m : ℝ) ^ 4 * (L : ℝ) ^ 4) := by
        refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hA1) hw1)
        rw [hA]
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hβ0.le
      rw [hX]
      linarith
    have h6 := mul_le_mul_of_nonneg_right h3 hη0.le
    rw [hXη] at h6
    have h7 := mul_le_mul h6 hη1 hη0.le zero_le_one
    linarith
  have hε₃ : β / 2 * ((windowSites y₀ m).card *
      ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √(η ^ 2))) ≤ 1 := by
    rw [hsq]
    have h3 : β / 2 * ((windowSites y₀ m).card * ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η)) =
        β * A * (L : ℝ) ^ 4 * η * (windowSites y₀ m).card := by
      rw [hA]
      ring
    have h4 : 0 ≤ β * A * (L : ℝ) ^ 4 * η := by positivity
    rw [h3]
    refine (mul_le_mul_of_nonneg_left hcard h4).trans (le_of_eq ?_)
    rw [← hXη, hX]
    ring
  have hε₂ : (windowSites y₀ m).card *
      (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √(η ^ 2))) ≤ 1 := by
    refine le_trans ?_ hε₃
    rw [hsq]
    have h3 : α₂ * β / (2 * (L : ℝ) ^ 2) ≤ α₂ * β / 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
      have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
      linarith
    have h4 : α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * η) ≤
        α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η) ≤
        β / 2 * ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η) := by
      have h6 : 0 ≤ β / 2 * ((256 + 24 * α₁ + 1296 * α₂) * (L : ℝ) ^ 4 * η) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left (h4.trans h5) hc0).trans (le_of_eq ?_)
    ring
  -- the chance
  refine (chance_of_can_save ha₁.le ha₂.le hL hNf y₀ hm hβ0.le (pow_pos hη0 2) hε₁ hε₂ hε₃ V hhm h0
    hb hS (isOpen_canSave α₁ α₂ L y₀ m δ V).measurableSet (fun _ hx ↦ hx) x₀).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hMX : 4 * X < M := by
    rw [hX, hA]
    exact hM
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hMX
  have hMη : 16 < η ^ 2 * (M : ℝ) ^ 2 := by
    have h3 : 4 < η * M := by
      have h4 := mul_lt_mul_of_pos_left hMX hη0
      have h5 : η * (4 * X) = 4 := by
        rw [mul_comm η, mul_assoc, hXη, mul_one]
      rw [h5] at h4
      exact h4
    have h4 := mul_lt_mul'' h3 h3 (by norm_num) (by norm_num)
    linarith
  have h3 := front_le (b := b) (D := β / 2 * δ) (smallBall_pos (pow_pos hη0 2))
    (smallBall_le_one (η ^ 2)) hM0 (smallBall_ge (Nat.cast_pos.mp hM0) hMη)
    (Nat.one_le_pow 4 m hm0) (Nat.one_le_pow 4 L hL) (card_windowSites_le y₀ m)
    (card_readFrames_le hL hNf y₀ m) (card_readCells_le hL hNf y₀ m)
  rw [Nat.cast_pow] at h3
  exact h3

end Chance

/-! ## Section 4. The field of a block step inside a window, at every outside -/

section Statement

/-- **(4) `one_field_at_every_outside`.** THE FIELD OF A BLOCK STEP INSIDE A WINDOW IS ONE FIELD, UP
    TO A TURN, AT EVERY OUTSIDE, EXCEPT WITH A SMALL CHANCE. The coarse field `V` is held, with
    plaquettes of at most `t` in a window of `m` coarse sites a side, and
    `C (J + 1) ^ 6 (t ^ 2 m ^ 4 + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4) ≤ 1` for the side `L = 2 ^ J` of the
    blocks. Then there is one open set `E` of values of the fine links and the frames, free of the
    coupling, with these two properties. Any two values off `E`, whatever they are outside the
    window, are one from `8 + 12 k` coarse sites inside the wall on, up to a turn of the fine
    lattice (`OneUpToATurn`). And at every outside `x₀`, for Wilson's weight at every coupling
    `β ≥ 1` times the density of the frames and the coarse links and a positive factor `h` that
    changes by at most `exp b` when the inner variables move, the chance of `E` is at most
    `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4)`, for every natural number `M` above
    `4 β (128 + 12 α₁ + 2592 α₂) m ^ 4 L ^ 4`. The numbers `C` and `θ < 1` depend on `α₁` and `α₂`
    alone. -/
theorem one_field_at_every_outside {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ (J m k : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t δ : ℝ), 0 < J → 0 < m →
        (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ →
          (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
            C * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
              θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ 1 →
      ∃ E : Set (StepCell Nf Nc → SU2Group), IsOpen E ∧
        (∀ x ∉ E, ∀ x' ∉ E, OneUpToATurn C J m (8 + 12 * k) y₀ δ (fieldOf x) (fieldOf x')
          (framesOf x) (framesOf x')) ∧
        ∀ (M : ℕ) (β b : ℝ) (h : (StepCell Nf Nc → SU2Group) → ℝ) (S : Finset (StepCell Nf Nc))
          (x₀ : StepCell Nf Nc → SU2Group), 1 ≤ β →
          4 * (β * (128 + 12 * α₁ + 2592 * α₂) * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)) < M →
          innerCells Nf (2 ^ J) y₀ m ⊆ S → Measurable h → (∀ x, 0 < h x) →
          (∀ x x' : StepCell Nf Nc → SU2Group,
            (∀ i, i ∉ innerCells Nf (2 ^ J) y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x) →
          (∫⋯∫⁻_S, E.indicator (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x))
              ∂fun _ ↦ probHaar SU2Group) x₀ ≤
            ENNReal.ofReal (Real.exp (2 * b + 12 * (m : ℝ) ^ 4 - β / 2 * δ) *
              (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) *
              (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x))
                ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨C, θ, C0, θ0, θ1, hC⟩ := two_pairs_one_of_plaquettes a₁ a₂
  refine ⟨C, θ, C0, θ0, θ1, ?_⟩
  intro J m k Nf Nc _ _ V y₀ t δ hJ hm0 hNf hm t0 d0 hV hX
  refine ⟨canSave Nf α₁ α₂ (2 ^ J) y₀ m δ V, isOpen_canSave α₁ α₂ (2 ^ J) y₀ m δ V,
    fun x hx x' hx' ↦ ?_, fun M β b h S x₀ hβ hM hS hhm h0 hb ↦
      chance_of_canSave a₁ a₂ y₀ V x₀ hm0 hNf hm hβ hM hS hhm h0 hb⟩
  exact hC J m k Nf Nc (fieldOf x) (fieldOf x') (framesOf x) (framesOf x') V y₀ t δ hJ hNf hm t0 d0
    hV hX (not_not.mp hx) (not_not.mp hx')

end Statement

end

end Aperanton.AtEveryOutsideTheFieldOfABlockStepIsOneFieldUpToATurnExceptWithASmallChance4D
