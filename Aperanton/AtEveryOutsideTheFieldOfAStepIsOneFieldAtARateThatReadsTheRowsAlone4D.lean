/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AtEveryOutsideTheFieldOfAStepOverTheActionOfALevelIsOneFieldUpToATurn4D
import Aperanton.TwoPairsOverTheActionOfALevelAreOneAtARateThatReadsTheRowsAlone4D
/-!
# At every outside the field of a step is one field at a rate that reads the rows alone

Namespace `Aperanton.AtEveryOutsideTheFieldOfAStepIsOneFieldAtARateThatReadsTheRowsAlone4D`.

## What it binds

One block step of the side `2 ^ J` over an action `F` of the fine SU(2) link fields, above a coarse
field `V` whose plaquettes are at most `t` in a window of `m` coarse sites a side. `StepActionTwo`
collects what the action supplies there: in the box of the window it compares clean fields
(`Compares`, set 1222tw), and in the box of an inner window it falls when two fields exchange their
parts, with the data of the sites read at a short radius and over the cell of the exchange
(`WindowActionTwo`, set 1222uv).

## What it proves

1. `two_pairs_one_two_of_plaquettes`: TWO PAIRS THAT CANNOT SAVE OVER AN ACTION ARE ONE, up to one
   turn of the fine lattice, from `8 + 13 k` coarse sites inside the wall on (`OneUpToATurnTwo`).
   The hypotheses are the plaquettes of the coarse field, the cleanness of the two fine fields and
   two closing inequalities. The energies of the pairs are free.
2. `one_field_two_at_every_outside`: AT EVERY OUTSIDE THE FIELD OF THE STEP IS ONE FIELD UP TO A
   TURN, EXCEPT WITH A SMALL CHANCE. There is one open set of values of the links and frames whose
   chance is small at every outside, and any two values off it with clean fields are one in this
   sense.

## The proof

The energies of a pair that cannot save decay from the wall of the window (set 1222ty), and in the
inner window they are small enough for the exchange of parts at two radii (set 1222uv). The fields
are clean at a quarter of the number `T₀` of the sites, for they are cleaner than the number at
which the action compares fields. The open set is that of the pairs that can save (set 1222uq).

## The row

This is one step up the levels with numbers that repeat. The depth at which two pairs are one is
`960 A ^ 3 (J + 1) ^ 2` times a logarithm, and the closing number `A` reads the forms of the finer
level and the short radius of its rows. In set 1222ur it reads the distance of the exchange of the
finer level as well, and grows from level to level. The gap of the effective weight of the next
level reads its reference field from this module.

## The constants at the values the hypotheses force

With `X` the square root of the logarithm of the coupling and `J + 1` of its size, `A` is a power of
`log X` and `B` a power of `X`. The two closing inequalities ask
`t ^ 2 m ^ 4 + err + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4` below `1 / (A X) ^ 6` and below `T₀ / X ^ 6` up to
a number: `t` is an inverse power of `X` above that of `T₀`, `δ` the power `β ^ (- 1 / 2)` and `k` a
multiple of `X`. The bound of the closeness at the distance `R` from the wall carries
`B L ^ 4 exp (- R / (960 A ^ 3 (J + 1) ^ 2))`, small for `R` above `X ^ 3` times a power of `log X`.

## The controls

For `m < 26 k + 3` the set of places is empty. The forged claim says that the bound of a window
holds with the number of a smaller window.

## The field it works towards

The chance of a rough place at the next level and the exchange of outsides at every level (roots
2982, 3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`StepActionTwo`; `OneUpToATurnTwo`; `two_bound_mono`; `two_pairs_one_two_of_plaquettes`;
`one_field_two_at_every_outside`.

## The domain of the statements

SU(2), tori in four dimensions with `Nf = 2 ^ J Nc`, positive `α₁` and `α₂`, every coarse field with
small plaquettes in the window, every outside.
-/

set_option autoImplicit false

namespace Aperanton.AtEveryOutsideTheFieldOfAStepIsOneFieldAtARateThatReadsTheRowsAlone4D



noncomputable section

open MeasureTheory Finset
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy
  siteEnergy_nonneg)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf innerCells)
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D (turnedField
  turnedFrames pt_pt)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn
  cleanOn_mono)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox Compares)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
  (CannotSaveOver window_energy_over_le)
open Aperanton.TwoPairsThatCannotSaveOverTheActionOfALevelAreOneInOneGauge4D (LowOver)
open Aperanton.TwoPairsOverTheActionOfALevelAreOneAtARateThatReadsTheRowsAlone4D
open Aperanton.TheActionOfALevelHasASmallSlopeAtCleanFields4D (SlopeAtClean)
open Aperanton.TheChanceThatAPairCanSaveOverTheActionOfALevelIsSmallAtEveryOutside4D
open Aperanton.AtEveryOutsideTheFieldOfAStepOverTheActionOfALevelIsOneFieldUpToATurn4D
  (inner_box_subset cannotSaveOver_inner)

/-! ## Section 1. Two pairs over one coarse field of small plaquettes -/

section Plaquettes

/-- **(1) `StepActionTwo`.** AN ACTION OVER ONE BLOCK STEP of the side `2 ^ J`, WITH ITS EXCHANGE
    READ AT TWO RADII, for a window of `m` coarse sites a side and an inner window whose wall lies
    `13 k + 1` coarse sites inside: in the box of the window, of the side `T`, the action compares
    clean fields, and in the box of the inner window, of the side `T'`, it falls when two fields
    exchange their parts, with the data of the sites at the short radius `l₁` and over the cell `l`
    of the exchange. -/
structure StepActionTwo {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (F : (Link4D Nf → SU2Group) → ℝ)
    (Nc : Fin 4 → ℕ) (J m k l₁ l T T' R R' : ℕ) (C₁ C₂ ε err c₁ K₁ Q K₂ T₀ s E : ℝ) : Prop where
  compares : Compares F s C₁ C₂ ε err R T
  share0 : 0 ≤ ε
  share : ε ≤ 1 / 4
  err0 : 0 ≤ err
  edge : R ≤ 2 ^ J
  box : 2 ^ J * (m + 2) ≤ T
  torus : ∀ μ, T + 1 < Nf μ
  wide : ∀ μ, m + 4 ≤ Nc μ
  inner : WindowActionTwo F Nc J (2 ^ J) (m - 26 * k - 2) l₁ l T' R' c₁ K₁ Q K₂ T₀ s E
  deep : 2 ^ J * (13 * k + 1) + T' ≤ T
  hold : 2 ^ J * (m - 26 * k - 2) + 1 ≤ T'

/-- **(1) `OneUpToATurnTwo`.** Two pairs of a fine field and frames are one, up to one turn `g` of
    the fine lattice, deep in a window of `m` coarse sites a side: at every coarse site at a
    distance `p + R` from the wall the frames of the coarse sites near it differ by at most `s`, and
    the links of its cube by at most `s` in the fourth powers, where `s ^ 2` is at most
    `10 ^ 7 A ^ 3 (J + 1) ^ 2 B` times
    `m ^ 4 (L ^ 6 δ + L ^ 4 exp (- R / (960 A ^ 3 (J + 1) ^ 2))) + E` for the side `L = 2 ^ J`. The
    number `A` sets the rate of the fall, the number `B` stands beside the wall. -/
def OneUpToATurnTwo {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (A B : ℝ)
    (J m p : ℕ) (y₀ : Site4D Nc) (δ E : ℝ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) : Prop :=
  ∃ g : Site4D Nf → SU2Group, ∀ (R : ℕ) (c₀ : Pt), c₀ ∈ Win (p + R) (m - p - R) →
    ∃ s : ℝ, 0 ≤ s ∧
      s ^ 2 ≤ 10000000 * (A ^ 3 * (((J : ℝ) + 1) ^ 2 * (B * ((m : ℝ) ^ 4 *
        (((2 ^ J : ℕ) : ℝ) ^ 6 * δ + ((2 ^ J : ℕ) : ℝ) ^ 4 *
          Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E)))) ∧
      (∀ y' z, NearBlock (2 ^ J) (pt y₀ c₀) z → NearBlock (2 ^ J) y' z →
        ‖quat (r₁ (y', z)) - quat (turnedFrames g r₂ (y', z))‖ ≤ s) ∧
      ∑ l ∈ cubeLinks (2 ^ J) (pt y₀ c₀), ‖quat (U₁ l) - quat (turnedField g U₂ l)‖ ^ 4 ≤ s ^ 4

/-- A larger window in the bound of the closeness. -/
theorem two_bound_mono {A B j n m X E s : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (j0 : 0 ≤ j) (n0 : 0 ≤ n)
    (hn : n ≤ m) (X0 : 0 ≤ X) (h : s ≤ 10000000 * (A ^ 3 * (j ^ 2 * (B * (n ^ 4 * X + E))))) :
    s ≤ 10000000 * (A ^ 3 * (j ^ 2 * (B * (m ^ 4 * X + E)))) := by
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n0 hn 4) X0
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add h1 (le_refl E)) B0) (pow_nonneg j0 2)) (pow_nonneg A0 3)
  linarith only [h, h2]

/-- **(1) `two_pairs_one_two_of_plaquettes`.** TWO PAIRS THAT CANNOT SAVE OVER AN ACTION, ABOVE A
    COARSE FIELD OF SMALL PLAQUETTES, ARE ONE, UP TO A TURN, AT A RATE THAT READS THE ROWS ALONE.
    The numbers `C`, `K` and `θ < 1` depend on `α₁`, `α₂` and the two constants of the comparison
    alone. The plaquettes of the coarse field are at most `t` in a window of `m` coarse sites a
    side; the fields of the two pairs are `s₀`-clean in the box of the window, with
    `K (s₀ + 1 / L ^ 2) ≤ s` for the side `L = 2 ^ J` of the blocks and `4 s₀ ≤ T₀`; against
    `s`-clean fields the pairs cannot save more than `δ` there. With
    `X = t ^ 2 m ^ 4 + err + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4` two conditions are asked:
    `C A ^ 6 (J + 1) ^ 6 X ≤ 1` for the closing number `A`, and `C (J + 1) ^ 6 X ≤ T₀`. Then the two
    pairs are one from `8 + 13 k` coarse sites inside the wall on. The energies of the pairs are
    free, and so is all they are outside the window. -/
theorem two_pairs_one_two_of_plaquettes {α₁ α₂ C₁ C₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂)
    (h₁ : 1 / 2 ≤ C₁) (h₂ : 0 ≤ C₂) : ∃ C K θ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ (J m k l₁ l T T' R R' : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (F : (Link4D Nf → SU2Group) → ℝ) (ε err c₁ K₁ Q K₂ T₀ s s₀ E A B t δ : ℝ)
      (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc),
      StepActionTwo F Nc J m k l₁ l T T' R R' C₁ C₂ ε err c₁ K₁ Q K₂ T₀ s E → 0 ≤ t → 0 ≤ δ →
      0 ≤ s₀ → K * (s₀ + 1 / ((2 ^ J : ℕ) : ℝ) ^ 2) ≤ s → 4 * s₀ ≤ T₀ →
      A = closingNumber α₁ α₂ c₁ K₁ l₁ → B = wallFactor α₁ α₂ c₁ K₁ K₂ T₀ →
      (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
      C * (A ^ 6 * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + err + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
        θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)))) ≤ 1 →
      C * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + err + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
        θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ T₀ →
      CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U₁ →
      CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U₂ →
      CannotSaveOver F α₁ α₂ (2 ^ J) y₀ m T s δ U₁ r₁ V →
      CannotSaveOver F α₁ α₂ (2 ^ J) y₀ m T s δ U₂ r₂ V →
        OneUpToATurnTwo A B J m (8 + 13 * k) y₀ δ E U₁ U₂ r₁ r₂ := by
  obtain ⟨C₃, K, θ, C₃0, K1, θ0, θ1, hen⟩ := window_energy_over_le a₁ a₂ h₁ h₂
  obtain ⟨C₄, C₄0, hone⟩ := two_pairs_one_two a₁ a₂
  have hC3 : 0 < C₃ + 1 := by linarith only [C₃0]
  refine ⟨C₄ * (C₃ + 1), K, θ, mul_pos C₄0 hC3, K1, θ0, θ1, ?_⟩
  intro J m k l₁ l T T' R R' Nf Nc _ _ F ε err c₁ K₁ Q K₂ T₀ s s₀ E A B t δ U₁ U₂ r₁ r₂ V y₀ W t0
    d0 s00 hs hsT hA hB hV hX hY u₁ u₂ v₁ v₂
  unfold OneUpToATurnTwo
  by_cases hmk : m < 26 * k + 3
  · refine ⟨fun _ ↦ 1, fun R c₀ hc₀ ↦ absurd (mem_win.mp hc₀ 0) fun h ↦ ?_⟩
    have h3 := h.1.trans h.2
    omega
  obtain ⟨n, hn⟩ : ∃ n, n = m - 26 * k - 2 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  obtain ⟨a, ha⟩ : ∃ a : Pt, ∀ μ, a μ = 13 * k + 1 := ⟨fun _ ↦ 13 * k + 1, fun _ ↦ rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = C₃ * (t ^ 2 * (m : ℝ) ^ 4 + δ + err) +
      C₃ * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) := ⟨_, rfl⟩
  have hL0 : 0 < 2 ^ J := Nat.two_pow_pos J
  have hNf := W.inner.grid
  have hinner := W.inner
  rw [← hn] at hinner
  have hhold := W.hold
  rw [← hn] at hhold
  have hm1 : ∀ μ, m + 1 < Nc μ := fun μ ↦ by
    have h3 := W.wide μ
    omega
  have han : ∀ μ, a μ + n ≤ m := fun μ ↦ by
    rw [ha]
    omega
  have hdeep : ∀ μ, 2 ^ J * a μ + T' ≤ T := fun μ ↦ by
    rw [ha]
    exact W.deep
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
  -- the smaller number of cleanness
  have hss : s₀ ≤ s := by
    have h3 : 0 ≤ 1 / ((2 ^ J : ℕ) : ℝ) ^ 2 := by positivity
    have h4 := le_mul_of_one_le_left (add_nonneg s00 h3) K1
    linarith only [hs, h3, h4]
  -- a clean pair that cannot save, in the inner window
  have low : ∀ (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U →
        CannotSaveOver F α₁ α₂ (2 ^ J) y₀ m T s δ U r V →
          LowOver F α₁ α₂ (2 ^ J) (pt y₀ a) n T' s δ e U r V := by
    intro U r u v
    have u' : CleanOn (offOne quatHom) s (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U :=
      fun x μ ν hμν m1 m2 m3 m4 ↦ (u x μ ν hμν m1 m2 m3 m4).trans hss
    refine ⟨cannotSaveOver_inner hL0 hNf hm1 han hn0 hhold u' v,
      cleanOn_mono (inner_box_subset hNf hdeep) u', fun c hc ↦ ?_⟩
    have h3 := hen J Nf Nc F s s₀ ε err t δ R T m k y₀ U r V W.inner.step hNf W.wide W.compares
      W.share0 W.share W.err0 W.edge W.box W.torus t0 d0 s00 hs hV u v
    rw [← he] at h3
    have h4 : a + c ∈ Win (1 + 13 * k) (m - 13 * k) := mem_win.mpr fun μ ↦ by
      have h5 := mem_win.mp hc μ
      have h6 := ha μ
      change 1 + 13 * k ≤ a μ + c μ ∧ a μ + c μ ≤ m - 13 * k
      omega
    rw [pt_pt]
    exact (single_le_sum (f := fun c ↦ siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c))
      (fun c _ ↦ siteEnergy_nonneg a₁.le a₂.le (2 ^ J) U r V _) h4).trans h3
  -- the fields are clean at a quarter of the number of the sites, in the inner box
  have quarter : ∀ U : Link4D Nf → SU2Group,
      CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U →
        CleanOn (offOne quatHom) (T₀ / 4)
          (placeBox (blockBase (2 ^ J) (pt y₀ a)) 0 (T' + 1)) U := by
    intro U u
    have u' : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U :=
      fun x μ ν hμν m1 m2 m3 m4 ↦ (u x μ ν hμν m1 m2 m3 m4).trans (by linarith only [hsT])
    exact cleanOn_mono (inner_box_subset hNf hdeep) u'
  rw [← hℓ] at he hX hY
  have e0 : 0 ≤ e := by
    rw [he, mul_assoc]
    exact add_nonneg (mul_nonneg C₃0.le (add_nonneg (add_nonneg P0 d0) W.err0))
      (mul_nonneg C₃0.le Q0)
  have h5 : e + δ * ℓ ^ 2 ≤ (C₃ + 1) * (t ^ 2 * (m : ℝ) ^ 4 + err + δ * ℓ ^ 2 +
      θ ^ k * ((m : ℝ) ^ 4 * ℓ ^ 4)) := by
    have h6 := mul_le_mul_of_nonneg_left hD C₃0.le
    have h7 := W.err0
    rw [he]
    linarith only [h6, h7, P0, Q0]
  have j1 : (0 : ℝ) < (J : ℝ) + 1 := Nat.cast_add_one_pos J
  have A1 := (closingNumber_parts (l₁ := l₁) a₁ a₂ hinner.gain hinner.third).1
  rw [← hA] at A1
  have A0 : 0 ≤ A := le_trans (by norm_num) A1
  have B1 := (wallFactor_ge a₁ a₂ hinner.gain hinner.third hinner.wall hinner.size).1
  rw [← hB] at B1
  have h5' := mul_le_mul_of_nonneg_left h5 (pow_pos j1 6).le
  have hX' : C₄ * (A ^ 6 * (((J : ℝ) + 1) ^ 6 * (e + δ * ((2 ^ J : ℕ) : ℝ) ^ 2))) ≤ 1 := by
    rw [← hℓ]
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5' (pow_nonneg A0 6)) C₄0.le
    refine h6.trans (le_trans (le_of_eq ?_) hX)
    ring
  have hY' : C₄ * (((J : ℝ) + 1) ^ 6 * (e + δ * ((2 ^ J : ℕ) : ℝ) ^ 2)) ≤ T₀ := by
    rw [← hℓ]
    refine (mul_le_mul_of_nonneg_left h5' C₄0.le).trans (le_trans (le_of_eq ?_) hY)
    ring
  obtain ⟨g, hg⟩ := hone J (2 ^ J) n l₁ l T' R' Nf Nc F c₁ K₁ Q K₂ T₀ s E U₁ U₂ r₁ r₂ V (pt y₀ a) δ
    e A B hinner d0 e0 hA hB hX' hY' (low U₁ r₁ u₁ v₁) (low U₂ r₂ u₂ v₂) (quarter U₁ u₁)
      (quarter U₂ u₂)
  refine ⟨g, fun R c₀ hc₀ ↦ ?_⟩
  have hw := mem_win.mp hc₀
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Pt, ∀ μ, c₁ μ = c₀ μ - (13 * k + 1) :=
    ⟨fun μ ↦ c₀ μ - (13 * k + 1), fun _ ↦ rfl⟩
  have e1 : (pt (pt y₀ a) c₁ : Site4D Nc) = pt y₀ c₀ := by
    rw [pt_pt]
    refine congrArg (pt y₀) (funext fun μ ↦ ?_)
    have h3 := hw μ
    change a μ + c₁ μ = c₀ μ
    rw [ha, hc₁]
    omega
  obtain ⟨s', s'0, s1, s2, s3⟩ := hg R c₁ (mem_win.mpr fun μ ↦ by
    have h3 := hw μ
    rw [hc₁]
    omega)
  rw [e1] at s2 s3
  have hnm : (n : ℝ) ≤ m := by
    have h3 : n ≤ m := by omega
    exact_mod_cast h3
  refine ⟨s', s'0, two_bound_mono A0 (zero_le_one.trans B1) j1.le (Nat.cast_nonneg n) hnm ?_ s1,
    s2, s3⟩
  exact add_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) d0)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (Real.exp_pos _).le)

end Plaquettes

/-! ## Section 2. The field of a step inside a window, at every outside -/

section Statement

/-- **(2) `one_field_two_at_every_outside`.** THE FIELD OF A STEP OVER AN ACTION INSIDE A WINDOW IS
    ONE FIELD, UP TO A TURN, AT EVERY OUTSIDE, EXCEPT WITH A SMALL CHANCE, AT A RATE THAT READS THE
    ROWS ALONE. The coarse field `V` is held, with plaquettes of at most `t` in a window of `m`
    coarse sites a side, and the numbers close as in `two_pairs_one_two_of_plaquettes`. The action
    is continuous and has the slope `H` at the fields that are `t₁`-clean in the box of the window,
    for a `t₁` above `s' > s`. Then there is one open set `Z` of values of the fine links and the
    frames with these two properties. Any two values off `Z` whose fields are `s₀`-clean in the box
    of the window, whatever they are outside it, are one from `8 + 13 k` coarse sites inside the
    wall on, up to a turn of the fine lattice. And at every outside `x₀`, for the weight of the step
    over the action at the coupling `β` times a positive factor `h` that changes by at most `exp b`
    when the inner variables move, the chance of `Z` is at most
    `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4)`, for every natural number `M` above four
    times `saveNumber`. -/
theorem one_field_two_at_every_outside {α₁ α₂ C₁ C₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂)
    (h₁ : 1 / 2 ≤ C₁) (h₂ : 0 ≤ C₂) : ∃ C K θ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ (J m k l₁ l T T' R R' R₁ : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
      [∀ μ, NeZero (Nc μ)] (F : (Link4D Nf → SU2Group) → ℝ)
      (ε err c₁ K₁ Q K₂ T₀ s s₀ s' t₁ H E E' A B t δ β : ℝ) (V : Link4D Nc → SU2Group)
      (y₀ : Site4D Nc),
      StepActionTwo F Nc J m k l₁ l T T' R R' C₁ C₂ ε err c₁ K₁ Q K₂ T₀ s E → 0 < m → 0 ≤ t →
      0 ≤ δ → 0 ≤ s₀ → K * (s₀ + 1 / ((2 ^ J : ℕ) : ℝ) ^ 2) ≤ s → 4 * s₀ ≤ T₀ →
      A = closingNumber α₁ α₂ c₁ K₁ l₁ → B = wallFactor α₁ α₂ c₁ K₁ K₂ T₀ →
      (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
      C * (A ^ 6 * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + err + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
        θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)))) ≤ 1 →
      C * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + err + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
        θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ T₀ →
      Continuous F → SlopeAtClean F t₁ H E' R₁ T → R₁ ≤ 2 ^ J * 2 → 2 ^ J * m + R₁ ≤ T → 0 ≤ H →
      s < s' → 0 ≤ t₁ → 1 ≤ β → β * E' ≤ 1 →
      4 ≤ (t₁ - s') * saveNumber α₁ α₂ H t₁ β m (2 ^ J) →
      ∃ Z : Set (StepCell Nf Nc → SU2Group), IsOpen Z ∧
        (∀ x ∉ Z, ∀ x' ∉ Z,
          CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) (fieldOf x) →
          CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) (fieldOf x') →
            OneUpToATurnTwo A B J m (8 + 13 * k) y₀ δ E (fieldOf x) (fieldOf x') (framesOf x)
              (framesOf x')) ∧
        ∀ (M : ℕ) (b : ℝ) (h : (StepCell Nf Nc → SU2Group) → ℝ) (S : Finset (StepCell Nf Nc))
          (x₀ : StepCell Nf Nc → SU2Group), 4 * saveNumber α₁ α₂ H t₁ β m (2 ^ J) < M →
          innerCells Nf (2 ^ J) y₀ m ⊆ S → Measurable h → (∀ x, 0 < h x) →
          (∀ x x' : StepCell Nf Nc → SU2Group,
            (∀ i, i ∉ innerCells Nf (2 ^ J) y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x) →
          (∫⋯∫⁻_S, Z.indicator (fun x ↦ ENNReal.ofReal (h x * overWeight F α₁ α₂ β (2 ^ J) V x))
              ∂fun _ ↦ probHaar SU2Group) x₀ ≤
            ENNReal.ofReal (Real.exp (2 * b + 12 * (m : ℝ) ^ 4 - β / 2 * δ) *
              (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) *
              (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * overWeight F α₁ α₂ β (2 ^ J) V x))
                ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨C, K, θ, C0, K1, θ0, θ1, hC⟩ := two_pairs_one_two_of_plaquettes a₁ a₂ h₁ h₂
  refine ⟨C, K, θ, C0, K1, θ0, θ1, ?_⟩
  intro J m k l₁ l T T' R R' R₁ Nf Nc _ _ F ε err c₁ K₁ Q K₂ T₀ s s₀ s' t₁ H E E' A B t δ β V y₀ W
    hm0 t0 d0 s00 hs hsT hA hB hV hX hY hFc hF hR₁ hT₁ H0 hss' t₁0 hβ hE' hst
  have s'0 : 0 ≤ s' := by
    have h3 : 0 ≤ 1 / ((2 ^ J : ℕ) : ℝ) ^ 2 := by positivity
    have h4 := mul_nonneg (zero_le_one.trans K1) (add_nonneg s00 h3)
    exact (h4.trans hs).trans hss'.le
  refine ⟨saveOver F α₁ α₂ (2 ^ J) y₀ m T s' δ V, isOpen_saveOver hFc α₁ α₂ (2 ^ J) y₀ m T s' δ V,
    fun x hx x' hx' u u' ↦ ?_, fun M b h S x₀ hM hS hhm h0 hb ↦
      chance_of_saveOver a₁.le a₂.le (Nat.two_pow_pos J) W.inner.grid y₀ hm0 W.wide hFc hF hR₁ hT₁
        H0 t₁0 hβ s'0 hE' hst hM V hhm h0 hb hS subset_rfl x₀⟩
  exact hC J m k l₁ l T T' R R' Nf Nc F ε err c₁ K₁ Q K₂ T₀ s s₀ E A B t δ (fieldOf x) (fieldOf x')
    (framesOf x) (framesOf x') V y₀ W t0 d0 s00 hs hsT hA hB hV hX hY u u'
      (not_not.mp fun h ↦ hx (mem_saveOver W.wide hss' h))
      (not_not.mp fun h ↦ hx' (mem_saveOver W.wide hss' h))

end Statement

end

end Aperanton.AtEveryOutsideTheFieldOfAStepIsOneFieldAtARateThatReadsTheRowsAlone4D
