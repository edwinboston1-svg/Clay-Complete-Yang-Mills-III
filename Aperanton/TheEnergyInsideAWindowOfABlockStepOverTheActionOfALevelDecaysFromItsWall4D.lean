/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D
/-!
# The energy inside a window of a block step over the action of a level decays from its wall

Namespace `Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D`.

## What it binds

A framed block step (root 2964) whose fine field has the action `F` of an earlier level in the place
of Wilson's energy. `Compares F s C₁ C₂ ε err R T` (set 1222tw) says that of two `s`-clean fields
that are equal off a box the first has there an energy of at most `C₁` times its drop of the action,
`ε` times its energy and `C₂` times that of the second in the box with the margin `R`, and `err`.
`siteRest` is the energy of a coarse site without the plaquettes of its block. A pair of field and
frames CANNOT SAVE more than `δ` in a window over `F` (`CannotSaveOver`) if no change inside the
window with an `s`-clean new field lowers the action and the rests of the window by more.

## What it proves

1. `sum_blockPlaq_eq`: THE PLAQUETTES OF THE BLOCKS OF A WINDOW are twice the energy of the box of
   its places.
2. `growth_of_pair`: ONE STEP INWARDS OVER AN ACTION: the energy at a depth of the window is paid by
   the energy of one new pair with a clean field, by the layer of one coarse place outside, by `ε`
   times the energy of the window that is one place larger, by `δ` and `err`.
3. `window_energy_over_le`: THE ENERGY INSIDE A WINDOW: `13 k` places inside its wall it is at most
   `C (t ^ 2 m ^ 4 + δ + err) + C θ ^ k m ^ 4 L ^ 4`, with `C` and `θ < 1` that read only the
   weights of the noise and of the frames and the two constants of the comparison.

## The proof

The old pair is compared with the new pair of set 1222tx, whose field is clean and whose energy is
paid at the wall. The drop of the action is at most the difference of the rests of the two pairs in
the window and `δ`; the comparison turns it into the energy of the old field. The part of the new
field in the margin is the old field, so it is paid by the layer between two depths. Thirteen places
make one step, since the margin takes one place more than in root 2999.

## The row

Root 2999 is this statement for Wilson's energy, where the action is the energy itself. Here the
action is any function of the class that a block step hands to the next one, so the statement holds
at every level with one set of constants.

## The constants at the values the hypotheses force

With the numbers of set 1222tw, `C₁` is `768 C shell δ` for the numbers `C` and `δ` of the linear
forms of the level, which are absolute; `ε` and the variable part of `C₂` are small when the clean
threshold is below a power of the logarithm of the side. `θ` is `1 - 1 / (4 G)` with `G` at most
`(C₁ + C₂) C₃ + C₂ + 1 / 2` and `C₃` the constant of root 2999; so the decay needs a number of
places that is a multiple of the logarithm of the side, and the window has a power of it.

## The controls

For Wilson's energy `Compares` holds with `C₁ = 1`, `C₂ = 1`, `ε = err = 0`, and the statement is
that of root 2999 with thirteen in the place of twelve. The forged claim leaves `δ` out; a pair that
can save the energy of one rough plaquette refutes it.

## The field it works towards

The chance of a rough place at the next level and the exchange of outsides (roots 2982, 3002) in the
second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`sum_axes_eq`; `sum_cells_eq`; `sum_blockPlaq_eq`; `siteRest`; `siteEnergy_eq`; `siteRest_nonneg`;
`siteRest_congr`; `CannotSaveOver`; `cannotSaveOver_mono`; `growth_of_pair`; `sum_shell_eq`;
`window_energy_over_le`.

## The domain of the statements

SU(2) in four dimensions; every side `2 ^ J` with `J` positive; every torus with room for four more
coarse places than the window and for the box of the comparison; every real function `F` of the fine
fields with `Compares`; all frames; every coarse field with plaquettes of at most `t` in the window.
-/

set_option autoImplicit false

namespace Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne cell)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom
  twoSided_quatHom pt shift_pt rel sum_pairs)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase
  coarseOf_pt)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (pt_inj
  blockCorner)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (blockPlaq
  siteNoise frameExcess siteEnergy blockPlaq_pt blockPlaq_congr blockPlaq_nonneg siteNoise_nonneg
  frameExcess_nonneg siteEnergy_congr siteEnergy_nonneg siteEnergy_le places mem_places sum_places
  rel_lt pt_rel)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win Shell mem_shell Room NewPair same_near outer_frame)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (card_win)
open Aperanton.MovingMirror4D (loop loop_swap)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn
  cleanOn_mono)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (cell_eq_loop isLength_offOne)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox
  placeBox_mono boxPlaqs mem_boxPlaqs energyIn energyIn_nonneg energyIn_mono Compares)
open Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D (place_of_mem
  pt_mem_place exists_clean_position_le)

/-! ## Section 1. The plaquettes of the blocks of a window are the energy of a box -/

section Blocks

/-- A sum over ordered pairs of axes of a symmetric function that vanishes on equal axes. -/
theorem sum_axes_eq (g : Fin 4 → Fin 4 → ℝ) (hs : ∀ i κ, g i κ = g κ i) (h0 : ∀ i, g i i = 0) :
    ∑ κ, ∑ i, g κ i = 2 * ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g d.1.1 d.1.2 := by
  have h1 : ∀ i κ, (if i < κ then g i κ else 0) + (if κ < i then g i κ else 0) = g i κ := by
    intro i κ
    rcases lt_trichotomy i κ with h | h | h
    · simp only [h, h.not_gt, ↓reduceIte, add_zero]
    · rw [h, h0]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
    · simp only [h, h.not_gt, ↓reduceIte, zero_add]
  have h2 : ∑ i, ∑ κ, (if κ < i then g i κ else 0) = ∑ i, ∑ κ, if i < κ then g i κ else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun κ _ ↦ by rw [hs κ i]
  have h3 : ∑ i, ∑ κ, (if i < κ then g i κ else 0) =
      ∑ i : Fin 4, ∑ κ ∈ univ.filter (fun κ : Fin 4 ↦ i < κ), g i κ :=
    sum_congr rfl fun i _ ↦ (sum_filter _ _).symm
  have h4 : ∑ κ, ∑ i, g κ i = ∑ κ, ∑ i, (if κ < i then g κ i else 0) +
      ∑ κ, ∑ i, (if i < κ then g κ i else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun κ _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ (h1 κ i).symm
  rw [h4, h2, h3, sum_pairs, two_mul]

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] in
/-- The plaquettes at one site, each plane in both orders. -/
theorem sum_cells_eq (U : Link4D Nf → SU2Group) (x : Site4D Nf) :
    ∑ κ, ∑ i, cell quatHom U x κ i ^ 2 =
      2 * ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ‖dev (plaquetteHolonomy4D U (x, d))‖ ^ 2 := by
  have hl := isLength_offOne twoSided_quatHom
  refine (sum_axes_eq (fun κ i ↦ cell quatHom U x κ i ^ 2) (fun i κ ↦ ?_) fun i ↦ ?_).trans ?_
  · rw [cell_eq_loop, cell_eq_loop, loop_swap, hl.inv]
  · have h1 : loop U x i i = 1 := by
      unfold loop
      group
    rw [cell_eq_loop, h1, hl.one]
    norm_num
  · refine congrArg (2 * ·) (sum_congr rfl fun d _ ↦ ?_)
    rw [cell_eq_loop]
    rfl

/-- **THE PLAQUETTES OF THE BLOCKS OF A WINDOW** are twice the energy of the box of its places. -/
theorem sum_blockPlaq_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {i j : ℕ}
    (hj : ∀ μ, j < Nc μ) (U : Link4D Nf → SU2Group) :
    ∑ c ∈ Win i j, blockPlaq L U (pt y₀ c) =
      2 * energyIn U (blockBase L y₀) (L * i) (L * (j + 1)) := by
  classical
  have h1 : ∑ c ∈ Win i j, blockPlaq L U (pt y₀ c) = ∑ a ∈ places L (Win i j),
      ∑ κ, ∑ i, cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := by
    rw [sum_places hL]
    exact sum_congr rfl fun c hc ↦
      blockPlaq_pt hL hNf y₀ (fun μ ↦ (mem_win.mp hc μ).2.trans_lt (hj μ)) U
  have hP : ∀ a, a ∈ places L (Win i j) ↔ ∀ μ, L * i ≤ a μ ∧ a μ < L * (j + 1) := by
    intro a
    rw [mem_places hL, mem_win]
    refine forall_congr' fun μ ↦ and_congr ?_ ?_
    · rw [Nat.le_div_iff_mul_le hL, Nat.mul_comm]
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hL, Nat.mul_comm]
  have hN : ∀ a ∈ places L (Win i j), ∀ μ, a μ < Nf μ := fun a ha μ ↦ by
    rw [hNf μ]
    exact ((hP a).mp ha μ).2.trans_le (Nat.mul_le_mul_left L (hj μ))
  rw [h1, sum_congr rfl fun a _ ↦ sum_cells_eq U (pt (blockBase L y₀) a), ← mul_sum]
  refine congrArg (2 * ·) ?_
  unfold energyIn
  rw [← sum_product']
  refine sum_nbij (fun q ↦ (pt (blockBase L y₀) q.1, q.2)) (fun q hq ↦ ?_) (fun q hq q' hq' h ↦ ?_)
    (fun P hP' ↦ ?_) fun q _ ↦ rfl
  · exact mem_boxPlaqs.mpr (pt_mem_place ((hP q.1).mp (mem_product.mp hq).1))
  · have h2 := hN q.1 (mem_product.mp hq).1
    have h3 := hN q'.1 (mem_product.mp hq').1
    have h5 := Prod.mk.inj h
    exact Prod.ext (pt_inj h2 h3 h5.1) h5.2
  · obtain ⟨a, ha, h2⟩ := place_of_mem (mem_boxPlaqs.mp hP')
    exact ⟨(a, P.2), mem_coe.mpr (mem_product.mpr ⟨(hP a).mpr ha, mem_univ _⟩),
      Prod.ext h2.symm rfl⟩

end Blocks

/-! ## Section 2. The rest of the energy, and pairs that cannot save over an action -/

section Rest

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L : ℕ}

/-- **THE REST OF THE ENERGY OF A COARSE SITE**: the noise of its links and the energy of its frames
    above the least one. -/
def siteRest (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y : Site4D Nc) : ℝ :=
  α₁ * siteNoise L U r V y + α₂ * (frameExcess L U r y / (L : ℝ) ^ 2)

theorem siteEnergy_eq (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    siteEnergy α₁ α₂ L U r V y = blockPlaq L U y + siteRest α₁ α₂ L U r V y := by
  unfold siteEnergy siteRest
  rw [add_assoc]

theorem siteRest_nonneg {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (L : ℕ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group)
    (y : Site4D Nc) : 0 ≤ siteRest α₁ α₂ L U r V y :=
  add_nonneg (mul_nonneg h₁ (siteNoise_nonneg L U r V y))
    (mul_nonneg h₂ (div_nonneg (frameExcess_nonneg L U r y) (sq_nonneg _)))

theorem siteRest_congr [∀ μ, NeZero (Nc μ)] (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (α₁ α₂ : ℝ)
    {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
    (V : Link4D Nc → SU2Group) {y : Site4D Nc}
    (hU : ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) (hr : ∀ z, r' (y, z) = r (y, z))
    (hr' : ∀ ν z, r' (shiftSite4D y ν, z) = r (shiftSite4D y ν, z)) :
    siteRest α₁ α₂ L U' r' V y = siteRest α₁ α₂ L U r V y := by
  have h1 := siteEnergy_congr hL hNf α₁ α₂ V hU hr hr'
  rw [siteEnergy_eq, siteEnergy_eq, blockPlaq_congr hL hNf hU] at h1
  exact add_left_cancel h1

/-- **A PAIR THAT CANNOT SAVE OVER AN ACTION.** No change of the fine field and of the frames inside
    the window of the coarse places from `1` to `m`, with a new field that is `s`-clean in the box
    of the window, lowers the action and the rest of the energy of the window by more than `δ`. -/
def CannotSaveOver (F : (Link4D Nf → SU2Group) → ℝ) (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m T : ℕ)
    (s δ : ℝ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) : Prop :=
  ∀ (U' : Link4D Nf → SU2Group) (r' : Site4D Nc × Site4D Nf → SU2Group),
    (∀ z μ, (∀ c ∈ Win 2 (m - 1), (coarseOf L z : Site4D Nc) ≠ pt y₀ c) →
      U' (z, μ) = U (z, μ)) →
    (∀ y, (∀ c ∈ Win 2 (m - 1), y ≠ pt y₀ c) → ∀ z, r' (y, z) = r (y, z)) →
    CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U' →
    F U + ∑ c ∈ Win 1 m, siteRest α₁ α₂ L U r V (pt y₀ c) ≤
      F U' + ∑ c ∈ Win 1 m, siteRest α₁ α₂ L U' r' V (pt y₀ c) + δ

/-- What cannot save more than `δ` cannot save more than a larger number. -/
theorem cannotSaveOver_mono {F : (Link4D Nf → SU2Group) → ℝ} {α₁ α₂ : ℝ} {y₀ : Site4D Nc}
    {m T : ℕ} {s δ δ' : ℝ} {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group}
    {V : Link4D Nc → SU2Group} (h : CannotSaveOver F α₁ α₂ L y₀ m T s δ U r V) (hδ : δ ≤ δ') :
    CannotSaveOver F α₁ α₂ L y₀ m T s δ' U r V := by
  intro U' r' h1 h2 h3
  have h4 := h U' r' h1 h2 h3
  linarith only [h4, hδ]

end Rest

/-! ## Section 3. One step inwards -/

section Growth

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **ONE STEP INWARDS OVER AN ACTION.** Of a pair that saves at most `δ` over an action that
    compares clean fields, the energy at the depth `p` is paid by that of one new pair with a clean
    field, by the layer of one coarse place outside, by a small part of the energy of the window
    that is one place larger, by `δ` and by the error of the comparison. -/
theorem growth_of_pair {F : (Link4D Nf → SU2Group) → ℝ} {α₁ α₂ C₁ C₂ ε err s δ Q : ℝ}
    (ha₁ : 0 ≤ α₁) (ha₂ : 0 ≤ α₂) (h₁ : 1 / 2 ≤ C₁) (h₂ : 0 ≤ C₂) (hε : 0 ≤ ε) {R T m p : ℕ}
    (hF : Compares F s C₁ C₂ ε err R T) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (y₀ : Site4D Nc) (hm : ∀ μ, m + 4 ≤ Nc μ) (hp : 1 ≤ p) (hpm : 2 * p + 14 ≤ m) (hRL : R ≤ L)
    (hT : L * (m + 2) ≤ T) {U U' : Link4D Nf → SU2Group}
    {r r' : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}
    (hU : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U)
    (hsave : CannotSaveOver F α₁ α₂ L y₀ m T s δ U r V) {w : Fin 4 → ℕ}
    {W : Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D.Field4}
    (hP : NewPair L (p + 7) (m - p - 6) U r V y₀ w W U' r')
    (hU' : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U')
    (hQ : ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ L U' r' V (pt y₀ c) ≤ Q) :
    1 / 2 * ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ (C₁ + C₂) * Q +
      C₂ * (∑ c ∈ Win p (m - p + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) -
        ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ L U r V (pt y₀ c)) +
      ε * ∑ c ∈ Win p (m - p + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) + C₁ * δ + err := by
  classical
  have hR : Room L Nf Nc (p + 7) (m - p - 6) := ⟨hL, hNf, by omega, by omega, fun μ ↦ by
    have h1 := hm μ
    omega⟩
  -- the change lies in the blocks near the middle
  have hch : ∀ (a : Fin 4 → ℕ), (∀ μ, a μ < Nf μ) → ∀ μ, U' (pt (blockBase L y₀) a, μ) ≠
      U (pt (blockBase L y₀) a, μ) → ∀ i, p + 5 ≤ a i / L ∧ a i / L ≤ m - p - 4 := by
    intro a ha μ hne i
    by_contra h
    refine hne (hP.same a ha ⟨i, ?_⟩ μ)
    omega
  -- the pair saves at most `δ`
  have h1 := hsave U' r' (fun z μ hz ↦ by
    obtain ⟨a, ha, rfl⟩ : ∃ a, (∀ μ, a μ < Nf μ) ∧ z = pt (blockBase L y₀) a :=
      ⟨rel (blockBase L y₀) z, rel_lt _ z, (pt_rel _ z).symm⟩
    by_contra hne
    refine hz (fun i ↦ a i / L) (mem_win.mpr fun i ↦ ?_)
      (funext fun i ↦ coarseOf_pt hL hNf y₀ a i)
    have h4 := hch a ha μ hne i
    change 2 ≤ a i / L ∧ a i / L ≤ m - 1
    omega) (fun y hy z ↦ hP.outer y (fun c hc h ↦ hy c (mem_win.mpr fun i ↦ by
      have h3 := mem_win.mp hc i
      omega) h) z) hU'
  -- the places of the three windows
  have hsub : Win (1 + p) (m - p) ⊆ Win 1 m := fun c hc ↦ mem_win.mpr fun i ↦ by
    have h3 := mem_win.mp hc i
    omega
  have hsub' : Win (1 + p) (m - p) ⊆ Win p (m - p + 1) := fun c hc ↦ mem_win.mpr fun i ↦ by
    have h3 := mem_win.mp hc i
    omega
  have hfar : ∀ c, c ∉ Win (1 + p) (m - p) → ∀ d : Fin 4 → ℕ, (∀ i, c i ≤ d i ∧ d i ≤ c i + 1) →
      d ∉ Win (p + 7 - 3) (m - p - 6 + 3) := fun c hc d hd h ↦ hc (mem_win.mpr fun i ↦ by
    have h8 := mem_win.mp h i
    have h9 := hd i
    omega)
  have hcN : ∀ c ∈ Win 1 m, ∀ μ, c μ < Nc μ := fun c hc μ ↦ by
    have h8 := mem_win.mp hc μ
    have h9 := hm μ
    omega
  have hBW : ∀ c ∈ Win p (m - p + 1), c ∈ Win 1 m := fun c hc ↦ mem_win.mpr fun i ↦ by
    have h3 := mem_win.mp hc i
    omega
  have hself : ∀ (c : Fin 4 → ℕ) i, c i ≤ c i ∧ c i ≤ c i + 1 := fun c i ↦ ⟨le_rfl, Nat.le_succ _⟩
  -- away from the depth `p` the rests are the old ones
  have h2 : ∑ c ∈ Win 1 m \ Win (1 + p) (m - p), siteRest α₁ α₂ L U' r' V (pt y₀ c) =
      ∑ c ∈ Win 1 m \ Win (1 + p) (m - p), siteRest α₁ α₂ L U r V (pt y₀ c) := by
    refine sum_congr rfl fun c hc ↦ ?_
    obtain ⟨h4, h5⟩ := mem_sdiff.mp hc
    have hcI := hfar c h5 c (hself c)
    have hstep : ∀ ν i, c i ≤ Function.update c ν (c ν + 1) i ∧
        Function.update c ν (c ν + 1) i ≤ c i + 1 := fun ν i ↦ by
      by_cases hi : i = ν
      · subst hi
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hi]
        omega
    refine siteRest_congr hL hNf α₁ α₂ V
      (fun z μ hz ↦ same_near hR hP (hcN c h4) hcI z μ hz)
      (fun z ↦ outer_frame hR hP (hcN c h4) hcI z) fun ν z ↦ ?_
    rw [shift_pt]
    exact outer_frame hR hP (fun μ ↦ by
      have h8 := hstep ν μ
      have h9 := mem_win.mp h4 μ
      have h10 := hm μ
      omega) (hfar c h5 _ (hstep ν)) z
  have h3 : ∑ c ∈ Win p (m - p + 1) \ Win (1 + p) (m - p), blockPlaq L U' (pt y₀ c) =
      ∑ c ∈ Win p (m - p + 1) \ Win (1 + p) (m - p), blockPlaq L U (pt y₀ c) := by
    refine sum_congr rfl fun c hc ↦ ?_
    obtain ⟨h4, h5⟩ := mem_sdiff.mp hc
    exact blockPlaq_congr hL hNf fun z μ hz ↦
      same_near hR hP (hcN c (hBW c h4)) (hfar c h5 c (hself c)) z μ hz
  -- the comparison of the two fields in the box of the depth `p`
  have q1 : L * (m - p + 1) + L ≤ L * (m + 2) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left L (by omega)
  have q2 : L ≤ L * (1 + p) := Nat.le_mul_of_pos_right L (by omega)
  have q3 : L * p + L = L * (1 + p) := by
    rw [Nat.add_comm 1 p, Nat.mul_succ]
  have q4 : L * (m - p + 1 + 1) = L * (m - p + 1) + L := Nat.mul_succ _ _
  have h4 := hF (blockBase L y₀) (L * (1 + p)) (L * (m - p + 1)) U U' (hRL.trans q2) (by omega) hU
    hU' (fun z ν hne ↦ by
      obtain ⟨a, ha, rfl⟩ : ∃ a, (∀ μ, a μ < Nf μ) ∧ z = pt (blockBase L y₀) a :=
        ⟨rel (blockBase L y₀) z, rel_lt _ z, (pt_rel _ z).symm⟩
      refine pt_mem_place fun κ ↦ ?_
      have h5 := hch a ha ν hne κ
      have h6 : 1 + p ≤ a κ / L := by omega
      have h7 : a κ / L < m - p + 1 := by omega
      rw [Nat.le_div_iff_mul_le hL, Nat.mul_comm] at h6
      rw [Nat.div_lt_iff_lt_mul hL, Nat.mul_comm] at h7
      exact ⟨h6, h7⟩)
  have e1 := sum_blockPlaq_eq hL hNf y₀ (i := 1 + p) (j := m - p) (fun μ ↦ by
    have h9 := hm μ
    omega) U
  have e2 := sum_blockPlaq_eq hL hNf y₀ (i := p) (j := m - p + 1) (fun μ ↦ by
    have h9 := hm μ
    omega) U
  have e3 := sum_blockPlaq_eq hL hNf y₀ (i := p) (j := m - p + 1) (fun μ ↦ by
    have h9 := hm μ
    omega) U'
  have g1 := energyIn_mono U (blockBase L y₀) (lo := L * (1 + p) - R) (hi := L * (m - p + 1) + R)
    (lo' := L * p) (hi' := L * (m - p + 1 + 1)) (by omega) (by omega)
  have g2 := energyIn_mono U' (blockBase L y₀) (lo := L * (1 + p) - R) (hi := L * (m - p + 1) + R)
    (lo' := L * p) (hi' := L * (m - p + 1 + 1)) (by omega) (by omega)
  -- the sums over the windows
  rw [← sum_sdiff hsub, ← sum_sdiff hsub (f := fun c ↦ siteRest α₁ α₂ L U' r' V (pt y₀ c)), h2]
    at h1
  have s0 : ∀ (X : Link4D Nf → SU2Group) (x : Site4D Nc × Site4D Nf → SU2Group) c,
      0 ≤ siteRest α₁ α₂ L X x V (pt y₀ c) := fun X x c ↦ siteRest_nonneg ha₁ ha₂ L X x V _
  have t1 : ∀ (X : Link4D Nf → SU2Group) (x : Site4D Nc × Site4D Nf → SU2Group)
      (S : Finset (Fin 4 → ℕ)), ∑ c ∈ S, siteEnergy α₁ α₂ L X x V (pt y₀ c) =
        ∑ c ∈ S, blockPlaq L X (pt y₀ c) + ∑ c ∈ S, siteRest α₁ α₂ L X x V (pt y₀ c) := by
    intro X x S
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ ↦ siteEnergy_eq α₁ α₂ L X x V _
  have t2 : ∑ c ∈ Win p (m - p + 1), blockPlaq L U' (pt y₀ c) =
      ∑ c ∈ Win p (m - p + 1), blockPlaq L U (pt y₀ c) -
        ∑ c ∈ Win (1 + p) (m - p), blockPlaq L U (pt y₀ c) +
          ∑ c ∈ Win (1 + p) (m - p), blockPlaq L U' (pt y₀ c) := by
    rw [← sum_sdiff hsub', ← sum_sdiff hsub' (f := fun c ↦ blockPlaq L U (pt y₀ c)), h3,
      add_sub_cancel_right]
  have t3 : ∑ c ∈ Win (1 + p) (m - p), siteRest α₁ α₂ L U r V (pt y₀ c) ≤
      ∑ c ∈ Win p (m - p + 1), siteRest α₁ α₂ L U r V (pt y₀ c) :=
    sum_le_sum_of_subset_of_nonneg hsub' fun c _ _ ↦ s0 U r c
  have p1 : 0 ≤ ∑ c ∈ Win (1 + p) (m - p), blockPlaq L U' (pt y₀ c) :=
    sum_nonneg fun c _ ↦ blockPlaq_nonneg L U' _
  have p2 : 0 ≤ ∑ c ∈ Win (1 + p) (m - p), siteRest α₁ α₂ L U' r' V (pt y₀ c) :=
    sum_nonneg fun c _ ↦ s0 U' r' c
  have p3 : 0 ≤ ∑ c ∈ Win (1 + p) (m - p), siteRest α₁ α₂ L U r V (pt y₀ c) :=
    sum_nonneg fun c _ ↦ s0 U r c
  have p4 : 0 ≤ ∑ c ∈ Win p (m - p + 1), blockPlaq L U (pt y₀ c) :=
    sum_nonneg fun c _ ↦ blockPlaq_nonneg L U _
  have p5 : ∑ c ∈ Win (1 + p) (m - p), blockPlaq L U (pt y₀ c) ≤
      ∑ c ∈ Win p (m - p + 1), blockPlaq L U (pt y₀ c) :=
    sum_le_sum_of_subset_of_nonneg hsub' fun c _ _ ↦ blockPlaq_nonneg L U _
  rw [t1] at hQ
  rw [t1, t1]
  rw [t2] at e3
  obtain ⟨pA, hpA⟩ : ∃ x, x = ∑ c ∈ Win (1 + p) (m - p), blockPlaq L U (pt y₀ c) := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ x, x = ∑ c ∈ Win p (m - p + 1), blockPlaq L U (pt y₀ c) := ⟨_, rfl⟩
  obtain ⟨pA', hpA'⟩ : ∃ x, x = ∑ c ∈ Win (1 + p) (m - p), blockPlaq L U' (pt y₀ c) := ⟨_, rfl⟩
  obtain ⟨sA, hsA⟩ : ∃ x, x = ∑ c ∈ Win (1 + p) (m - p), siteRest α₁ α₂ L U r V (pt y₀ c) :=
    ⟨_, rfl⟩
  obtain ⟨sB, hsB⟩ : ∃ x, x = ∑ c ∈ Win p (m - p + 1), siteRest α₁ α₂ L U r V (pt y₀ c) :=
    ⟨_, rfl⟩
  obtain ⟨sA', hsA'⟩ : ∃ x, x = ∑ c ∈ Win (1 + p) (m - p), siteRest α₁ α₂ L U' r' V (pt y₀ c) :=
    ⟨_, rfl⟩
  rw [← hsA, ← hsA'] at h1
  rw [← hpA'] at p1 hQ
  rw [← hpB, ← hpA, ← hpA'] at e3
  rw [← hsA'] at p2 hQ
  rw [← hsA] at p3 t3 ⊢
  rw [← hsB] at t3 ⊢
  rw [← hpA] at e1 p5 ⊢
  rw [← hpB] at e2 p4 p5 ⊢
  have hC0 : 0 ≤ C₁ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans h₁
  have k1 : F U - F U' ≤ sA' - sA + δ := by linarith only [h1]
  have k2 := mul_le_mul_of_nonneg_left k1 hC0
  have k3 := mul_le_mul_of_nonneg_left g1 hε
  have k4 := mul_le_mul_of_nonneg_left g2 h₂
  have k5 := mul_le_mul_of_nonneg_left hQ (add_nonneg hC0 h₂)
  have k6 := mul_nonneg (sub_nonneg.mpr h₁) p3
  have k7 := mul_nonneg hC0 p1
  have k8 := mul_nonneg h₂ p2
  have k9 := mul_nonneg h₂ p1
  have m1 := mul_nonneg h₂ (sub_nonneg.mpr p5)
  have m2 := mul_nonneg h₂ (sub_nonneg.mpr t3)
  have m3 := mul_nonneg hε p4
  have m4 := mul_nonneg hε (p3.trans t3)
  have n1 : energyIn U (blockBase L y₀) (L * (1 + p)) (L * (m - p + 1)) = pA / 2 := by
    linarith only [e1]
  have n2 : energyIn U (blockBase L y₀) (L * p) (L * (m - p + 1 + 1)) = pB / 2 := by
    linarith only [e2]
  have n3 : energyIn U' (blockBase L y₀) (L * p) (L * (m - p + 1 + 1)) = (pB - pA + pA') / 2 := by
    linarith only [e3]
  rw [n1] at h4
  rw [n2] at k3
  rw [n3] at k4
  linarith only [h4, k2, k3, k4, k5, k6, k7, k8, k9, m1, m2, m3, m4]

end Growth

/-! ## Section 4. The energy inside a window -/

section Window

/-- The shell round the middle is the part of the window between two depths. -/
theorem sum_shell_eq (e : (Fin 4 → ℕ) → ℝ) {m p : ℕ} (hp : 2 * p + 14 ≤ m) :
    ∑ c ∈ Shell (p + 7) (m - p - 6) 6 5, e c = ∑ c ∈ Win (1 + p) (m - p), e c -
      ∑ c ∈ Win (1 + (p + 12)) (m - (p + 12)), e c := by
  have hin : Win (1 + (p + 12)) (m - (p + 12)) ⊆ Win (1 + p) (m - p) := fun c hc ↦
    mem_win.mpr fun i ↦ by
      have h3 := mem_win.mp hc i
      omega
  rw [← sum_sdiff hin, add_sub_cancel_right]
  refine sum_congr (Finset.ext fun c ↦ ?_) fun _ _ ↦ rfl
  rw [mem_shell, mem_sdiff, mem_win, mem_win]
  constructor
  · rintro ⟨h6, i, h8⟩
    refine ⟨fun μ ↦ ?_, fun h9 ↦ ?_⟩
    · have h10 := h6 μ
      omega
    · have h10 := h9 i
      omega
  · rintro ⟨h6, h8⟩
    push Not at h8
    obtain ⟨i, h9⟩ := h8
    refine ⟨fun μ ↦ ?_, i, ?_⟩
    · have h10 := h6 μ
      omega
    · by_cases h10 : 1 + (p + 12) ≤ c i
      · have h11 := h9 h10
        omega
      · omega

/-- **THE ENERGY INSIDE A WINDOW OF A PAIR THAT CANNOT SAVE OVER THE ACTION OF A LEVEL.** For all
    positive weights of the noise and of the frames and the two constants of a comparison there are
    numbers `C`, `K` and `θ < 1` with this property, for every side `2 ^ J` of the blocks, every
    torus, every action that compares fields which are `s`-clean, every window of `m` coarse places
    a side and every coarse field with plaquettes of size at most `t` in the window: if the fine
    field is clean with a `K`-th part of `s` and no change with an `s`-clean field lowers the action
    and the rest of the energy by more than `δ`, then `13 k` places inside the wall of the window
    the energy is at most `C (t ^ 2 m ^ 4 + δ + err)` and `C θ ^ k m ^ 4` times the fourth power of
    the side. -/
theorem window_energy_over_le {α₁ α₂ C₁ C₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) (h₁ : 1 / 2 ≤ C₁)
    (h₂ : 0 ≤ C₂) : ∃ C K θ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ (J : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (F : (Link4D Nf → SU2Group) → ℝ) (s s₀ ε err t δ : ℝ) (R T m k : ℕ) (y₀ : Site4D Nc)
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group), 0 < J → (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) →
      Compares F s C₁ C₂ ε err R T → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ err → R ≤ 2 ^ J →
      2 ^ J * (m + 2) ≤ T → (∀ μ, T + 1 < Nf μ) → 0 ≤ t → 0 ≤ δ → 0 ≤ s₀ →
      K * (s₀ + 1 / ((2 ^ J : ℕ) : ℝ) ^ 2) ≤ s →
      (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
      CleanOn (offOne quatHom) s₀ (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U →
      CannotSaveOver F α₁ α₂ (2 ^ J) y₀ m T s δ U r V →
      ∑ c ∈ Win (1 + 13 * k) (m - 13 * k), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) ≤
        C * (t ^ 2 * (m : ℝ) ^ 4 + δ + err) +
          C * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) := by
  obtain ⟨C₃, K, hC3, hK1, hpair⟩ := exists_clean_position_le ha₁ ha₂
  have hC30 : 0 ≤ C₃ := zero_le_one.trans hC3
  have hC10 : 0 < C₁ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le h₁
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (C₁ + C₂) * C₃ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (add_nonneg hC10.le h₂) hC30
  obtain ⟨G, hG⟩ : ∃ G, G = Y + C₂ + 1 / 2 := ⟨_, rfl⟩
  have hG2 : 1 / 2 ≤ G := by linarith only [hG, hY0, h₂]
  have hG0 : 0 < G := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hG2
  obtain ⟨g, hg⟩ : ∃ g, g = G⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact inv_pos.mpr hG0
  have hGg : G * g = 1 := by
    rw [hg]
    exact mul_inv_cancel₀ hG0.ne'
  have hg2 : g ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hG2 hg0.le
    linarith only [h, hGg]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 64 + 8 * α₁ + 1296 * α₂ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  refine ⟨4 * Y + 4 * C₁ + 4 + B, K, 1 - g / 4, by positivity, hK1, by linarith only [hg2],
    by linarith only [hg0], ?_⟩
  intro J Nf Nc _ _ F s s₀ ε err t δ R T m k y₀ U r V hJ hNf hm hF hε hε4 herr hRL hT hTN ht0 hδ
    hs₀ hKs ht hU hsave
  have hL : 0 < 2 ^ J := by positivity
  have hq0 : 0 ≤ 1 / ((2 ^ J : ℕ) : ℝ) ^ 2 := by positivity
  have hss : s₀ ≤ s := by
    have h := mul_le_mul_of_nonneg_right hK1 (add_nonneg hs₀ hq0)
    linarith only [h, hKs, hq0]
  have hUs : CleanOn (offOne quatHom) s (placeBox (blockBase (2 ^ J) y₀) 0 (T + 1)) U :=
    fun x μ ν q1 q2 q3 q4 q5 ↦ (hU x μ ν q1 q2 q3 q4 q5).trans hss
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℝ, ∀ i j, S i j =
      ∑ c ∈ Win i j, siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) := ⟨_, fun _ _ ↦ rfl⟩
  have hS0 : ∀ i j, 0 ≤ S i j := fun i j ↦ by
    rw [hS]
    exact sum_nonneg fun c _ ↦ siteEnergy_nonneg ha₁.le ha₂.le _ U r V _
  have hSm : ∀ i j i' j', i' ≤ i → j ≤ j' → S i j ≤ S i' j' := fun i j i' j' h h' ↦ by
    rw [hS, hS]
    refine sum_le_sum_of_subset_of_nonneg (fun c hc ↦ mem_win.mpr fun μ ↦ ?_) fun c _ _ ↦
      siteEnergy_nonneg ha₁.le ha₂.le _ U r V _
    have h3 := mem_win.mp hc μ
    omega
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = t ^ 2 * (m : ℝ) ^ 4 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  obtain ⟨D, hD⟩ : ∃ D, D = Y * X + C₁ * δ + err := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact add_nonneg (add_nonneg (mul_nonneg hY0 hX0) (mul_nonneg hC10.le hδ)) herr
  have hstep : ∀ q, S (1 + (q + 13)) (m - (q + 13)) ≤ (1 - g / 4) * S (1 + q) (m - q) + g * D := by
    intro q
    by_cases hq : 2 * (q + 1) + 14 ≤ m
    · obtain ⟨p, hp⟩ : ∃ p, p = q + 1 := ⟨_, rfl⟩
      rw [← hp] at hq
      have hR : Room (2 ^ J) Nf Nc (p + 7) (m - p - 6) := ⟨hL, hNf, by omega, by omega, fun μ ↦ by
        have h1 := hm μ
        omega⟩
      have r1 : 0 + 2 * 2 ^ J ≤ 2 ^ J * (p + 7) := by
        rw [zero_add, Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      have r2 : 2 ^ J * (m - p - 6) + 3 * 2 ^ J + 2 ≤ T + 1 := by
        have r3 : 2 ^ J * (m - p - 6) + 3 * 2 ^ J + 2 ^ J = 2 ^ J * (m - p - 6 + 4) := by ring
        have r4 : 2 ^ J * (m - p - 6 + 4) ≤ 2 ^ J * (m + 2) := Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨w, W, U', r', hP, hU', hE⟩ := hpair J (p + 7) (m - p - 6) Nf Nc U r V y₀ t s₀ 0
        (T + 1) hJ hR (fun d hd κ i ↦ ht d (mem_win.mpr fun μ ↦ by
          have h2 := mem_win.mp hd μ
          omega) κ i) ht0 hs₀ r1 r2 hTN hU
      have w1 : p + 7 - 6 = 1 + p := by omega
      have w2 : m - p - 6 + 6 = m - p := by omega
      rw [w1, w2, sum_shell_eq _ hq, ← hS, ← hS] at hE
      have h6 : t ^ 2 * ((m - p - 6 - (p + 7) : ℕ) : ℝ) ^ 4 ≤ X := by
        rw [hX]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4) (sq_nonneg t)
        exact Nat.cast_le.mpr (by omega)
      have hQ : ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ (2 ^ J) U' r' V (pt y₀ c) ≤
          C₃ * (S (1 + p) (m - p) - S (1 + (p + 12)) (m - (p + 12)) + X) :=
        hE.trans (mul_le_mul_of_nonneg_left (by linarith only [h6]) hC30)
      have h7 := growth_of_pair ha₁.le ha₂.le h₁ h₂ hε hF hL hNf y₀ hm (by omega) hq hRL hT hUs
        hsave hP (fun x μ ν q1 q2 q3 q4 q5 ↦ (hU' x μ ν q1 q2 q3 q4 q5).trans hKs) hQ
      rw [← hS, ← hS] at h7
      have w3 : S p (m - p + 1) = S (1 + q) (m - q) := by
        have w5 : p = 1 + q := by omega
        have w6 : m - p + 1 = m - q := by omega
        rw [w6, w5]
      have w4 : S (1 + (p + 12)) (m - (p + 12)) = S (1 + (q + 13)) (m - (q + 13)) := by
        have w5 : p + 12 = q + 13 := by omega
        rw [w5]
      rw [w3, w4] at h7
      have v1 : S (1 + (q + 13)) (m - (q + 13)) ≤ S (1 + p) (m - p) :=
        hSm _ _ _ _ (by omega) (by omega)
      have v2 : S (1 + p) (m - p) ≤ S (1 + q) (m - q) := hSm _ _ _ _ (by omega) (by omega)
      have v3 := hS0 (1 + q) (m - q)
      obtain ⟨a, ha⟩ : ∃ a, a = S (1 + q) (m - q) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = S (1 + p) (m - p) := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, c = S (1 + (q + 13)) (m - (q + 13)) := ⟨_, rfl⟩
      rw [← ha] at h7 v2 v3 ⊢
      rw [← hb] at h7 v1 v2
      rw [← hc] at h7 v1 ⊢
      have u1 := mul_le_mul_of_nonneg_left v2 hY0
      have u2 := mul_le_mul_of_nonneg_left v1 h₂
      have u3 := mul_le_mul_of_nonneg_right hε4 v3
      have u4 : (C₁ + C₂) * (C₃ * (b - c + X)) = Y * b - Y * c + Y * X := by
        rw [hY]
        ring
      rw [u4] at h7
      have u5 : G * c ≤ (G - 1 / 4) * a + D := by
        rw [hG, hD]
        linarith only [h7, u1, u2, u3, v1]
      have u6 := mul_le_mul_of_nonneg_left u5 hg0.le
      have u7 : g * (G * c) = c := by linear_combination c * hGg
      have u8 : g * ((G - 1 / 4) * a + D) = (1 - g / 4) * a + g * D := by
        linear_combination a * hGg
      rwa [u7, u8] at u6
    · have h1 : Win (1 + (q + 13)) (m - (q + 13)) = ∅ := by
        refine eq_empty_of_forall_notMem fun c hc ↦ ?_
        have h2 := mem_win.mp hc 0
        omega
      have h2 : S (1 + (q + 13)) (m - (q + 13)) = 0 := by rw [hS, h1, sum_empty]
      rw [h2]
      exact add_nonneg (mul_nonneg (by linarith only [hg2]) (hS0 _ _)) (mul_nonneg hg0.le hD0)
  have hθ0 : 0 ≤ 1 - g / 4 := by linarith only [hg2]
  have hiter : ∀ k, S (1 + 13 * k) (m - 13 * k) ≤ (1 - g / 4) ^ k * S (1 + 0) (m - 0) + 4 * D := by
    intro k
    induction k with
    | zero =>
      rw [Nat.mul_zero, pow_zero, one_mul]
      linarith only [hD0]
    | succ k ih =>
      have h1 := hstep (13 * k)
      have h2 := mul_le_mul_of_nonneg_left ih hθ0
      have e1 : (1 - g / 4) * ((1 - g / 4) ^ k * S (1 + 0) (m - 0) + 4 * D) + g * D =
          (1 - g / 4) ^ (k + 1) * S (1 + 0) (m - 0) + 4 * D := by ring
      rw [Nat.mul_succ]
      linarith only [h1, h2, e1]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    positivity
  have h0 : S (1 + 0) (m - 0) ≤ B * Z := by
    rw [hS]
    have h1 : ∀ c ∈ Win (1 + 0) (m - 0), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) ≤
        B * ((2 ^ J : ℕ) : ℝ) ^ 4 := fun c hc ↦ by
      rw [hB]
      refine siteEnergy_le hL hNf y₀ (fun μ ↦ ?_) (fun μ ↦ ?_) ha₁.le ha₂.le U r V
      · have h2 := mem_win.mp hc μ
        omega
      · have h2 := mem_win.mp hc μ
        have h3 := hm μ
        omega
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    have h2 : m - 0 + 1 - (1 + 0) = m := by omega
    rw [sum_const, card_win, h2, nsmul_eq_mul, Nat.cast_pow, hZ]
    ring
  have h3 := hiter k
  rw [← hS, ← hX, ← hZ]
  refine h3.trans ?_
  have hp0 : 0 ≤ (1 - g / 4) ^ k := pow_nonneg hθ0 k
  have h4 := mul_le_mul_of_nonneg_left h0 hp0
  have h5 : 0 ≤ (1 - g / 4) ^ k * Z := mul_nonneg hp0 hZ0
  have f1 := mul_nonneg hY0 hδ
  have f2 := mul_nonneg hY0 herr
  have f3 := mul_nonneg hC10.le hX0
  have f4 := mul_nonneg hC10.le herr
  have f5 := mul_nonneg hB0 hX0
  have f6 := mul_nonneg hB0 hδ
  have f7 := mul_nonneg hB0 herr
  have f8 := mul_nonneg hY0 h5
  have f9 := mul_nonneg hC10.le h5
  rw [hD]
  linarith only [h4, h5, f1, f2, f3, f4, f5, f6, f7, f8, f9, hX0, hδ, herr]

end Window

end

end Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
