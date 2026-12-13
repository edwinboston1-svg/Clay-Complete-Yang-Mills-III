/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFluxSlab4D
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.SwapDefectEverySide

/-!
# The exchange law of every flux sector in the time, and the neutral defect of a slab at every
  later time (`Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D`)

Serves `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
section 9AG (staked at `d76dbec28c` before this file existed), nodes STX1 to STX5.

`W = 0`: the logarithm of a power sum of non-negative numbers is convex in the power (the
kernel's `SwapDefectEverySide.powerSum_exchange`), read on a block of the transfer matrix.

## What this file holds

EVERY GROUP; ONE COUPLING; A SLAB. For the whole partition function the kernel holds the three
time laws of `SwapDefectEverySide.axis_ineqs` and, from them,
`BalabanSeamCancellation4D.exactAxis0Defect_antitone`: the exact defect along the time does not
rise at a later time, with no bar. For a sector of the electric flux it holds the square bound
alone (`CentreFluxSectorTrace4D.sector_double_le_sq`). Here the exchange law is proved sector
by sector, and with it the statement for the neutral sector.

* `STX1` (`trace_diagonal_mul_pow_exchange`): for a positive semi-definite `A` and an
  idempotent diagonal `w` that commutes with it,
  `tr (w A^(n+1+p)) * tr (w A^(n+1+r)) ≤ tr (w A^(n+1)) * tr (w A^(n+1+p+r))`.
* `STX2` (`polySector_exchange`): the same for the truncated sector of a character.
* `STX3` (`sector_exchange`): THE EXCHANGE LAW OF A SECTOR IN THE TIME, over one slice, at
  every coupling `β ≥ 0`: `sector (L+p) * sector (L+r) ≤ sector L * sector (L+p+r)`.
* `STX4` (`slabNeutralDefect_antitone`): for `L ≤ L'` the neutral defect of the slab at the
  time `L'` is at most the neutral defect at the time `L`. No bar.
* `STX5` (`su2_slabNeutralDefect_le`): for SU(2) with the kernel's twists, at every time
  `L' ≥ L` the neutral defect of the slab over the slice `(2L)³` is at most
  `su2NeutralDefect β L`.

## What this file does not prove

It is the TIME half of a doubling law: the same slice at a later time. The slice half (the same
time over a larger slice) is not touched: the neutral defect of the box `2L` is over the slice
`(4L)³`, and nothing here compares it with the box `L`. No cold box, no contraction, no bar.
The statements hold for every compact group, at one coupling. They shorten no open statement:
`(UNB)` is not proved; `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs

noncomputable section

/-! ## STX1. A block of a positive matrix: the exchange law of its traces -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **`STX1`.** For a positive semi-definite matrix `A` and an idempotent diagonal matrix that
commutes with it, the traces of the block at four powers obey the exchange law of power sums. -/
lemma trace_diagonal_mul_pow_exchange {w : I → ℝ} {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (hw : ∀ i, w i * w i = w i)
    (hc : Matrix.diagonal w * A = A * Matrix.diagonal w) (n p r : ℕ) :
    (Matrix.diagonal w * A ^ (n + 1 + p)).trace * (Matrix.diagonal w * A ^ (n + 1 + r)).trace ≤
      (Matrix.diagonal w * A ^ (n + 1)).trace *
        (Matrix.diagonal w * A ^ (n + 1 + p + r)).trace := by
  have hpsd : (Matrix.diagonal w * A).PosSemidef := posSemidef_diagonal_mul hA hw hc
  have hH := hpsd.isHermitian
  have hblock : ∀ k : ℕ, 0 < k →
      (Matrix.diagonal w * A ^ k).trace = ∑ i, hH.eigenvalues i ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← diagonal_mul_pow_of_commute hw hc m]
    exact Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH (m + 1)
  rw [hblock (n + 1 + p) (by omega), hblock (n + 1 + r) (by omega), hblock (n + 1) (by omega),
    hblock (n + 1 + p + r) (by omega)]
  exact SwapDefectEverySide.powerSum_exchange hH.eigenvalues
    (fun i ↦ hpsd.eigenvalues_nonneg i) (n + 1) p r

end Matrices

/-- Four positive factors with equal products cancel from an inequality of products. -/
private lemma cancel_factors {a b c e sa sb sc se : ℝ} (ha : 0 < a) (he : 0 < e)
    (hprod : b * c = a * e) (h : (b * sb) * (c * sc) ≤ (a * sa) * (e * se)) :
    sb * sc ≤ sa * se := by
  have h1 : (a * e) * (sb * sc) ≤ (a * e) * (sa * se) := by
    calc (a * e) * (sb * sc) = (b * sb) * (c * sc) := by rw [← hprod]; ring
      _ ≤ (a * sa) * (e * se) := h
      _ = (a * e) * (sa * se) := by ring
  exact le_of_mul_le_mul_left h1 (mul_pos ha he)

section Sectors

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-! ## STX2. The truncated sector -/

/-- **`STX2`.** The exchange law of a truncated sector in the time, over one slice. -/
lemma polySector_exchange {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (p r : ℕ) {Lp Lr Lpr : ℕ} [NeZero Lp] [NeZero Lr] [NeZero Lpr]
    (hp : Lp = L + p) (hr : Lr = L + r) (hpr : Lpr = L + p + r)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    polySector G R β K (cons4 Lp Ms) τ ψ * polySector G R β K (cons4 Lr Ms) τ ψ ≤
      polySector G R β K (cons4 L Ms) τ ψ * polySector G R β K (cons4 Lpr Ms) τ ψ := by
  classical
  subst hp hr hpr
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [polySector_eq_trace G R hβ (m + 1 + p) Ms hτc hρ ψ,
    polySector_eq_trace G R hβ (m + 1 + r) Ms hτc hρ ψ,
    polySector_eq_trace G R hβ (m + 1) Ms hτc hρ ψ,
    polySector_eq_trace G R hβ (m + 1 + p + r) Ms hτc hρ ψ]
  refine trace_diagonal_mul_pow_exchange (gramSlice_posSemidef G R β)
    (sectorWeight_mul_self hη hmul ψ) ?_ m p r
  ext Γ Δ
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact sectorWeight_mul_gramSlice G R β hτc hρ hη ψ Γ Δ

/-! ## STX3. The sector -/

/-- **`STX3`, THE EXCHANGE LAW OF A SECTOR IN THE TIME.** For every compact group, every
continuous unitary representation, every family of twists of sign type, every character and
every coupling `β ≥ 0`, over one slice:
`sector (L + p) * sector (L + r) ≤ sector L * sector (L + p + r)`. -/
theorem sector_exchange {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (p r : ℕ) {Lp Lr Lpr : ℕ} [NeZero Lp] [NeZero Lr] [NeZero Lpr]
    (hp : Lp = L + p) (hr : Lr = L + r) (hpr : Lpr = L + p + r)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 Lp Ms) τ ψ * sector G (charPlaq G R) β (cons4 Lr Ms) τ ψ ≤
      sector G (charPlaq G R) β (cons4 L Ms) τ ψ *
        sector G (charPlaq G R) β (cons4 Lpr Ms) τ ψ := by
  have hcsum : (Fintype.card (Plaquette4D (cons4 Lp Ms)) : ℝ) +
      (Fintype.card (Plaquette4D (cons4 Lr Ms)) : ℝ) =
      (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) +
        (Fintype.card (Plaquette4D (cons4 Lpr Ms)) : ℝ) := by
    rw [card_plaquette4D, card_plaquette4D, card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
    rw [hp, hr, hpr]
    push_cast
    ring
  have hE : Real.exp ((Fintype.card (Plaquette4D (cons4 Lp Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
      Real.exp ((Fintype.card (Plaquette4D (cons4 Lr Ms)) : ℝ) * (β * ((d : ℝ) + 1))) =
      Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
        Real.exp ((Fintype.card (Plaquette4D (cons4 Lpr Ms)) : ℝ) * (β * ((d : ℝ) + 1))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination (β * ((d : ℝ) + 1)) * hcsum
  have tL := tendsto_polySector G R hβ (cons4 L Ms) τ ψ
  have tp := tendsto_polySector G R hβ (cons4 Lp Ms) τ ψ
  have tr := tendsto_polySector G R hβ (cons4 Lr Ms) τ ψ
  have tpr := tendsto_polySector G R hβ (cons4 Lpr Ms) τ ψ
  have hle := le_of_tendsto_of_tendsto' (tp.mul tr) (tL.mul tpr)
    (fun K ↦ polySector_exchange G R (K := K) hβ L p r hp hr hpr Ms hτc hρ hη hmul ψ)
  exact cancel_factors (Real.exp_pos _) (Real.exp_pos _) hE hle

/-! ## STX4. The neutral defect of a slab at every later time -/

/-- **`STX4`.** For `L ≤ L'` the neutral defect of the slab at the time `L'` is at most the
neutral defect at the time `L`, over the same slice, at every coupling `β ≥ 0`. No condition on
the size of the defect. -/
theorem slabNeutralDefect_antitone {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L L' : ℕ) [NeZero L] [NeZero L'] (hLL' : L ≤ L')
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    slabNeutralDefect G R β L' Ms τ ≤ slabNeutralDefect G R β L Ms τ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hLL'
  have hLpos := NeZero.pos L
  have i2 : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have i2' : NeZero (2 * (L + t)) := ⟨mul_ne_zero two_ne_zero (NeZero.ne (L + t))⟩
  have imid : NeZero (L + t + L) := ⟨by omega⟩
  have hs := continuous_charPlaq G R
  have pL := sector_zero_pos G hs β (cons4 L Ms) τ
  have pLt := sector_zero_pos G hs β (cons4 (L + t) Ms) τ
  have p2L := sector_zero_pos G hs β (cons4 (2 * L) Ms) τ
  have pmid := sector_zero_pos G hs β (cons4 (L + t + L) Ms) τ
  have p2Lt := sector_zero_pos G hs β (cons4 (2 * (L + t)) Ms) τ
  have h1 := sector_exchange G R hβ L t L (rfl : L + t = L + t) (two_mul L)
    (rfl : L + t + L = L + t + L) Ms hτc hρ hη hmul (0 : AddChar A ℂ)
  have h2 := sector_exchange G R hβ L t (L + t) (rfl : L + t = L + t)
    (by omega : L + t + L = L + (L + t)) (by omega : 2 * (L + t) = L + t + (L + t))
    Ms hτc hρ hη hmul (0 : AddChar A ℂ)
  have l1 := Real.log_le_log (mul_pos pLt p2L) h1
  have l2 := Real.log_le_log (mul_pos pLt pmid) h2
  rw [Real.log_mul pLt.ne' p2L.ne', Real.log_mul pL.ne' pmid.ne'] at l1
  rw [Real.log_mul pLt.ne' pmid.ne', Real.log_mul pL.ne' p2Lt.ne'] at l2
  unfold slabNeutralDefect
  linarith

end Sectors

/-! ## STX5. SU(2), on the kernel's own neutral defect -/

/-- The neutral defect of SU(2) at the side `L` is the neutral defect of the slab at the time `L`
over the slice `(2L)³`. -/
theorem su2NeutralDefect_eq_slab (β : ℝ) (L : ℕ) [NeZero L] :
    letI : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
      fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    slabNeutralDefect SU2Group su2FundRep β L (fun _ ↦ 2 * L) su2Twist = su2NeutralDefect β L := by
  have i2 : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have iM : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  unfold slabNeutralDefect su2NeutralDefect
  rw [sector_congr_sides SU2Group (boxHalf4D_eq_cons4 L) (charPlaq SU2Group su2FundRep) β
      su2Twist 0,
    sector_congr_sides SU2Group (boxFull4D_eq_cons4 L) (charPlaq SU2Group su2FundRep) β
      su2Twist 0]

/-- **`STX5`.** For SU(2) with the kernel's twists: at every time `L' ≥ L`, the neutral defect
of the slab over the slice `(2L)³` is at most the neutral defect of the box of side `L`. -/
theorem su2_slabNeutralDefect_le {β : ℝ} (hβ : 0 ≤ β) (L L' : ℕ) [NeZero L] [NeZero L']
    (hLL' : L ≤ L') :
    letI : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
      fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    slabNeutralDefect SU2Group su2FundRep β L' (fun _ ↦ 2 * L) su2Twist ≤
      su2NeutralDefect β L := by
  have iM : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have h := slabNeutralDefect_antitone SU2Group su2FundRep hβ L L' hLL' (fun _ ↦ 2 * L)
    (fun a b ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add
  have e := su2NeutralDefect_eq_slab β L
  calc slabNeutralDefect SU2Group su2FundRep β L' (fun _ ↦ 2 * L) su2Twist
      ≤ slabNeutralDefect SU2Group su2FundRep β L (fun _ ↦ 2 * L) su2Twist := h
    _ = su2NeutralDefect β L := e

end

#print axioms trace_diagonal_mul_pow_exchange
#print axioms polySector_exchange
#print axioms sector_exchange
#print axioms slabNeutralDefect_antitone
#print axioms su2NeutralDefect_eq_slab
#print axioms su2_slabNeutralDefect_le

end Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D
