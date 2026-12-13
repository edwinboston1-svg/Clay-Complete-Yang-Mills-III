/-
  Aperanton/ColdBoxCompanionSpecs4D.lean -- THE COMPANION SPECS OF THE COLD BOX, MODULE 2: THE OPTIONS ON
  THE WILSON MEASURE.  THE SWAP DEFECT IS THE RÉNYI ENTROPY OF ORDER TWO OF THE FLUX DISTRIBUTION PLUS A
  MEAN OF THE DEFECTS OF THE SECTORS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 65
  (staked alone, `a4911f2b8c`, 2026-11-18 15:00 EST, before any line of this file), rows K1 to K6.

  WHAT IS READ IN THE KERNEL AND RESTATED NOWHERE (seat iii-6f's modules, imported, not edited):
  the sectors of a finite commutative group of centre twists (`CentreFluxSwapSplit4D.sector`,
  `sum_sector`, `sector_zero_pos`, `sector_eq_zero_of_blind`, `fluxSum`,
  `wilsonPartition4D_eq_sector_mul`), the largest sector (`CentreFluxBounds4D.abs_sector_le_sector_zero`),
  the signs and the doubling of a sector for twists of sign type
  (`CentreFluxSectorTrace4D.sector_boxHalf_nonneg`, `sector_nonneg_of_sign`, `sector_boxFull_le_sq`),
  and the eight twists of SU(2) (`CentreFluxSU2Sectors4D`).

  THE FAMILY.  For a compact group `G`, a representation `R`, twists `τ` over a finite commutative
  group `A`, a coupling `β` and a side `L`:
      `secH G R β L τ ψ = sector G (charPlaq G R) β (boxHalf4D L) τ ψ`,
      `secF G R β L τ ψ = sector G (charPlaq G R) β (boxFull4D L) τ ψ`,
  over the characters `ψ` of `A`.  `SignTwists G R A` carries the hypotheses of sign type.

  WHAT IS PROVED, at every `β ≥ 0` and every side `L`.
   K1  `secH_nonneg`, `secF_nonneg`, `secF_le_sq`, `sum_secH`, `sum_secF`, `sum_secH_pos`,
       `sum_secF_pos`: the family satisfies the hypotheses of `SectorPurityOptions`;
       `defect_eq_swapDefect4D`: its defect is the swap defect.
   K2  `exp_neg_swapDefect4D_eq_sum`: `exp (−δ) = Σ_ψ w_ψ² p_ψ`;
       `swapDefect4D_eq_fluxEntropy_add_gapTerm`: `δ = H + M`, with `fluxEntropy_sec_nonneg`,
       `fluxEntropy_sec_le_log_card`, `gapTerm_sec_nonneg`, `gapTerm_sec_le_of_sectorwiseCold`.
   K3  in a cold box at `ε`: `weight_zero_ge_of_cold`, `neutral_purity_ge_of_cold`,
       `weightedCold_of_cold`, `fluxSum_le_of_cold_at`.
   K4  `swapDefect4D_le_of_sectorwiseCold`: (C) at `ε` gives `δ ≤ ε + log (card A)`.
   The options in the kernel's own quantities: `fluxLight_iff_fluxSum_le` ((D) is `fluxSum ≤ η`),
       `sectorCold_zero_iff_neutral_defect_le` ((B) is the bound of the neutral defect of
       `swapDefect4D_eq_neutral_add_flux`), `swapDefect4D_le_of_neutralCold_of_fluxSum_le` ((B) and
       (D) give (A)).
   K5  THE BLIND CASE: `fluxEntropy_of_blind`, `cold_iff_neutralCold_of_blind`,
       `sectorwiseCold_iff_cold_of_blind`.
   K6  SU(2): `su2SignTwists`, `card_su2_sectors` (eight), `su2_exp_neg_swapDefect4D_eq_sum`,
       `su2_swapDefect4D_eq_fluxEntropy_add_gapTerm`, `su2_swapDefect4D_le_of_sectorwiseCold`
       (`δ ≤ ε + log 8`).

  WHAT THIS IS NOT.  No option is proved at any coupling: every statement here relates the options
  to one another and to the swap defect.  For a blind carrier the options of this file are one
  statement (K5), so the file says nothing new about a centre-blind carrier.  `(UNB)` is not proved.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.SectorPurityOptions

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.ColdBoxCompanionSpecs4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity

noncomputable section

section Kernel

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A commutative group of centre twists of sign type for the representation `R`: the hypotheses
of `CentreFluxSectorTrace4D.sector_boxFull_le_sq`, as one object. -/
structure SignTwists {d : ℕ} (R : ContUnitaryRep G d) (A : Type*) [AddCommGroup A] where
  /-- the twists -/
  τ : A → Fin 4 → G
  /-- their signs in the representation -/
  η : A → Fin 3 → ℝ
  hτ0 : τ 0 = 1
  hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G
  hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
    ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  hη : ∀ a b, η a b = 1 ∨ η a b = -1
  hmul : ∀ a a' b, η (a + a') b = η a b * η a' b

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The sectors of the half box, as a family over the characters of the group of twists. -/
def secH {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) :
    AddChar A ℂ → ℝ :=
  fun ψ ↦ sector G (charPlaq G R) β (boxHalf4D L) τ ψ

/-- The sectors of the full box. -/
def secF {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) :
    AddChar A ℂ → ℝ :=
  fun ψ ↦ sector G (charPlaq G R) β (boxFull4D L) τ ψ

variable {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}

/-! ## K1. The family of the kernel satisfies the hypotheses of `SectorPurityOptions` -/

lemma secH_nonneg (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) (ψ : AddChar A ℂ) :
    0 ≤ secH G R β L T.τ ψ :=
  sector_boxHalf_nonneg G R hβ L T.hτc T.hρ T.hη T.hmul ψ

lemma secF_nonneg (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) (ψ : AddChar A ℂ) :
    0 ≤ secF G R β L T.τ ψ := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  unfold secF
  rw [sector_congr_sides G (boxFull4D_eq_cons4 L) (charPlaq G R) β T.τ ψ]
  exact sector_nonneg_of_sign G R hβ (2 * L) (fun _ ↦ 2 * L) T.hτc T.hρ T.hη T.hmul ψ

lemma secF_le_sq (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) (ψ : AddChar A ℂ) :
    secF G R β L T.τ ψ ≤ secH G R β L T.τ ψ ^ 2 :=
  sector_boxFull_le_sq G R hβ L T.hτc T.hρ T.hη T.hmul ψ

lemma sum_secH (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) :
    ∑ ψ, secH G R β L τ ψ = wilsonPartition4D G (charPlaq G R) β (boxHalf4D L) :=
  sum_sector G (charPlaq G R) β (boxHalf4D L) τ hτ0

lemma sum_secF (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) :
    ∑ ψ, secF G R β L τ ψ = wilsonPartition4D G (charPlaq G R) β (boxFull4D L) :=
  sum_sector G (charPlaq G R) β (boxFull4D L) τ hτ0

lemma sum_secH_pos (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) :
    0 < ∑ ψ, secH G R β L τ ψ := by
  rw [sum_secH G R β L hτ0]
  exact wilsonPartition4D_pos G (continuous_charPlaq G R) β (boxHalf4D L)

lemma sum_secF_pos (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) :
    0 < ∑ ψ, secF G R β L τ ψ := by
  rw [sum_secF G R β L hτ0]
  exact wilsonPartition4D_pos G (continuous_charPlaq G R) β (boxFull4D L)

lemma secH_zero_pos (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) :
    0 < secH G R β L τ 0 :=
  sector_zero_pos G (continuous_charPlaq G R) β (boxHalf4D L) τ

lemma secF_zero_pos (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) :
    0 < secF G R β L τ 0 :=
  sector_zero_pos G (continuous_charPlaq G R) β (boxFull4D L) τ

/-- **K1**: the defect of the family of the kernel is the swap defect. -/
theorem defect_eq_swapDefect4D (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G}
    (hτ0 : τ 0 = 1) :
    defect (secH G R β L τ) (secF G R β L τ) = swapDefect4D G (charPlaq G R) β L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hdef : swapDefect4D G (charPlaq G R) β L =
      2 * Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D L)) :=
    swapDefect4D_of_nonneg G (charPlaq G R) hβ hL
  unfold defect
  rw [sum_secH G R β L hτ0, sum_secF G R β L hτ0, hdef]

/-- A cold box is a cold family. -/
lemma fullCold_iff_swapDefect4D_le (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G}
    (hτ0 : τ 0 = 1) (ε : ℝ) :
    FullCold (secH G R β L τ) (secF G R β L τ) ε ↔ swapDefect4D G (charPlaq G R) β L ≤ ε := by
  unfold FullCold
  rw [defect_eq_swapDefect4D G R hβ L hτ0]

/-! ## K2. The swap defect is an entropy plus a mean -/

/-- **K2, THE PURITY OF THE BOX SPLITS OVER THE SECTORS.** -/
theorem exp_neg_swapDefect4D_eq_sum (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) :
    Real.exp (-swapDefect4D G (charPlaq G R) β L) =
      ∑ ψ, weight (secH G R β L T.τ) ψ ^ 2 *
        secPurity (secH G R β L T.τ) (secF G R β L T.τ) ψ := by
  rw [← defect_eq_swapDefect4D G R hβ L T.hτ0,
    exp_neg_defect (sum_secH_pos G R β L T.hτ0) (sum_secF_pos G R β L T.hτ0)]
  exact purity_eq_sum (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)

/-- **K2, THE SWAP DEFECT IS THE RÉNYI ENTROPY OF ORDER TWO OF THE FLUX DISTRIBUTION PLUS A MEAN OF
THE DEFECTS OF THE SECTORS.** -/
theorem swapDefect4D_eq_fluxEntropy_add_gapTerm (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) :
    swapDefect4D G (charPlaq G R) β L =
      fluxEntropy (secH G R β L τ) + gapTerm (secH G R β L τ) (secF G R β L τ) := by
  rw [← defect_eq_swapDefect4D G R hβ L hτ0]
  exact defect_eq_entropy_add_gap (sum_secH_pos G R β L hτ0) (sum_secF_pos G R β L hτ0)

theorem fluxEntropy_sec_nonneg (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) :
    0 ≤ fluxEntropy (secH G R β L T.τ) :=
  fluxEntropy_nonneg (fun ψ ↦ secH_nonneg G R hβ L T ψ) (sum_secH_pos G R β L T.hτ0)

theorem fluxEntropy_sec_le_log_card (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G}
    (hτ0 : τ 0 = 1) : fluxEntropy (secH G R β L τ) ≤ Real.log (Fintype.card A) := by
  have h := fluxEntropy_le_log_card (sum_secH_pos G R β L hτ0)
  rw [AddChar.card_eq] at h
  exact h

theorem gapTerm_sec_nonneg (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) :
    0 ≤ gapTerm (secH G R β L T.τ) (secF G R β L T.τ) :=
  gapTerm_nonneg (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) (sum_secF_pos G R β L T.hτ0)

theorem gapTerm_sec_le_of_sectorwiseCold (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A)
    {ε : ℝ} (hC : SectorwiseCold (secH G R β L T.τ) (secF G R β L T.τ) ε) :
    gapTerm (secH G R β L T.τ) (secF G R β L T.τ) ≤ ε :=
  gapTerm_le_of_sectorwiseCold (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) hC

/-! ## K3. What a cold box gives -/

/-- The sector of the trivial character has the largest weight. -/
lemma weight_le_weight_zero (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (ψ : AddChar A ℂ) : weight (secH G R β L τ) ψ ≤ weight (secH G R β L τ) 0 := by
  have hle : secH G R β L τ ψ ≤ secH G R β L τ 0 :=
    (abs_le.mp (abs_sector_le_sector_zero G (continuous_charPlaq G R) β (boxHalf4D L) τ ψ)).2
  unfold weight
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (sum_secH_pos G R β L hτ0).le)

/-- **K3**: in a cold box the sector of the trivial character has the weight at least
`exp (−ε)`. -/
theorem weight_zero_ge_of_cold (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) {ε : ℝ}
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ ε) :
    Real.exp (-ε) ≤ weight (secH G R β L T.τ) 0 :=
  weight_ge_of_fullCold_of_max (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) (sum_secF_pos G R β L T.hτ0)
    ((fullCold_iff_swapDefect4D_le G R hβ L T.hτ0 ε).mpr hcold)
    (fun ψ ↦ weight_le_weight_zero G R β L T.hτ0 ψ)

/-- **K3**: in a cold box the sector of the trivial character has the purity at least
`exp (−ε) − (1 − exp (−ε))²`. -/
theorem neutral_purity_ge_of_cold (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A)
    {ε : ℝ} (hcold : swapDefect4D G (charPlaq G R) β L ≤ ε) :
    Real.exp (-ε) - (1 - Real.exp (-ε)) ^ 2 ≤
      secPurity (secH G R β L T.τ) (secF G R β L T.τ) 0 :=
  secPurity_ge_of_fullCold (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) (sum_secF_pos G R β L T.hτ0)
    ((fullCold_iff_swapDefect4D_le G R hβ L T.hτ0 ε).mpr hcold)
    (weight_zero_ge_of_cold G R hβ L T hcold)

/-- **K3**: a cold box is cold in the weighted mean, at `1 − exp (−ε)`. -/
theorem weightedCold_of_cold (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) {ε : ℝ}
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ ε) :
    WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) (1 - Real.exp (-ε)) :=
  weightedCold_of_fullCold (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) (sum_secF_pos G R β L T.hτ0)
    ((fullCold_iff_swapDefect4D_le G R hβ L T.hτ0 ε).mpr hcold)

/-! ## The options in the kernel's own quantities -/

/-- **(D) IS THE KERNEL'S `fluxSum ≤ η`.** -/
theorem fluxLight_iff_fluxSum_le (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G}
    (hτ0 : τ 0 = 1) (η : ℝ) :
    FluxLight (secH G R β L τ) 0 η ↔ fluxSum G (charPlaq G R) β (boxHalf4D L) τ ≤ η := by
  have hs0 : 0 < sector G (charPlaq G R) β (boxHalf4D L) τ 0 :=
    sector_zero_pos G (continuous_charPlaq G R) β (boxHalf4D L) τ
  have hZ := wilsonPartition4D_eq_sector_mul G (continuous_charPlaq G R) β (boxHalf4D L) τ hτ0
  have hsum : ∑ ψ, secH G R β L τ ψ =
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 *
        (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) := by
    rw [sum_secH G R β L hτ0]
    exact hZ
  have h0 : secH G R β L τ 0 = sector G (charPlaq G R) β (boxHalf4D L) τ 0 := rfl
  unfold FluxLight
  rw [hsum, h0]
  constructor
  · intro h
    have h' : sector G (charPlaq G R) β (boxHalf4D L) τ 0 *
        (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) ≤
        sector G (charPlaq G R) β (boxHalf4D L) τ 0 * (1 + η) := by
      rw [mul_comm _ (1 + η)]
      exact h
    have h'' := le_of_mul_le_mul_left h' hs0
    linarith
  · intro h
    have h' := mul_le_mul_of_nonneg_left (by linarith : 1 +
      fluxSum G (charPlaq G R) β (boxHalf4D L) τ ≤ 1 + η) hs0.le
    rw [mul_comm _ (1 + η)] at h'
    exact h'

/-- **K3**: in a cold box at `ε` the sum of the flux ratios of the half box is at most
`exp ε − 1` (the kernel's `fluxSum_le_of_cold` at every bar). -/
theorem fluxSum_le_of_cold_at (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) {ε : ℝ}
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ ε) :
    fluxSum G (charPlaq G R) β (boxHalf4D L) T.τ ≤ Real.exp ε - 1 :=
  (fluxLight_iff_fluxSum_le G R β L T.hτ0 (Real.exp ε - 1)).mp
    (fluxLight_of_weight_ge (sum_secH_pos G R β L T.hτ0)
      (weight_zero_ge_of_cold G R hβ L T hcold))

/-- **(B) IS THE BOUND OF THE KERNEL'S NEUTRAL DEFECT.** -/
theorem sectorCold_zero_iff_neutral_defect_le (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G)
    (ε : ℝ) :
    SectorCold (secH G R β L τ) (secF G R β L τ) 0 ε ↔
      2 * Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) -
        Real.log (sector G (charPlaq G R) β (boxFull4D L) τ 0) ≤ ε := by
  have hh : 0 < sector G (charPlaq G R) β (boxHalf4D L) τ 0 :=
    sector_zero_pos G (continuous_charPlaq G R) β (boxHalf4D L) τ
  have hf : 0 < sector G (charPlaq G R) β (boxFull4D L) τ 0 :=
    sector_zero_pos G (continuous_charPlaq G R) β (boxFull4D L) τ
  have hp : 0 < sector G (charPlaq G R) β (boxFull4D L) τ 0 /
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 ^ 2 := div_pos hf (pow_pos hh 2)
  have hlog : Real.log (sector G (charPlaq G R) β (boxFull4D L) τ 0 /
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 ^ 2) =
      Real.log (sector G (charPlaq G R) β (boxFull4D L) τ 0) -
        2 * Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) := by
    rw [Real.log_div hf.ne' (pow_pos hh 2).ne', Real.log_pow]
    push_cast
    ring
  show Real.exp (-ε) ≤ sector G (charPlaq G R) β (boxFull4D L) τ 0 /
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 ^ 2 ↔ _
  rw [← Real.le_log_iff_exp_le hp, hlog]
  constructor <;> intro h <;> linarith

/-- **(B) AND (D) GIVE (A)**: a neutral sector cold at `ε` with `fluxSum ≤ η` gives the swap
defect at most `ε + 2 log (1 + η)`. -/
theorem swapDefect4D_le_of_neutralCold_of_fluxSum_le (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε η : ℝ} (hη : 0 ≤ η)
    (hB : SectorCold (secH G R β L T.τ) (secF G R β L T.τ) 0 ε)
    (hD : fluxSum G (charPlaq G R) β (boxHalf4D L) T.τ ≤ η) :
    swapDefect4D G (charPlaq G R) β L ≤ ε + 2 * Real.log (1 + η) :=
  (fullCold_iff_swapDefect4D_le G R hβ L T.hτ0 _).mp
    (fullCold_of_sectorCold_of_fluxLight (fun ψ ↦ secF_nonneg G R hβ L T ψ)
      (fun ψ ↦ secF_le_sq G R hβ L T ψ) (sum_secH_pos G R β L T.hτ0)
      (sum_secF_pos G R β L T.hτ0) hη hB
      ((fluxLight_iff_fluxSum_le G R β L T.hτ0 η).mpr hD))

/-! ## K4. What coldness sector by sector gives -/

/-- **K4**: coldness sector by sector at `ε` gives the swap defect at most
`ε + log (card A)`. -/
theorem swapDefect4D_le_of_sectorwiseCold (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε : ℝ}
    (hC : SectorwiseCold (secH G R β L T.τ) (secF G R β L T.τ) ε) :
    swapDefect4D G (charPlaq G R) β L ≤ ε + Real.log (Fintype.card A) := by
  have h := defect_le_of_sectorwiseCold (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) (sum_secF_pos G R β L T.hτ0) hC
  rw [defect_eq_swapDefect4D G R hβ L T.hτ0, AddChar.card_eq] at h
  exact h

/-- **K4**: coldness sector by sector gives coldness in the weighted mean. -/
theorem weightedCold_of_sectorwiseCold_sec (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε : ℝ}
    (hC : SectorwiseCold (secH G R β L T.τ) (secF G R β L T.τ) ε) :
    WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) (1 - Real.exp (-ε)) :=
  weightedCold_of_sectorwiseCold (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (sum_secH_pos G R β L T.hτ0) hC

/-! ## K5. The blind case -/

section Blind

variable (L : ℕ) [NeZero L] (T : SignTwists G R A)
  (hblind : ∀ a ν u, charPlaq G R (T.τ a ν * u) = charPlaq G R u)

include hblind

lemma secH_eq_zero_of_blind (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) : secH G R β L T.τ ψ = 0 :=
  sector_eq_zero_of_blind G (charPlaq G R) β (boxHalf4D L) T.τ hblind hψ

/-- **K5**: for a blind carrier the entropy of the flux distribution is `0`. -/
theorem fluxEntropy_of_blind : fluxEntropy (secH G R β L T.τ) = 0 :=
  fluxEntropy_of_concentrated (fun ψ hψ ↦ secH_eq_zero_of_blind G R L T hblind ψ hψ)
    (secH_zero_pos G R β L T.τ)

/-- **K5**: for a blind carrier a cold box is a cold neutral sector: (A) and (B) are one
statement. -/
theorem cold_iff_neutralCold_of_blind (hβ : 0 ≤ β) (ε : ℝ) :
    swapDefect4D G (charPlaq G R) β L ≤ ε ↔
      SectorCold (secH G R β L T.τ) (secF G R β L T.τ) 0 ε := by
  rw [← fullCold_iff_swapDefect4D_le G R hβ L T.hτ0 ε]
  exact fullCold_iff_sectorCold_of_concentrated (fun ψ ↦ secF_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    (fun ψ hψ ↦ secH_eq_zero_of_blind G R L T hblind ψ hψ)
    (secH_zero_pos G R β L T.τ) (sum_secF_pos G R β L T.hτ0) ε

/-- **K5, FOR A BLIND CARRIER THE TEST SECTOR BY SECTOR IS THE FULL TEST.** -/
theorem sectorwiseCold_iff_cold_of_blind (hβ : 0 ≤ β) (ε : ℝ) :
    SectorwiseCold (secH G R β L T.τ) (secF G R β L T.τ) ε ↔
      swapDefect4D G (charPlaq G R) β L ≤ ε := by
  rw [cold_iff_neutralCold_of_blind G R L T hblind hβ ε]
  exact sectorwiseCold_iff_sectorCold_of_concentrated
    (fun ψ hψ ↦ secH_eq_zero_of_blind G R L T hblind ψ hψ) (secH_zero_pos G R β L T.τ) ε

end Blind

end Kernel

/-! ## K6. SU(2) with its eight twists -/

section SU2

/-- The eight temporal centre twists of SU(2), of sign type for the fundamental
representation. -/
def su2SignTwists : SignTwists SU2Group su2FundRep SU2Twists where
  τ := su2Twist
  η := su2Eta
  hτ0 := su2Twist_zero
  hτc := fun a b ↦ su2Twist_mem_center a (Fin.succ b)
  hρ := su2Twist_ρ
  hη := su2Eta_pm
  hmul := su2Eta_add

/-- **K6**: the family of SU(2) has eight sectors. -/
theorem card_su2_sectors : Fintype.card (AddChar SU2Twists ℂ) = 8 := by
  rw [AddChar.card_eq, card_su2Twists]

/-- **K6**: for SU(2) the purity of the box splits over the eight sectors. -/
theorem su2_exp_neg_swapDefect4D_eq_sum {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    Real.exp (-swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) =
      ∑ ψ : AddChar SU2Twists ℂ, weight (secH SU2Group su2FundRep β L su2Twist) ψ ^ 2 *
        secPurity (secH SU2Group su2FundRep β L su2Twist)
          (secF SU2Group su2FundRep β L su2Twist) ψ :=
  exp_neg_swapDefect4D_eq_sum SU2Group su2FundRep hβ L su2SignTwists

/-- **K6**: for SU(2) the swap defect is the entropy of the flux distribution over the eight
sectors plus the mean of their defects. -/
theorem su2_swapDefect4D_eq_fluxEntropy_add_gapTerm {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L =
      fluxEntropy (secH SU2Group su2FundRep β L su2Twist) +
        gapTerm (secH SU2Group su2FundRep β L su2Twist)
          (secF SU2Group su2FundRep β L su2Twist) :=
  swapDefect4D_eq_fluxEntropy_add_gapTerm SU2Group su2FundRep hβ L su2Twist_zero

/-- **K6**: for SU(2) the entropy of the flux distribution is between `0` and `log 8`. -/
theorem su2_fluxEntropy_mem {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    0 ≤ fluxEntropy (secH SU2Group su2FundRep β L su2Twist) ∧
      fluxEntropy (secH SU2Group su2FundRep β L su2Twist) ≤ Real.log 8 := by
  refine ⟨fluxEntropy_sec_nonneg SU2Group su2FundRep hβ L su2SignTwists, ?_⟩
  have h := fluxEntropy_sec_le_log_card SU2Group su2FundRep β L su2Twist_zero
  rw [card_su2Twists] at h
  push_cast at h
  exact h

/-- **K6**: for SU(2), coldness sector by sector at `ε` gives the swap defect at most
`ε + log 8`. -/
theorem su2_swapDefect4D_le_of_sectorwiseCold {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {ε : ℝ}
    (hC : SectorwiseCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) ε) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ ε + Real.log 8 := by
  have h := swapDefect4D_le_of_sectorwiseCold SU2Group su2FundRep hβ L su2SignTwists hC
  rw [card_su2Twists] at h
  push_cast at h
  exact h

end SU2

end

end Aperanton.ColdBoxCompanionSpecs4D

#print axioms Aperanton.ColdBoxCompanionSpecs4D.defect_eq_swapDefect4D
#print axioms Aperanton.ColdBoxCompanionSpecs4D.exp_neg_swapDefect4D_eq_sum
#print axioms Aperanton.ColdBoxCompanionSpecs4D.swapDefect4D_eq_fluxEntropy_add_gapTerm
#print axioms Aperanton.ColdBoxCompanionSpecs4D.weight_zero_ge_of_cold
#print axioms Aperanton.ColdBoxCompanionSpecs4D.neutral_purity_ge_of_cold
#print axioms Aperanton.ColdBoxCompanionSpecs4D.weightedCold_of_cold
#print axioms Aperanton.ColdBoxCompanionSpecs4D.fluxLight_iff_fluxSum_le
#print axioms Aperanton.ColdBoxCompanionSpecs4D.sectorCold_zero_iff_neutral_defect_le
#print axioms Aperanton.ColdBoxCompanionSpecs4D.swapDefect4D_le_of_neutralCold_of_fluxSum_le
#print axioms Aperanton.ColdBoxCompanionSpecs4D.swapDefect4D_le_of_sectorwiseCold
#print axioms Aperanton.ColdBoxCompanionSpecs4D.fluxEntropy_of_blind
#print axioms Aperanton.ColdBoxCompanionSpecs4D.sectorwiseCold_iff_cold_of_blind
#print axioms Aperanton.ColdBoxCompanionSpecs4D.su2_exp_neg_swapDefect4D_eq_sum
#print axioms Aperanton.ColdBoxCompanionSpecs4D.su2_swapDefect4D_eq_fluxEntropy_add_gapTerm
#print axioms Aperanton.ColdBoxCompanionSpecs4D.su2_swapDefect4D_le_of_sectorwiseCold
