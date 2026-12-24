/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DensitiesOfTheSpinsAtALinkOfASeaOfSU2FromTheStartsAndThePotentialsOfTheStates4D
import Aperanton.DensityOfTheSpinOneHalfAtALinkOfTheSliceOfSideFourFromTheTablesOfThePotentials4D
import Aperanton.StepsThroughTheMarkedLinkWithABranchAndTheSumsOfTheStartsOnTheSliceOfSideFour4D
import Aperanton.ChainOfTheVectorsWithMultipliersAndTheTwoSeasOnTheWindowOfTheFirstRung4D
import Aperanton.VectorsOfTheDescriptorsOfTheStatesOfTheMarkedLinkUnderTheLoweredStep4D
import Aperanton.SpinsAboveOneOfSU2FromTheDensitiesOfTheSpinsAtALinkOfTheTwoSeasAndTheFirstRung4D

/-!
# The first rung of SU(2) from one tenth, by the densities of the spins at a link of the two seas

Namespace `Aperanton.FirstRungFromTheDensitiesOfTheTwoSeas4D`.

On the slice of side four, at every coupling `β` of the window `32956/100000 ≤ β ≤
32957/100000`, the density of the spin `m / 2` at a link `g` of a sea `Q` is a number `D` with
`linkPP[the sea with the spin at g] ≤ D · linkPP[the sea]` at every field. Here the eight
densities that the first rung of SU(2) from `1/10` asks are proved: of the spins three halves,
two, five halves and three, in the weight cut at the spin three (`wP β`) and in the weight cut
at the spin one (`h2P β`); and the first rung follows with no hypothesis.

* `seaSys_of_SeaOK`, `gSys_of_GOK`, `gSys_of_G2OK`: a table that satisfies the inequalities of
  the kernel gives the system of the steps of the sea, and of the steps through the marked link,
  for its potential on the links of the slice. `relc_target`: the coordinates of the target of a
  link at the far site of the marked link.
* `potsOf`, `sumAll_AD_le`, `sumErase_AD_le`, `start_two_real`, `stage_num`, `stage_num_one`: ten
  potentials from ten tables; the sums of the starts by the numbers `pairsAll`, `pairs` of the
  tables; the numbers of the starts over the real numbers.
* `cert_W`, `cert_H`: the nineteen inequalities of the ten potentials of each sea, for the target
  of every link at the far site of the marked link, from the statements that the kernel has
  checked (`full_ok`, `full_three`, `full_four`, `full_five` and the same with `cut`).
* `dens_X_W`, `dens_two_W`, `dens_stage_W`, `densities_W` and the same with `H`: THE DENSITIES.
  In the weight cut at the spin three: `X` `0.10731236`, the spin one `0.012751227`, the spins
  three halves to three `0.002465575`, `0.012637499`, `0.038296864`, `0.112436785`. In the
  weight cut at the spin one: `0.098527497`, `0.010604999`, and `0.001689148`, `0.010107815`,
  `0.032256143`, `0.095502197`.
* `su2_first_rung_from_tenth`: THE FIRST RUNG OF SU(2) FROM `1/10`, WITH NO HYPOTHESIS: the
  coupling of the two-loop step from `1/10` is a cold coupling, and for all large `M` the swap
  defect at `1/10` on the side `M` is at most `1/700` and the swap defect at the step on the
  side `2 M` is at most that plus `1/700`.

THE ROW: root 2373 holds the first rung from eight densities and two inequalities of numbers.
The densities are proved by the starts of the spins (the lowered start of the spin one with
the constant `15 − 3 θ`, and the start of every spin from three halves), by the sum over the
walks with the branch of the bonds of the starts, and by the potentials of the tables that the
kernel has checked; the chain of the members of the links is the chain of the vectors with
multipliers, and the states of the marked link are the vectors of the descriptors.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: with the ceilings `0.0057781`, `0.00047441`,
`0.000031186`, `0.0000017097` of the coefficients of the spins three halves to three on the
window, `Δ_F = 0.004152625` and `Δ_K = 0.003019111`, and `13486/10000 · (Δ_F + Δ_K) =
0.009671802` against `53/10000 · (2 − Δ_F) = 0.010577991`: the condition of root 2373 holds
with a room of `8.5` in a hundred.

THE CONTROLS: the two seas enter through one text with their own numbers (`θ = 1/25`, the step
`3297/10000`, the branch `192/100000` for the weight cut at the spin three; `θ = 0`, the step
`3267/10000`, no branch for the weight cut at the spin one); every number of a statement of the
kernel enters through an equality of real numbers that `norm_num` decides; the potentials of
the targets are read through the code of the link at the far site of the marked link, which is
not the code back along it (`mcode_far_ne`).

THE FIELD IT WORKS TOWARDS: the first premise `ColdSchedule F M b e` of the end theorem (root
1594) at the first point of the orbit of `1/10` for SU(2): the first rung, with no hypothesis.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.FirstRungFromTheDensitiesOfTheTwoSeas4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.ClosedWalksOnTheTorus4D (mv)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (no_double_link)
open Aperanton.FirstRungFromTheCutPartAtOneLink4D (wP)
open Aperanton.FirstRungFromTheSpinOneSea4D (h2P)
open Aperanton.SumOverTheWalksWithTheBranch4D (Chain)
open Aperanton.StatesOfTheMarkedLink4D
open Aperanton.PotentialsOfTheStatesOfTheMarkedLink4D
open Aperanton.DensitiesFromTheStartsAndThePotentials4D
open Aperanton.DensityOfTheSpinOneHalfOnTheSideFour4D
open Aperanton.PotentialsWithTheBranchOnTheSideFour4D
open Aperanton.PotentialsForTheSpinsUpToThree4D
open Aperanton.PotentialsOfTheTablesOnTheLinks4D
open Aperanton.StepsThroughTheMarkedLinkWithABranch4D
open Aperanton.SevenCoefficientsOfTheLoweredRule4D
open Aperanton.ChainOfTheWeightOnTheWindow4D
open Aperanton.ChainOfTheVectorsWithMultipliers4D
open Aperanton.VectorsOfTheStatesOfTheMarkedLink4D
open Aperanton.SpinsAboveOneFromTheDensitiesOfTheTwoSeas4D

noncomputable section

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The tables as systems on the links, the sums and the numbers of the starts -/

set_option maxRecDepth 8000 in
/-- **A table with the inequalities of the steps of the sea gives the system of the sea** for
its potential on the links, with real coefficients given by equalities. -/
theorem seaSys_of_SeaOK (g : Link3D M4) (a : Site3D M4) {bn bd en ed ln ld Rn Rd : ℕ}
    (hbd : 0 < bd) (hed : 0 < ed) (hld : 0 < ld) (hRd : 0 < Rd) (T : Tab) {a0 a1 a2 : ℕ}
    (h0 : relc g a 0 = a0) (h1 : relc g a 1 = a1) (h2 : relc g a 2 = a2)
    (hT : SeaOK g.2.val bn bd en ed ln ld T a0 a1 a2 Rn Rd) {b eps lamc R : ℝ}
    (eb : (bn : ℝ) / bd = b) (ee : (en : ℝ) / ed = eps) (el : (ln : ℝ) / ld = 2 * lamc)
    (eR : (Rn : ℝ) / Rd = R) : SeaSys g a b eps lamc R (pot g T) := by
  subst h0 h1 h2 eb ee eR
  intro c i hi hig
  have h := sea_system g a hbd hed hld hRd T hT hi hig
  rw [el] at h
  exact h

set_option maxRecDepth 8000 in
/-- **Two tables with the inequality of a step through the marked link with no branch give the
system at the marked link.** -/
theorem gSys_of_GOK (g : Link3D M4) (a : Site3D M4) {kn kd rn rd : ℕ} (hkd : 0 < kd)
    (hrd : 0 < rd) (T Tlow : Tab) {a0 a1 a2 : ℕ} (h0 : relc g a 0 = a0)
    (h1 : relc g a 1 = a1) (h2 : relc g a 2 = a2)
    (hT : GOK g.2.val kn kd rn rd T Tlow a0 a1 a2) {Rn kap : ℝ} (eR : (rn : ℝ) / rd = Rn)
    (ek : (kn : ℝ) / kd = kap) (epsg : ℝ) (B : Site3D M4 → Link3D M4 → ℝ) :
    GSys g a epsg Rn (smulA kap (pot g Tlow)) 0 (smulA 0 B) (pot g T) := by
  subst h0 h1 h2 eR ek
  exact GSys.of_noBranch (fun _ hc ↦ g_system g a hkd hrd T Tlow hT hc) epsg B

set_option maxRecDepth 8000 in
/-- **Five tables with the inequality of a step through the marked link with a branch give the
system at the marked link.** -/
theorem gSys_of_G2OK (g : Link3D M4) (a : Site3D M4) {n1 n2 b1 b2 rn rb rd cd egn egd : ℕ}
    (hrd : 0 < rd) (hcd : 0 < cd) (hegd : 0 < egd) (T1 T2 B1 B2 T : Tab) {a0 a1 a2 : ℕ}
    (h0 : relc g a 0 = a0) (h1 : relc g a 1 = a1) (h2 : relc g a 2 = a2)
    (hT : G2OK g.2.val n1 n2 T1 T2 b1 b2 B1 B2 rn rb rd cd egn egd T a0 a1 a2)
    {nu1 nu2 be1 be2 Rn Rb epsg : ℝ} (e1 : (n1 : ℝ) / cd = nu1) (e2 : (n2 : ℝ) / cd = nu2)
    (e3 : (b1 : ℝ) / cd = be1) (e4 : (b2 : ℝ) / cd = be2) (e5 : (rn : ℝ) / rd = Rn)
    (e6 : (rb : ℝ) / rd = Rb) (e7 : (egn : ℝ) / egd = epsg) :
    GSys g a epsg Rn (addA (smulA nu1 (pot g T1)) (smulA nu2 (pot g T2))) Rb
      (addA (smulA be1 (pot g B1)) (smulA be2 (pot g B2))) (pot g T) := by
  subst h0 h1 h2 e1 e2 e3 e4 e5 e6 e7
  intro c hc
  exact g2_system g a hrd hcd hegd T1 T2 B1 B2 T hT hc

set_option maxRecDepth 8000 in
/-- The coordinates of the target of a link at the far site of the marked link: the far site
moved by the code of the link. -/
theorem relc_target (g : Link3D M4) {i : Link3D M4} (hi : i ∈ atS Finset.univ (far g))
    (r : Fin 3) : relc g (oth (far g) i) r = tg g.2.val (mcode (far g) i) r.val := by
  change relc g (oth (far g) i) r = mv r.val (mcode (far g) i) (un g.2.val r.val)
  rw [relc_oth g hi r, relc_far g r]

/-- The ten potentials of ten tables. -/
def potsOf (g : Link3D M4) (P0 P1 P2 P3 Q4 P4 Q5a Q5b Q5c P5 : Tab) : Pots M4 :=
  ⟨pot g P0, pot g P1, pot g P2, pot g P3, pot g Q4, pot g P4, pot g Q5a, pot g Q5b,
    pot g Q5c, pot g P5⟩

set_option maxRecDepth 8000 in
/-- **The sum of the starts over all the links at the base**, for potentials of states that are
the potentials of the tables of the targets. -/
theorem sumAll_AD_le (g : Link3D M4) (P : ℕ → Tab) (W : Link3D M4 → Pots M4) (dtop : Desc)
    (h : ∀ i j, AD (W i) dtop g.1 j = pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j) :
    ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ atS Finset.univ g.1, AD (W i) dtop g.1 j ≤
      ((pairsAll g.2.val P : ℕ) : ℝ) / 10 ^ 12 := by
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ atS Finset.univ g.1,
        AD (W i) dtop g.1 j =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ atS Finset.univ g.1,
        pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [e]
  exact sum_targets_all_le g P

set_option maxRecDepth 8000 in
/-- **The sum of the starts over the links at the base other than the marked link.** -/
theorem sumErase_AD_le (g : Link3D M4) (P : ℕ → Tab) (W : Link3D M4 → Pots M4) (dtop : Desc)
    (h : ∀ i j, AD (W i) dtop g.1 j = pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j) :
    ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        AD (W i) dtop g.1 j ≤
      ((pairs g.2.val P : ℕ) : ℝ) / 10 ^ 12 := by
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        AD (W i) dtop g.1 j =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [e]
  exact sum_targets_erase_le g P

/-- **The number of the start of the spin one over the real numbers.** -/
theorem start_two_real {bn bd e2n e2d S D2n : ℕ} (hbd : 0 < bd) (he : 0 < e2n)
    (h : bn * S * e2n * 10 ^ 9 ≤ D2n * (bd * e2d * U)) :
    (bn : ℝ) / bd * ((S : ℝ) / 10 ^ 12) ≤ (e2d : ℝ) / e2n * ((D2n : ℝ) / 10 ^ 9) := by
  have hbd' : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have he' : (0 : ℝ) < e2n := Nat.cast_pos.mpr he
  have hc : (bn : ℝ) * S * e2n * 10 ^ 9 ≤ D2n * (bd * e2d * 10 ^ 12) := by
    unfold U at h
    exact_mod_cast h
  have hD : (0 : ℝ) < bd * e2n * 10 ^ 12 * 10 ^ 9 :=
    mul_pos (mul_pos (mul_pos hbd' he') (by norm_num)) (by norm_num)
  have e : (bn : ℝ) / bd * ((S : ℝ) / 10 ^ 12) * (bd * e2n * 10 ^ 12 * 10 ^ 9) =
      ((bn : ℝ) / bd * bd) * ((S : ℝ) / 10 ^ 12 * 10 ^ 12) * e2n * 10 ^ 9 := by
    ring
  have e' : (e2d : ℝ) / e2n * ((D2n : ℝ) / 10 ^ 9) * (bd * e2n * 10 ^ 12 * 10 ^ 9) =
      ((e2d : ℝ) / e2n * e2n) * ((D2n : ℝ) / 10 ^ 9 * 10 ^ 9) * (bd * 10 ^ 12) := by
    ring
  have e9 : (D2n : ℝ) / 10 ^ 9 * 10 ^ 9 = D2n := div_mul_cancel₀ _ (by norm_num)
  refine le_of_mul_le_mul_right ?_ hD
  rw [e, e', cast_div_mul bn hbd, cast_div_mul e2d he, div_unit_mul, e9]
  linarith [hc]

/-- The number of the start of a spin from three halves, with its real coefficients given by
equalities. -/
theorem stage_num {bn bd i4n i4d cFn cFd K SA SP Dn : ℕ} (hbd : 0 < bd) (hi4d : 0 < i4d)
    (hcFd : 0 < cFd)
    (h : cFn * bn * i4n * SA * 10 ^ 9 + bn * SP * (cFd * i4d) * 10 ^ 9 ≤
      K * Dn * (cFd * bd * i4d * U))
    {cF b i4 Kr D : ℝ} (e1 : (cFn : ℝ) / cFd = cF) (e2 : (bn : ℝ) / bd = b)
    (e3 : (i4n : ℝ) / i4d = i4) (e4 : (K : ℝ) = Kr) (e5 : (Dn : ℝ) / 10 ^ 9 = D) :
    cF * (b * (i4 * ((SA : ℝ) / 10 ^ 12))) + b * ((SP : ℝ) / 10 ^ 12) ≤ Kr * D := by
  subst e1 e2 e3 e4 e5
  exact startOK_real hbd hi4d hcFd h

/-- The number of the start of the spin one, with its real coefficients given by equalities. -/
theorem stage_num_one {bn bd e2n e2d S D2n : ℕ} (hbd : 0 < bd) (he : 0 < e2n)
    (h : bn * S * e2n * 10 ^ 9 ≤ D2n * (bd * e2d * U)) {b Kr D : ℝ} (e1 : (bn : ℝ) / bd = b)
    (e2 : (e2d : ℝ) / e2n = Kr) (e3 : (D2n : ℝ) / 10 ^ 9 = D) :
    b * ((S : ℝ) / 10 ^ 12) ≤ Kr * D := by
  subst e1 e2 e3
  exact start_two_real hbd he h

/-! ## Section 2. The weight cut at the spin three -/

/-- The ten potentials of the tables of the weight cut at the spin three with the index `r`. -/
def potsW (g : Link3D M4) (r : ℕ) : Pots M4 :=
  potsOf g (fP0 r) (fP1 r) (fP2 r) (fP3 r) (fQ4 r) (fP4 r) (fQ5a r) (fQ5b r) (fQ5c r)
    (fP5 r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- seventy equalities of numbers by `norm_num`, and the nineteen systems
/-- **The nineteen inequalities of the ten potentials of the weight cut at the spin three**,
for the target of a link at the far site of the marked link. -/
theorem cert_W (g : Link3D M4) {i : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g) :
    Cert g (oth (far g) i) (3297 / 10000) (192 / 396000) (192 / 100000) (25 / 99) (1 / 25)
        (107312360 / 10 ^ 9) (12751227 / 10 ^ 9)
      (2465575 / 10 ^ 9) (12637499 / 10 ^ 9) (38296864 / 10 ^ 9)
      (potsW g (rotc g.2.val (mcode (far g) i))) := by
  have hia : i ∈ atS Finset.univ (far g) := Finset.mem_of_mem_erase hi
  have ht6 : mcode (far g) i < 6 := mcode_lt (far g) i
  have htn : ¬ mcode (far g) i = 2 * g.2.val + 1 := mcode_far_ne g hi
  have et0 : relc g (oth (far g) i) 0 = tg g.2.val (mcode (far g) i) 0 := relc_target g hia 0
  have et1 : relc g (oth (far g) i) 1 = tg g.2.val (mcode (far g) i) 1 := relc_target g hia 1
  have et2 : relc g (oth (far g) i) 2 = tg g.2.val (mcode (far g) i) 2 := relc_target g hia 2
  obtain ⟨hT0, hTg1, hT1, hTg2, hT2⟩ :=
    ((full_ok g.2.val g.2.isLt).2 (mcode (far g) i) ht6).resolve_left htn
  obtain ⟨h3s, h3g⟩ := (full_three g.2.val g.2.isLt (mcode (far g) i) ht6).resolve_left htn
  obtain ⟨h4qs, h4qg, h4s, h4g⟩ :=
    (full_four g.2.val g.2.isLt (mcode (far g) i) ht6).resolve_left htn
  obtain ⟨h5bs, h5bg, h5cs, h5cg, h5as, h5ag, h5s, h5g⟩ :=
    (full_five g.2.val g.2.isLt (mcode (far g) i) ht6).resolve_left htn
  have eb : ((3297 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 3297 / 10000 := by norm_num
  have ee : ((192 : ℕ) : ℝ) / ((396000 : ℕ) : ℝ) = 192 / 396000 := by norm_num
  have el : ((384 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) = 2 * (192 / 100000) := by norm_num
  have eg : ((25 : ℕ) : ℝ) / ((99 : ℕ) : ℝ) = 25 / 99 := by norm_num
  exact
    { n0 := fun c j ↦ pot_nonneg g _ c j
      n1 := fun c j ↦ pot_nonneg g _ c j
      n2 := fun c j ↦ pot_nonneg g _ c j
      n3 := fun c j ↦ pot_nonneg g _ c j
      nq4 := fun c j ↦ pot_nonneg g _ c j
      n4 := fun c j ↦ pot_nonneg g _ c j
      nq5a := fun c j ↦ pot_nonneg g _ c j
      nq5b := fun c j ↦ pot_nonneg g _ c j
      nq5c := fun c j ↦ pot_nonneg g _ c j
      n5 := fun c j ↦ pot_nonneg g _ c j
      s0 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 hT0 eb ee el (by norm_num)
      s1 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 hT1 eb ee el (by unfold fD1; norm_num)
      s2 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 hT2 eb ee el (by unfold fD2; norm_num)
      s3 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h3s eb ee el (by unfold fG3; norm_num)
      sq4 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h4qs eb ee el (by unfold fG3 fD1; norm_num)
      s4 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h4s eb ee el (by unfold fG4; norm_num)
      sq5a := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5as eb ee el (by unfold fG4 fD2; norm_num)
      sq5b := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5bs eb ee el (by unfold fD1 fG3; norm_num)
      sq5c := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5cs eb ee el (by unfold fG3 fD1; norm_num)
      s5 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5s eb ee el (by unfold fG5; norm_num)
      g1 := gSys_of_GOK g _ (by norm_num) (by norm_num) _ _ et0 et1 et2 hTg1
        (Rn := 4 / (4 - 1 / 25)) (kap := 4 / (4 - 1 / 25)) (by norm_num) (by norm_num) _ _
      g2 := gSys_of_GOK g _ (by norm_num) (by norm_num) _ _ et0 et1 et2 hTg2
        (Rn := 2 * (107312360 / 10 ^ 9)) (kap := 2) (by unfold fD1; norm_num) (by norm_num) _ _
      g3 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h3g (nu1 := 3) (nu2 := 1 / 25) (be1 := 2) (be2 := 0)
        (Rn := 3 * (12751227 / 10 ^ 9) + 1 / 25) (Rb := 2 * (107312360 / 10 ^ 9)) (epsg := 25 / 99)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold fD2; norm_num)
        (by unfold fD1; norm_num) eg).congr rfl (fun _ _ ↦ rfl) rfl
        (fun c j ↦ addA_smulA_zero _ _ _ c j) (fun _ _ ↦ rfl)
      gq4 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h4qg (nu1 := 12) (nu2 := 6 * (1 / 25)) (be1 := 8 - 2 * (1 / 25)) (be2 := 0)
        (Rn := 12 * (12751227 / 10 ^ 9) + 6 * (1 / 25)) (Rb := (8 - 2 * (1 / 25)) * (107312360 / 10
            ^ 9))
        (epsg := 25 / 99) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold fD2; norm_num) (by unfold fD1; norm_num) eg).congr rfl (fun _ _ ↦ rfl) rfl
        (fun c j ↦ addA_smulA_zero _ _ _ c j) (fun _ _ ↦ rfl)
      g4 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h4g (nu1 := 1) (nu2 := 0) (be1 := 6) (be2 := 4)
        (Rn := 4 * (2465575 / 10 ^ 9) + 2 * (107312360 / 10 ^ 9)) (Rb := 6 * (12751227 / 10 ^ 9) +
            4)
        (epsg := 25 / 99) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold fG3 fD1; norm_num) (by unfold fD2; norm_num) eg).congr rfl
        (fun c j ↦ addA_one_zero _ _ c j) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      gq5b := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5bg (nu1 := 60) (nu2 := 6 + 9 * (1 / 25)) (be1 := 40 - 16 * (1 / 25)) (be2 := 0)
        (Rn := 60 * (12751227 / 10 ^ 9) + (6 + 9 * (1 / 25)))
        (Rb := (40 - 16 * (1 / 25)) * (107312360 / 10 ^ 9)) (epsg := 25 / 99) (by norm_num)
            (by norm_num)
        (by norm_num) (by norm_num) (by unfold fD2; norm_num) (by unfold fD1; norm_num)
        eg).congr rfl (fun _ _ ↦ rfl) rfl (fun c j ↦ addA_smulA_zero _ _ _ c j)
        (fun _ _ ↦ rfl)
      gq5c := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5cg (nu1 := 36) (nu2 := 6 + 6 * (1 / 25)) (be1 := 24 - 12 * (1 / 25)) (be2 := 0)
        (Rn := 36 * (12751227 / 10 ^ 9) + (6 + 6 * (1 / 25)))
        (Rb := (24 - 12 * (1 / 25)) * (107312360 / 10 ^ 9)) (epsg := 25 / 99) (by norm_num)
            (by norm_num)
        (by norm_num) (by norm_num) (by unfold fD2; norm_num) (by unfold fD1; norm_num)
        eg).congr rfl (fun _ _ ↦ rfl) rfl (fun c j ↦ addA_smulA_zero _ _ _ c j)
        (fun _ _ ↦ rfl)
      gq5a := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5ag (nu1 := 1) (nu2 := 0) (be1 := 27) (be2 := 20)
        (Rn := 16 * (107312360 / 10 ^ 9) + 20 * (2465575 / 10 ^ 9)) (Rb := 27 * (12751227 / 10 ^ 9)
            + 20)
        (epsg := 25 / 99) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold fD1 fG3; norm_num) (by unfold fD2; norm_num) eg).congr rfl
        (fun c j ↦ addA_one_zero _ _ c j) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      g5 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5g (nu1 := 1) (nu2 := 0) (be1 := 1) (be2 := 0)
        (Rn := 5 * (12637499 / 10 ^ 9) + 3 * (12751227 / 10 ^ 9) + 1 / 25)
        (Rb := 12 * (2465575 / 10 ^ 9) + 12 * (107312360 / 10 ^ 9)) (epsg := 25 / 99) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by unfold fG4 fD2; norm_num)
        (by unfold fG3 fD1; norm_num) eg).congr rfl (fun c j ↦ addA_one_zero _ _ c j) rfl
        (fun c j ↦ addA_one_zero _ _ c j) (fun _ _ ↦ rfl) }

set_option maxRecDepth 8000 in
/-- **The density of `X` at a link of the weight cut at the spin three on the window**:
at most `107312360 / 10⁹`. -/
theorem dens_X_W {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) : Dens (wP β) g X (107312360 / 10 ^ 9) := by
  have hfn : ∀ x : Vec × ℝ, chainW.adm x → chainW.flat x → chainW.flat (chainW.nxt x) :=
    fun _ _ hf ↦ flatV_nxV_of_flatV (1 / 25) hf
  have hfb : ∀ x : Vec × ℝ, chainW.adm x → chainW.flat x → chainW.flat (chainW.brn x) :=
    fun _ _ hf ↦ flatV_bkV_of_flatV (1 / 25) hf
  have hQ0 : SNN (wP β) := snn_wP_window hβ1 hβ2
  have hQ1 : SNN (wP β - 1) := snn_wP_sub_one' hβ1 hβ2
  have hsa : ∀ x : Vec × ℝ, seaW β x → chainW.adm x := fun _ h ↦ seaW_adm hβ1 hβ2 h
  have hsn : ∀ x : Vec × ℝ, seaW β x → seaW β (chainW.nxt x) := fun _ h ↦ seaW_nxt hβ1 hβ2 h
  have hsb : ∀ x : Vec × ℝ, seaW β x → seaW β (chainW.brn x) := fun _ h ↦ seaW_brn hβ1 hβ2 h
  have hm0 : ∀ x : Vec × ℝ, seaW β x → 0 ≤ x.2 := fun _ h ↦ seaW_ml_nonneg h
  have hdom : ∀ x : Vec × ℝ, seaW β x → SNN (C x.2 * wP β - chainW.poly x) :=
    fun _ h ↦ seaW_dom hβ1 hβ2 h
  have hmn : ∀ x : Vec × ℝ, seaW β x → (chainW.nxt x).2 ≤ 3297 / 10000 * x.2 :=
    fun x _ ↦ le_of_eq (seaW_ml_nxt x)
  have hbf : ∀ x : Vec × ℝ, seaW β x → chainW.flat (chainW.brn x) :=
    fun _ h ↦ seaW_brn_flat hβ1 hβ2 h
  have hmbX : ∀ x : Vec × ℝ, seaW β x → (chainW.brn x).2 ≤ 192 / 100000 * x.2 := fun x _ ↦ le_of_eq
      (seaW_ml_brn x)
  intro V
  exact linkPP_X_le_full chainW hfn hfb (wP β) hQ0 hQ1 (seaW β) (fun p : Vec × ℝ ↦ p.2) hsa hsn hsb
      hm0
    hdom hmn hmbX hbf (seaW_start β) rfl (chainW_poly_start β) chainW_adm_one chainW_poly_one
        chainW_flat_one g V

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the start of the spin one with the chain of the vectors and the tables of the kernel
/-- **The density of the spin one at a link of the weight cut at the spin three on the
window**: at most `12751227 / 10⁹`. -/
theorem dens_two_W {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) : Dens (wP β) g (sP 2) (12751227 / 10 ^ 9) := by
  have hfn : ∀ x : Vec × ℝ, chainW.adm x → chainW.flat x → chainW.flat (chainW.nxt x) :=
    fun _ _ hf ↦ flatV_nxV_of_flatV (1 / 25) hf
  have hfb : ∀ x : Vec × ℝ, chainW.adm x → chainW.flat x → chainW.flat (chainW.brn x) :=
    fun _ _ hf ↦ flatV_bkV_of_flatV (1 / 25) hf
  have hQ0 : SNN (wP β) := snn_wP_window hβ1 hβ2
  have hQ1 : SNN (wP β - 1) := snn_wP_sub_one' hβ1 hβ2
  have hsa : ∀ x : Vec × ℝ, seaW β x → chainW.adm x := fun _ h ↦ seaW_adm hβ1 hβ2 h
  have hsn : ∀ x : Vec × ℝ, seaW β x → seaW β (chainW.nxt x) := fun _ h ↦ seaW_nxt hβ1 hβ2 h
  have hsb : ∀ x : Vec × ℝ, seaW β x → seaW β (chainW.brn x) := fun _ h ↦ seaW_brn hβ1 hβ2 h
  have hm0 : ∀ x : Vec × ℝ, seaW β x → 0 ≤ x.2 := fun _ h ↦ seaW_ml_nonneg h
  have hdom : ∀ x : Vec × ℝ, seaW β x → SNN (C x.2 * wP β - chainW.poly x) :=
    fun _ h ↦ seaW_dom hβ1 hβ2 h
  have hmn : ∀ x : Vec × ℝ, seaW β x → (chainW.nxt x).2 ≤ 3297 / 10000 * x.2 :=
    fun x _ ↦ le_of_eq (seaW_ml_nxt x)
  have hbf : ∀ x : Vec × ℝ, seaW β x → chainW.flat (chainW.brn x) :=
    fun _ h ↦ seaW_brn_flat hβ1 hβ2 h
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1) := by
    intro i hi
    have hat := Finset.mem_of_mem_erase hi
    unfold atS at hat
    exact no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  have hθ0 : (0 : ℝ) ≤ 1 / 25 := by norm_num
  have hθ1 : (1 / 25 : ℝ) ≤ 1 := by norm_num
  have hl0 : (0 : ℝ) ≤ 192 / 100000 := by norm_num
  have heps : (192 / 100000 : ℝ) ≤ 192 / 396000 * (4 - 1 / 25) := by norm_num
  have hepsg : (1 : ℝ) ≤ 25 / 99 * (4 - 1 / 25) := by norm_num
  have hmb : ∀ x : Vec × ℝ, seaW β x → (chainW.brn x).2 ≤ 192 / 100000 * x.2 := fun x _ ↦ le_of_eq
      (seaW_ml_brn x)
  have hadm : ∀ (d : Desc) (m : ℝ), validD d → chainW.adm (vecD (1 / 25) d, m) :=
    fun d _ hd ↦ nonneg_vecD hθ0 d hd
  have hpoly : ∀ (d : Desc) (m : ℝ), chainW.poly (vecD (1 / 25) d, m) = polyD (1 / 25) d :=
    fun d _ ↦ polyV_vecD (1 / 25) d
  have hnxt : ∀ (d : Desc) (m : ℝ), validD d →
      chainW.nxt (vecD (1 / 25) d, m) = (vecD (1 / 25) (nxD (1 / 25) d), 3297 / 10000 * m) := by
    intro d m hd
    change (nxV (1 / 25) (vecD (1 / 25) d), 3297 / 10000 * m) = _
    rw [nxV_vecD (θ := 1 / 25) hθ0 (by norm_num) d hd]
  have hbrn : ∀ (d : Desc) (m : ℝ), validD d →
      chainW.brn (vecD (1 / 25) d, m) = (vecD (1 / 25) (brD (1 / 25) d), 192 / 100000 * m) := by
    intro d m hd
    change (bkV (1 / 25) (vecD (1 / 25) d), 192 / 100000 * m) = _
    rw [bkV_vecD (θ := 1 / 25) hθ0 hθ1 d hd]
  have hflat : ∀ c m : ℝ, chainW.flat (vecD (1 / 25) (Desc.flat c), m) :=
    fun c _ ↦ flatV_vecD_flat (1 / 25) c
  have hvn := v0_nonneg (boxW_cJ hβ1 hβ2)
  have hq0 : 0 ≤ (w0 β).a1 := And.left (And.right hvn)
  have hR0 : SNN (polyV (rV (w0 β))) := snn_rV hvn
  have hsplit : wP β = C (chainW.sc (w0 β, 1)) + C (w0 β).a1 * X + polyV (rV (w0 β)) :=
    (wP_eq_polyV β).trans (polyV_split (w0 β))
  have hx2 : SNN (X * derivative (wP β) -
      (C (w0 β).a1 * X + polyV (rV (w0 β)) + polyV (rV (w0 β)))) := by
    rw [wP_eq_polyV β]
    exact snn_X_mul_der_sub_split hvn
  have hA1 : ∀ i j : Link3D M4,
      AD (potsW g (rotc g.2.val (mcode (far g) i))) (Desc.one 1) g.1 j =
        pot g (fP1 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (fP1 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  exact dens_spin_one_of_start hloop chainW hθ0 hθ1 hfn hfb (wP β) hQ0 hQ1 g hB (seaW β)
    (fun p : Vec × ℝ ↦ p.2) hsa hsn hsb hm0 hdom hl0 heps hepsg hmn hmb hbf
    (fun (d : Desc) (m : ℝ) ↦ ((vecD (1 / 25) d, m) : Vec × ℝ)) hadm hpoly hnxt hbrn hflat
    (seaW_start β) rfl (chainW_poly_start β) (seaW_der hβ1 hβ2) (chainW_poly_der β) hq0 hR0 hsplit
        hx2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dens_X_W hβ1 hβ2 g) (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i)))
    (fun _ hi ↦ cert_W g hi)
    (sumErase_AD_le g fP1 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) (Desc.one 1)
      hA1)
    (stage_num_one (bn := 3297) (bd := 10000) (e2n := 25) (e2d := 372)
      (S := pairs g.2.val fP1) (D2n := fD2) (b := 3297 / 10000) (Kr := 15 - 3 * (1 / 25))
      (D := 12751227 / 10 ^ 9) (by norm_num) (by norm_num) (full_starts g.2.val g.2.isLt).2.1
      (by norm_num) (by norm_num) (by unfold fD2; norm_num))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the start of every spin with the chain of the vectors
/-- **The density of a spin from three halves at a link of the weight cut at the spin three
on the window**, from the densities of the spins under it, the nineteen inequalities of the
potentials and the number of its start. -/
theorem dens_stage_W {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {D1 D2 D3 D4 D5 : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3)
    (h4 : 0 ≤ D4) (h5 : 0 ≤ D5) {n : ℕ} (hn : 1 ≤ n)
    (hD1 : 1 ≤ n + 1 → Dens (wP β) g X D1) (hD2 : 2 ≤ n + 1 → Dens (wP β) g (sP 2) D2)
    (hD3 : 3 ≤ n + 1 → Dens (wP β) g (sP 3) D3) (hD4 : 4 ≤ n + 1 → Dens (wP β) g (sP 4) D4)
    (hD5 : 5 ≤ n + 1 → Dens (wP β) g (sP 5) D5) (dtop : Desc) (hdv : validD dtop)
    (hdh : heightD dtop ≤ n + 1) (hdp : polyD (1 / 25) dtop = sP (n + 1))
    (W : Link3D M4 → Pots M4)
    (hW : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      Cert g (oth (far g) i) (3297 / 10000) (192 / 396000) (192 / 100000) (25 / 99) (1 / 25) D1 D2
          D3 D4 D5 (W i))
    {SA SP Dn : ℝ}
    (hSA : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ atS Finset.univ g.1,
      AD (W i) dtop g.1 j ≤ SA)
    (hSP : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
      AD (W i) dtop g.1 j ≤ SP)
    (hnum : ((n : ℝ) - 1 + 1 / 25) * (3297 / 10000 * (1 / (4 - 1 / 25) * SA)) + 3297 / 10000 * SP ≤
      ((n : ℝ) + 2) * ((n : ℝ) + 5) * Dn) :
    Dens (wP β) g (sP (n + 2)) Dn := by
  have hfn : ∀ x : Vec × ℝ, chainW.adm x → chainW.flat x → chainW.flat (chainW.nxt x) :=
    fun _ _ hf ↦ flatV_nxV_of_flatV (1 / 25) hf
  have hfb : ∀ x : Vec × ℝ, chainW.adm x → chainW.flat x → chainW.flat (chainW.brn x) :=
    fun _ _ hf ↦ flatV_bkV_of_flatV (1 / 25) hf
  have hQ0 : SNN (wP β) := snn_wP_window hβ1 hβ2
  have hQ1 : SNN (wP β - 1) := snn_wP_sub_one' hβ1 hβ2
  have hsa : ∀ x : Vec × ℝ, seaW β x → chainW.adm x := fun _ h ↦ seaW_adm hβ1 hβ2 h
  have hsn : ∀ x : Vec × ℝ, seaW β x → seaW β (chainW.nxt x) := fun _ h ↦ seaW_nxt hβ1 hβ2 h
  have hsb : ∀ x : Vec × ℝ, seaW β x → seaW β (chainW.brn x) := fun _ h ↦ seaW_brn hβ1 hβ2 h
  have hm0 : ∀ x : Vec × ℝ, seaW β x → 0 ≤ x.2 := fun _ h ↦ seaW_ml_nonneg h
  have hdom : ∀ x : Vec × ℝ, seaW β x → SNN (C x.2 * wP β - chainW.poly x) :=
    fun _ h ↦ seaW_dom hβ1 hβ2 h
  have hmn : ∀ x : Vec × ℝ, seaW β x → (chainW.nxt x).2 ≤ 3297 / 10000 * x.2 :=
    fun x _ ↦ le_of_eq (seaW_ml_nxt x)
  have hbf : ∀ x : Vec × ℝ, seaW β x → chainW.flat (chainW.brn x) :=
    fun _ h ↦ seaW_brn_flat hβ1 hβ2 h
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1) := by
    intro i hi
    have hat := Finset.mem_of_mem_erase hi
    unfold atS at hat
    exact no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  have hθ0 : (0 : ℝ) ≤ 1 / 25 := by norm_num
  have hθ1 : (1 / 25 : ℝ) ≤ 1 := by norm_num
  have hl0 : (0 : ℝ) ≤ 192 / 100000 := by norm_num
  have heps : (192 / 100000 : ℝ) ≤ 192 / 396000 * (4 - 1 / 25) := by norm_num
  have hepsg : (1 : ℝ) ≤ 25 / 99 * (4 - 1 / 25) := by norm_num
  have hmb : ∀ x : Vec × ℝ, seaW β x → (chainW.brn x).2 ≤ 192 / 100000 * x.2 := fun x _ ↦ le_of_eq
      (seaW_ml_brn x)
  have hadm : ∀ (d : Desc) (m : ℝ), validD d → chainW.adm (vecD (1 / 25) d, m) :=
    fun d _ hd ↦ nonneg_vecD hθ0 d hd
  have hpoly : ∀ (d : Desc) (m : ℝ), chainW.poly (vecD (1 / 25) d, m) = polyD (1 / 25) d :=
    fun d _ ↦ polyV_vecD (1 / 25) d
  have hnxt : ∀ (d : Desc) (m : ℝ), validD d →
      chainW.nxt (vecD (1 / 25) d, m) = (vecD (1 / 25) (nxD (1 / 25) d), 3297 / 10000 * m) := by
    intro d m hd
    change (nxV (1 / 25) (vecD (1 / 25) d), 3297 / 10000 * m) = _
    rw [nxV_vecD (θ := 1 / 25) hθ0 (by norm_num) d hd]
  have hbrn : ∀ (d : Desc) (m : ℝ), validD d →
      chainW.brn (vecD (1 / 25) d, m) = (vecD (1 / 25) (brD (1 / 25) d), 192 / 100000 * m) := by
    intro d m hd
    change (bkV (1 / 25) (vecD (1 / 25) d), 192 / 100000 * m) = _
    rw [bkV_vecD (θ := 1 / 25) hθ0 hθ1 d hd]
  have hflat : ∀ c m : ℝ, chainW.flat (vecD (1 / 25) (Desc.flat c), m) :=
    fun c _ ↦ flatV_vecD_flat (1 / 25) c
  have hfar : SNN (X * derivative (wP β) - (wP β - C (chainW.sc (w0 β, 1)))) :=
    snn_far_wP hβ1 hβ2
  exact dens_spin_of_start hloop chainW hθ0 hθ1 hfn hfb (wP β) hQ0 hQ1 g hB (seaW β)
    (fun p : Vec × ℝ ↦ p.2) hsa hsn hsb hm0 hdom hl0 heps hepsg hmn hmb hbf
    (fun (d : Desc) (m : ℝ) ↦ ((vecD (1 / 25) d, m) : Vec × ℝ)) hadm hpoly hnxt hbrn hflat
    (seaW_start β) rfl (chainW_poly_start β) (seaW_der hβ1 hβ2) (chainW_poly_der β) hfar h1 h2 h3 h4
        h5 hn hD1
    hD2 hD3 hD4 hD5 dtop hdv hdh hdp W hW hSA hSP hnum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- four starts with the numbers of the kernel
/-- **THE DENSITIES OF THE SPINS FROM THREE HALVES TO THREE at a link of
the weight cut at the spin three on the window**: at most `2465575 / 10⁹`, `12637499 / 10⁹`,
`38296864 / 10⁹` and `112436785 / 10⁹`. -/
theorem densities_W {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) :
    Dens (wP β) g (sP 3) (2465575 / 10 ^ 9) ∧ Dens (wP β) g (sP 4) (12637499 / 10 ^ 9) ∧
      Dens (wP β) g (sP 5) (38296864 / 10 ^ 9) ∧ Dens (wP β) g (sP 6) (112436785 / 10 ^ 9) := by
  have dX := dens_X_W hβ1 hβ2 g
  have d2 := dens_two_W hβ1 hβ2 g
  have hW : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      Cert g (oth (far g) i) (3297 / 10000) (192 / 396000) (192 / 100000) (25 / 99) (1 / 25)
          (107312360 / 10 ^ 9)
        (12751227 / 10 ^ 9) (2465575 / 10 ^ 9) (12637499 / 10 ^ 9) (38296864 / 10 ^ 9)
        (potsW g (rotc g.2.val (mcode (far g) i))) := fun _ hi ↦ cert_W g hi
  have hn1 : (0 : ℝ) ≤ 107312360 / 10 ^ 9 := by norm_num
  have hn2 : (0 : ℝ) ≤ 12751227 / 10 ^ 9 := by norm_num
  have hn3 : (0 : ℝ) ≤ 2465575 / 10 ^ 9 := by norm_num
  have hn4 : (0 : ℝ) ≤ 12637499 / 10 ^ 9 := by norm_num
  have hn5 : (0 : ℝ) ≤ 38296864 / 10 ^ 9 := by norm_num
  have hv2 : validD (Desc.two 1 0) := (⟨zero_le_one, le_refl 0⟩ : (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0)
  have hv3 : validD (Desc.three 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hv4 : validD (Desc.four 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hv5 : validD (Desc.five 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hp2 : polyD (1 / 25) (Desc.two 1 0) = sP (1 + 1) := by
    change C (1 : ℝ) * sP 2 + C 0 = sP 2
    rw [C_1, one_mul, C_0, add_zero]
  have hp3 : polyD (1 / 25) (Desc.three 1) = sP (2 + 1) := by
    change C (1 : ℝ) * sP 3 = sP 3
    rw [C_1, one_mul]
  have hp4 : polyD (1 / 25) (Desc.four 1) = sP (3 + 1) := by
    change C (1 : ℝ) * sP 4 = sP 4
    rw [C_1, one_mul]
  have hp5 : polyD (1 / 25) (Desc.five 1) = sP (4 + 1) := by
    change C (1 : ℝ) * sP 5 = sP 5
    rw [C_1, one_mul]
  have hA2 : ∀ i j : Link3D M4,
      AD (potsW g (rotc g.2.val (mcode (far g) i))) (Desc.two 1 0) g.1 j =
        pot g (fP2 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (fP2 (rotc g.2.val (mcode (far g) i))) g.1 j +
      0 * pot g (fP0 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    ring
  have hA3 : ∀ i j : Link3D M4,
      AD (potsW g (rotc g.2.val (mcode (far g) i))) (Desc.three 1) g.1 j =
        pot g (fP3 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (fP3 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  have hA4 : ∀ i j : Link3D M4,
      AD (potsW g (rotc g.2.val (mcode (far g) i))) (Desc.four 1) g.1 j =
        pot g (fP4 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (fP4 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  have hA5 : ∀ i j : Link3D M4,
      AD (potsW g (rotc g.2.val (mcode (far g) i))) (Desc.five 1) g.1 j =
        pot g (fP5 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (fP5 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  have d3 : Dens (wP β) g (sP 3) (2465575 / 10 ^ 9) :=
    dens_stage_W hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 1) (le_refl 1) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun h ↦ absurd h (by norm_num)) (fun h ↦ absurd h (by norm_num))
      (fun h ↦ absurd h (by norm_num)) (Desc.two 1 0) hv2 (le_refl 2) hp2
      (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g fP2 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) (Desc.two 1 0)
        hA2)
      (sumErase_AD_le g fP2 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i)))
        (Desc.two 1 0) hA2)
      (stage_num (bn := 3297) (bd := 10000) (i4n := 25) (i4d := 99) (cFn := 1)
        (cFd := 25) (K := 18) (SA := pairsAll g.2.val fP2) (SP := pairs g.2.val fP2)
        (Dn := fG3) (cF := ((1 : ℕ) : ℝ) - 1 + 1 / 25) (b := 3297 / 10000) (i4 := 1 / (4 - 1 / 25))
        (Kr := (((1 : ℕ) : ℝ) + 2) * (((1 : ℕ) : ℝ) + 5)) (D := 2465575 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (full_start3 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold fG3; norm_num))
  have d4 : Dens (wP β) g (sP 4) (12637499 / 10 ^ 9) :=
    dens_stage_W hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 2) (by norm_num) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun _ ↦ d3) (fun h ↦ absurd h (by norm_num))
      (fun h ↦ absurd h (by norm_num)) (Desc.three 1) hv3 (le_refl 3) hp3
      (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g fP3 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) (Desc.three 1)
        hA3)
      (sumErase_AD_le g fP3 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i)))
        (Desc.three 1) hA3)
      (stage_num (bn := 3297) (bd := 10000) (i4n := 25) (i4d := 99) (cFn := 26)
        (cFd := 25) (K := 28) (SA := pairsAll g.2.val fP3) (SP := pairs g.2.val fP3)
        (Dn := fG4) (cF := ((2 : ℕ) : ℝ) - 1 + 1 / 25) (b := 3297 / 10000) (i4 := 1 / (4 - 1 / 25))
        (Kr := (((2 : ℕ) : ℝ) + 2) * (((2 : ℕ) : ℝ) + 5)) (D := 12637499 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (full_start4 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold fG4; norm_num))
  have d5 : Dens (wP β) g (sP 5) (38296864 / 10 ^ 9) :=
    dens_stage_W hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 3) (by norm_num) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun _ ↦ d3) (fun _ ↦ d4) (fun h ↦ absurd h (by norm_num)) (Desc.four 1)
      hv4 (le_refl 4) hp4 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g fP4 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) (Desc.four 1)
        hA4)
      (sumErase_AD_le g fP4 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i)))
        (Desc.four 1) hA4)
      (stage_num (bn := 3297) (bd := 10000) (i4n := 25) (i4d := 99) (cFn := 51)
        (cFd := 25) (K := 40) (SA := pairsAll g.2.val fP4) (SP := pairs g.2.val fP4)
        (Dn := fG5) (cF := ((3 : ℕ) : ℝ) - 1 + 1 / 25) (b := 3297 / 10000) (i4 := 1 / (4 - 1 / 25))
        (Kr := (((3 : ℕ) : ℝ) + 2) * (((3 : ℕ) : ℝ) + 5)) (D := 38296864 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (full_start5 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold fG5; norm_num))
  have d6 : Dens (wP β) g (sP 6) (112436785 / 10 ^ 9) :=
    dens_stage_W hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 4) (by norm_num) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun _ ↦ d3) (fun _ ↦ d4) (fun _ ↦ d5) (Desc.five 1) hv5 (le_refl 5) hp5
      (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g fP5 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i))) (Desc.five 1)
        hA5)
      (sumErase_AD_le g fP5 (fun i ↦ potsW g (rotc g.2.val (mcode (far g) i)))
        (Desc.five 1) hA5)
      (stage_num (bn := 3297) (bd := 10000) (i4n := 25) (i4d := 99) (cFn := 76)
        (cFd := 25) (K := 54) (SA := pairsAll g.2.val fP5) (SP := pairs g.2.val fP5)
        (Dn := fG6) (cF := ((4 : ℕ) : ℝ) - 1 + 1 / 25) (b := 3297 / 10000) (i4 := 1 / (4 - 1 / 25))
        (Kr := (((4 : ℕ) : ℝ) + 2) * (((4 : ℕ) : ℝ) + 5)) (D := 112436785 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (full_start6 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold fG6; norm_num))
  exact ⟨d3, d4, d5, d6⟩

/-! ## Section 3. The weight cut at the spin one -/

/-- The ten potentials of the tables of the weight cut at the spin one with the index `r`. -/
def potsH (g : Link3D M4) (r : ℕ) : Pots M4 :=
  potsOf g (cP0 r) (cP1 r) (cP2 r) (cP3 r) (cQ4 r) (cP4 r) (cQ5a r) (cQ5b r) (cQ5c r)
    (cP5 r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- seventy equalities of numbers by `norm_num`, and the nineteen systems
/-- **The nineteen inequalities of the ten potentials of the weight cut at the spin one**,
for the target of a link at the far site of the marked link. -/
theorem cert_H (g : Link3D M4) {i : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g) :
    Cert g (oth (far g) i) (3267 / 10000) (0) (0) (1 / 4) (0) (98527497 / 10 ^ 9) (10604999 / 10 ^
        9)
      (1689148 / 10 ^ 9) (10107815 / 10 ^ 9) (32256143 / 10 ^ 9)
      (potsH g (rotc g.2.val (mcode (far g) i))) := by
  have hia : i ∈ atS Finset.univ (far g) := Finset.mem_of_mem_erase hi
  have ht6 : mcode (far g) i < 6 := mcode_lt (far g) i
  have htn : ¬ mcode (far g) i = 2 * g.2.val + 1 := mcode_far_ne g hi
  have et0 : relc g (oth (far g) i) 0 = tg g.2.val (mcode (far g) i) 0 := relc_target g hia 0
  have et1 : relc g (oth (far g) i) 1 = tg g.2.val (mcode (far g) i) 1 := relc_target g hia 1
  have et2 : relc g (oth (far g) i) 2 = tg g.2.val (mcode (far g) i) 2 := relc_target g hia 2
  obtain ⟨hT0, hTg1, hT1, hTg2, hT2⟩ :=
    ((cut_ok g.2.val g.2.isLt).2 (mcode (far g) i) ht6).resolve_left htn
  obtain ⟨h3s, h3g⟩ := (cut_three g.2.val g.2.isLt (mcode (far g) i) ht6).resolve_left htn
  obtain ⟨h4qs, h4qg, h4s, h4g⟩ :=
    (cut_four g.2.val g.2.isLt (mcode (far g) i) ht6).resolve_left htn
  obtain ⟨h5bs, h5bg, h5cs, h5cg, h5as, h5ag, h5s, h5g⟩ :=
    (cut_five g.2.val g.2.isLt (mcode (far g) i) ht6).resolve_left htn
  have eb : ((3267 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 3267 / 10000 := by norm_num
  have ee : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
  have el : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 * (0) := by norm_num
  have eg : ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  exact
    { n0 := fun c j ↦ pot_nonneg g _ c j
      n1 := fun c j ↦ pot_nonneg g _ c j
      n2 := fun c j ↦ pot_nonneg g _ c j
      n3 := fun c j ↦ pot_nonneg g _ c j
      nq4 := fun c j ↦ pot_nonneg g _ c j
      n4 := fun c j ↦ pot_nonneg g _ c j
      nq5a := fun c j ↦ pot_nonneg g _ c j
      nq5b := fun c j ↦ pot_nonneg g _ c j
      nq5c := fun c j ↦ pot_nonneg g _ c j
      n5 := fun c j ↦ pot_nonneg g _ c j
      s0 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 hT0 eb ee el (by norm_num)
      s1 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 hT1 eb ee el (by unfold cD1; norm_num)
      s2 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 hT2 eb ee el (by unfold cD2; norm_num)
      s3 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h3s eb ee el (by unfold cG3; norm_num)
      sq4 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h4qs eb ee el (by unfold cG3 cD1; norm_num)
      s4 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h4s eb ee el (by unfold cG4; norm_num)
      sq5a := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5as eb ee el (by unfold cG4 cD2; norm_num)
      sq5b := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5bs eb ee el (by unfold cD1 cG3; norm_num)
      sq5c := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5cs eb ee el (by unfold cG3 cD1; norm_num)
      s5 := seaSys_of_SeaOK g _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ et0
        et1 et2 h5s eb ee el (by unfold cG5; norm_num)
      g1 := gSys_of_GOK g _ (by norm_num) (by norm_num) _ _ et0 et1 et2 hTg1
        (Rn := 4 / (4 - 0)) (kap := 4 / (4 - 0)) (by norm_num) (by norm_num) _ _
      g2 := gSys_of_GOK g _ (by norm_num) (by norm_num) _ _ et0 et1 et2 hTg2
        (Rn := 2 * (98527497 / 10 ^ 9)) (kap := 2) (by unfold cD1; norm_num) (by norm_num) _ _
      g3 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h3g (nu1 := 3) (nu2 := 0) (be1 := 2) (be2 := 0)
        (Rn := 3 * (10604999 / 10 ^ 9) + 0) (Rb := 2 * (98527497 / 10 ^ 9)) (epsg := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold cD2; norm_num)
        (by unfold cD1; norm_num) eg).congr rfl (fun _ _ ↦ rfl) rfl
        (fun c j ↦ addA_smulA_zero _ _ _ c j) (fun _ _ ↦ rfl)
      gq4 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h4qg (nu1 := 12) (nu2 := 6 * (0)) (be1 := 8 - 2 * (0)) (be2 := 0)
        (Rn := 12 * (10604999 / 10 ^ 9) + 6 * (0)) (Rb := (8 - 2 * (0)) * (98527497 / 10 ^ 9))
        (epsg := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold cD2; norm_num) (by unfold cD1; norm_num) eg).congr rfl (fun _ _ ↦ rfl) rfl
        (fun c j ↦ addA_smulA_zero _ _ _ c j) (fun _ _ ↦ rfl)
      g4 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h4g (nu1 := 1) (nu2 := 0) (be1 := 6) (be2 := 4)
        (Rn := 4 * (1689148 / 10 ^ 9) + 2 * (98527497 / 10 ^ 9)) (Rb := 6 * (10604999 / 10 ^ 9) + 4)
        (epsg := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold cG3 cD1; norm_num) (by unfold cD2; norm_num) eg).congr rfl
        (fun c j ↦ addA_one_zero _ _ c j) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      gq5b := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5bg (nu1 := 60) (nu2 := 6 + 9 * (0)) (be1 := 40 - 16 * (0)) (be2 := 0)
        (Rn := 60 * (10604999 / 10 ^ 9) + (6 + 9 * (0)))
        (Rb := (40 - 16 * (0)) * (98527497 / 10 ^ 9)) (epsg := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold cD2; norm_num) (by unfold cD1; norm_num)
        eg).congr rfl (fun _ _ ↦ rfl) rfl (fun c j ↦ addA_smulA_zero _ _ _ c j)
        (fun _ _ ↦ rfl)
      gq5c := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5cg (nu1 := 36) (nu2 := 6 + 6 * (0)) (be1 := 24 - 12 * (0)) (be2 := 0)
        (Rn := 36 * (10604999 / 10 ^ 9) + (6 + 6 * (0)))
        (Rb := (24 - 12 * (0)) * (98527497 / 10 ^ 9)) (epsg := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold cD2; norm_num) (by unfold cD1; norm_num)
        eg).congr rfl (fun _ _ ↦ rfl) rfl (fun c j ↦ addA_smulA_zero _ _ _ c j)
        (fun _ _ ↦ rfl)
      gq5a := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5ag (nu1 := 1) (nu2 := 0) (be1 := 27) (be2 := 20)
        (Rn := 16 * (98527497 / 10 ^ 9) + 20 * (1689148 / 10 ^ 9)) (Rb := 27 * (10604999 / 10 ^ 9) +
            20)
        (epsg := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold cD1 cG3; norm_num) (by unfold cD2; norm_num) eg).congr rfl
        (fun c j ↦ addA_one_zero _ _ c j) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      g5 := (gSys_of_G2OK g _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ et0 et1 et2
        h5g (nu1 := 1) (nu2 := 0) (be1 := 1) (be2 := 0)
        (Rn := 5 * (10107815 / 10 ^ 9) + 3 * (10604999 / 10 ^ 9) + 0)
        (Rb := 12 * (1689148 / 10 ^ 9) + 12 * (98527497 / 10 ^ 9)) (epsg := 1 / 4) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by unfold cG4 cD2; norm_num)
        (by unfold cG3 cD1; norm_num) eg).congr rfl (fun c j ↦ addA_one_zero _ _ c j) rfl
        (fun c j ↦ addA_one_zero _ _ c j) (fun _ _ ↦ rfl) }

set_option maxRecDepth 8000 in
/-- **The density of `X` at a link of the weight cut at the spin one on the window**:
at most `98527497 / 10⁹`. -/
theorem dens_X_H {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) : Dens (h2P β) g X (98527497 / 10 ^ 9) := by
  have hfn : ∀ x : Vec × ℝ, chainH.adm x → chainH.flat x → chainH.flat (chainH.nxt x) :=
    fun _ _ hf ↦ flatV_nxV_of_flatV (0) hf
  have hfb : ∀ x : Vec × ℝ, chainH.adm x → chainH.flat x → chainH.flat (chainH.brn x) :=
    fun _ _ hf ↦ flatV_bkV_of_flatV (0) hf
  have hQ0 : SNN (h2P β) := snn_h2P_window hβ1 hβ2
  have hQ1 : SNN (h2P β - 1) := snn_h2P_sub_one' hβ1 hβ2
  have hsa : ∀ x : Vec × ℝ, seaH β x → chainH.adm x := fun _ h ↦ seaH_adm hβ1 hβ2 h
  have hsn : ∀ x : Vec × ℝ, seaH β x → seaH β (chainH.nxt x) := fun _ h ↦ seaH_nxt hβ1 hβ2 h
  have hsb : ∀ x : Vec × ℝ, seaH β x → seaH β (chainH.brn x) := fun _ h ↦ seaH_brn hβ1 hβ2 h
  have hm0 : ∀ x : Vec × ℝ, seaH β x → 0 ≤ x.2 := fun _ h ↦ seaH_ml_nonneg h
  have hdom : ∀ x : Vec × ℝ, seaH β x → SNN (C x.2 * h2P β - chainH.poly x) :=
    fun _ h ↦ seaH_dom hβ1 hβ2 h
  have hmn : ∀ x : Vec × ℝ, seaH β x → (chainH.nxt x).2 ≤ 3267 / 10000 * x.2 :=
    fun x _ ↦ le_of_eq (seaH_ml_nxt x)
  have hbf : ∀ x : Vec × ℝ, seaH β x → chainH.flat (chainH.brn x) :=
    fun _ h ↦ seaH_brn_flat hβ1 hβ2 h
  have hmbX : ∀ x : Vec × ℝ, seaH β x → (chainH.brn x).2 ≤ 0 := fun x _ ↦ le_of_eq (seaH_ml_brn x)
  intro V
  exact linkPP_X_le_cut chainH hfn hfb (h2P β) hQ0 hQ1 (seaH β) (fun p : Vec × ℝ ↦ p.2) hsa hsn hsb
      hm0
    hdom hmn hmbX hbf (seaH_start β) rfl (chainH_poly_start β) chainH_adm_one chainH_poly_one
        chainH_flat_one g V

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the start of the spin one with the chain of the vectors and the tables of the kernel
/-- **The density of the spin one at a link of the weight cut at the spin one on the
window**: at most `10604999 / 10⁹`. -/
theorem dens_two_H {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) : Dens (h2P β) g (sP 2) (10604999 / 10 ^ 9) := by
  have hfn : ∀ x : Vec × ℝ, chainH.adm x → chainH.flat x → chainH.flat (chainH.nxt x) :=
    fun _ _ hf ↦ flatV_nxV_of_flatV (0) hf
  have hfb : ∀ x : Vec × ℝ, chainH.adm x → chainH.flat x → chainH.flat (chainH.brn x) :=
    fun _ _ hf ↦ flatV_bkV_of_flatV (0) hf
  have hQ0 : SNN (h2P β) := snn_h2P_window hβ1 hβ2
  have hQ1 : SNN (h2P β - 1) := snn_h2P_sub_one' hβ1 hβ2
  have hsa : ∀ x : Vec × ℝ, seaH β x → chainH.adm x := fun _ h ↦ seaH_adm hβ1 hβ2 h
  have hsn : ∀ x : Vec × ℝ, seaH β x → seaH β (chainH.nxt x) := fun _ h ↦ seaH_nxt hβ1 hβ2 h
  have hsb : ∀ x : Vec × ℝ, seaH β x → seaH β (chainH.brn x) := fun _ h ↦ seaH_brn hβ1 hβ2 h
  have hm0 : ∀ x : Vec × ℝ, seaH β x → 0 ≤ x.2 := fun _ h ↦ seaH_ml_nonneg h
  have hdom : ∀ x : Vec × ℝ, seaH β x → SNN (C x.2 * h2P β - chainH.poly x) :=
    fun _ h ↦ seaH_dom hβ1 hβ2 h
  have hmn : ∀ x : Vec × ℝ, seaH β x → (chainH.nxt x).2 ≤ 3267 / 10000 * x.2 :=
    fun x _ ↦ le_of_eq (seaH_ml_nxt x)
  have hbf : ∀ x : Vec × ℝ, seaH β x → chainH.flat (chainH.brn x) :=
    fun _ h ↦ seaH_brn_flat hβ1 hβ2 h
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1) := by
    intro i hi
    have hat := Finset.mem_of_mem_erase hi
    unfold atS at hat
    exact no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  have hθ0 : (0 : ℝ) ≤ 0 := by norm_num
  have hθ1 : (0 : ℝ) ≤ 1 := by norm_num
  have hl0 : (0 : ℝ) ≤ 0 := by norm_num
  have heps : (0 : ℝ) ≤ 0 * (4 - 0) := by norm_num
  have hepsg : (1 : ℝ) ≤ 1 / 4 * (4 - 0) := by norm_num
  have hmb : ∀ x : Vec × ℝ, seaH β x → (chainH.brn x).2 ≤ 0 * x.2 := fun x _ ↦ le_of_eq
      ((seaH_ml_brn x).trans (zero_mul x.2).symm)
  have hadm : ∀ (d : Desc) (m : ℝ), validD d → chainH.adm (vecD (0) d, m) :=
    fun d _ hd ↦ nonneg_vecD hθ0 d hd
  have hpoly : ∀ (d : Desc) (m : ℝ), chainH.poly (vecD (0) d, m) = polyD (0) d :=
    fun d _ ↦ polyV_vecD (0) d
  have hnxt : ∀ (d : Desc) (m : ℝ), validD d →
      chainH.nxt (vecD (0) d, m) = (vecD (0) (nxD (0) d), 3267 / 10000 * m) := by
    intro d m hd
    change (nxV (0) (vecD (0) d), 3267 / 10000 * m) = _
    rw [nxV_vecD (θ := 0) hθ0 (by norm_num) d hd]
  have hbrn : ∀ (d : Desc) (m : ℝ), validD d →
      chainH.brn (vecD (0) d, m) = (vecD (0) (brD (0) d), 0 * m) := by
    intro d m hd
    change (bkV (0) (vecD (0) d), 0 * m) = _
    rw [bkV_vecD (θ := 0) hθ0 hθ1 d hd]
  have hflat : ∀ c m : ℝ, chainH.flat (vecD (0) (Desc.flat c), m) :=
    fun c _ ↦ flatV_vecD_flat (0) c
  have hvn := u0_nonneg (boxH_cJ hβ1 hβ2)
  have hq0 : 0 ≤ (h0 β).a1 := And.left (And.right hvn)
  have hR0 : SNN (polyV (rV (h0 β))) := snn_rV hvn
  have hsplit : h2P β = C (chainH.sc (h0 β, 1)) + C (h0 β).a1 * X + polyV (rV (h0 β)) :=
    (h2P_eq_polyV β).trans (polyV_split (h0 β))
  have hx2 : SNN (X * derivative (h2P β) -
      (C (h0 β).a1 * X + polyV (rV (h0 β)) + polyV (rV (h0 β)))) := by
    rw [h2P_eq_polyV β]
    exact snn_X_mul_der_sub_split hvn
  have hA1 : ∀ i j : Link3D M4,
      AD (potsH g (rotc g.2.val (mcode (far g) i))) (Desc.one 1) g.1 j =
        pot g (cP1 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (cP1 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  exact dens_spin_one_of_start hloop chainH hθ0 hθ1 hfn hfb (h2P β) hQ0 hQ1 g hB (seaH β)
    (fun p : Vec × ℝ ↦ p.2) hsa hsn hsb hm0 hdom hl0 heps hepsg hmn hmb hbf
    (fun (d : Desc) (m : ℝ) ↦ ((vecD (0) d, m) : Vec × ℝ)) hadm hpoly hnxt hbrn hflat
    (seaH_start β) rfl (chainH_poly_start β) (seaH_der hβ1 hβ2) (chainH_poly_der β) hq0 hR0 hsplit
        hx2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dens_X_H hβ1 hβ2 g) (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i)))
    (fun _ hi ↦ cert_H g hi)
    (sumErase_AD_le g cP1 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) (Desc.one 1)
      hA1)
    (stage_num_one (bn := 3267) (bd := 10000) (e2n := 1) (e2d := 15)
      (S := pairs g.2.val cP1) (D2n := cD2) (b := 3267 / 10000) (Kr := 15 - 3 * (0))
      (D := 10604999 / 10 ^ 9) (by norm_num) (by norm_num) (cut_starts g.2.val g.2.isLt).2.1
      (by norm_num) (by norm_num) (by unfold cD2; norm_num))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the start of every spin with the chain of the vectors
/-- **The density of a spin from three halves at a link of the weight cut at the spin one
on the window**, from the densities of the spins under it, the nineteen inequalities of the
potentials and the number of its start. -/
theorem dens_stage_H {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {D1 D2 D3 D4 D5 : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3)
    (h4 : 0 ≤ D4) (h5 : 0 ≤ D5) {n : ℕ} (hn : 1 ≤ n)
    (hD1 : 1 ≤ n + 1 → Dens (h2P β) g X D1) (hD2 : 2 ≤ n + 1 → Dens (h2P β) g (sP 2) D2)
    (hD3 : 3 ≤ n + 1 → Dens (h2P β) g (sP 3) D3) (hD4 : 4 ≤ n + 1 → Dens (h2P β) g (sP 4) D4)
    (hD5 : 5 ≤ n + 1 → Dens (h2P β) g (sP 5) D5) (dtop : Desc) (hdv : validD dtop)
    (hdh : heightD dtop ≤ n + 1) (hdp : polyD (0) dtop = sP (n + 1))
    (W : Link3D M4 → Pots M4)
    (hW : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      Cert g (oth (far g) i) (3267 / 10000) (0) (0) (1 / 4) (0) D1 D2 D3 D4 D5 (W i))
    {SA SP Dn : ℝ}
    (hSA : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ atS Finset.univ g.1,
      AD (W i) dtop g.1 j ≤ SA)
    (hSP : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
      AD (W i) dtop g.1 j ≤ SP)
    (hnum : ((n : ℝ) - 1 + 0) * (3267 / 10000 * (1 / (4 - 0) * SA)) + 3267 / 10000 * SP ≤
      ((n : ℝ) + 2) * ((n : ℝ) + 5) * Dn) :
    Dens (h2P β) g (sP (n + 2)) Dn := by
  have hfn : ∀ x : Vec × ℝ, chainH.adm x → chainH.flat x → chainH.flat (chainH.nxt x) :=
    fun _ _ hf ↦ flatV_nxV_of_flatV (0) hf
  have hfb : ∀ x : Vec × ℝ, chainH.adm x → chainH.flat x → chainH.flat (chainH.brn x) :=
    fun _ _ hf ↦ flatV_bkV_of_flatV (0) hf
  have hQ0 : SNN (h2P β) := snn_h2P_window hβ1 hβ2
  have hQ1 : SNN (h2P β - 1) := snn_h2P_sub_one' hβ1 hβ2
  have hsa : ∀ x : Vec × ℝ, seaH β x → chainH.adm x := fun _ h ↦ seaH_adm hβ1 hβ2 h
  have hsn : ∀ x : Vec × ℝ, seaH β x → seaH β (chainH.nxt x) := fun _ h ↦ seaH_nxt hβ1 hβ2 h
  have hsb : ∀ x : Vec × ℝ, seaH β x → seaH β (chainH.brn x) := fun _ h ↦ seaH_brn hβ1 hβ2 h
  have hm0 : ∀ x : Vec × ℝ, seaH β x → 0 ≤ x.2 := fun _ h ↦ seaH_ml_nonneg h
  have hdom : ∀ x : Vec × ℝ, seaH β x → SNN (C x.2 * h2P β - chainH.poly x) :=
    fun _ h ↦ seaH_dom hβ1 hβ2 h
  have hmn : ∀ x : Vec × ℝ, seaH β x → (chainH.nxt x).2 ≤ 3267 / 10000 * x.2 :=
    fun x _ ↦ le_of_eq (seaH_ml_nxt x)
  have hbf : ∀ x : Vec × ℝ, seaH β x → chainH.flat (chainH.brn x) :=
    fun _ h ↦ seaH_brn_flat hβ1 hβ2 h
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1) := by
    intro i hi
    have hat := Finset.mem_of_mem_erase hi
    unfold atS at hat
    exact no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  have hθ0 : (0 : ℝ) ≤ 0 := by norm_num
  have hθ1 : (0 : ℝ) ≤ 1 := by norm_num
  have hl0 : (0 : ℝ) ≤ 0 := by norm_num
  have heps : (0 : ℝ) ≤ 0 * (4 - 0) := by norm_num
  have hepsg : (1 : ℝ) ≤ 1 / 4 * (4 - 0) := by norm_num
  have hmb : ∀ x : Vec × ℝ, seaH β x → (chainH.brn x).2 ≤ 0 * x.2 := fun x _ ↦ le_of_eq
      ((seaH_ml_brn x).trans (zero_mul x.2).symm)
  have hadm : ∀ (d : Desc) (m : ℝ), validD d → chainH.adm (vecD (0) d, m) :=
    fun d _ hd ↦ nonneg_vecD hθ0 d hd
  have hpoly : ∀ (d : Desc) (m : ℝ), chainH.poly (vecD (0) d, m) = polyD (0) d :=
    fun d _ ↦ polyV_vecD (0) d
  have hnxt : ∀ (d : Desc) (m : ℝ), validD d →
      chainH.nxt (vecD (0) d, m) = (vecD (0) (nxD (0) d), 3267 / 10000 * m) := by
    intro d m hd
    change (nxV (0) (vecD (0) d), 3267 / 10000 * m) = _
    rw [nxV_vecD (θ := 0) hθ0 (by norm_num) d hd]
  have hbrn : ∀ (d : Desc) (m : ℝ), validD d →
      chainH.brn (vecD (0) d, m) = (vecD (0) (brD (0) d), 0 * m) := by
    intro d m hd
    change (bkV (0) (vecD (0) d), 0 * m) = _
    rw [bkV_vecD (θ := 0) hθ0 hθ1 d hd]
  have hflat : ∀ c m : ℝ, chainH.flat (vecD (0) (Desc.flat c), m) :=
    fun c _ ↦ flatV_vecD_flat (0) c
  have hfar : SNN (X * derivative (h2P β) - (h2P β - C (chainH.sc (h0 β, 1)))) :=
    snn_far_h2P hβ1 hβ2
  exact dens_spin_of_start hloop chainH hθ0 hθ1 hfn hfb (h2P β) hQ0 hQ1 g hB (seaH β)
    (fun p : Vec × ℝ ↦ p.2) hsa hsn hsb hm0 hdom hl0 heps hepsg hmn hmb hbf
    (fun (d : Desc) (m : ℝ) ↦ ((vecD (0) d, m) : Vec × ℝ)) hadm hpoly hnxt hbrn hflat
    (seaH_start β) rfl (chainH_poly_start β) (seaH_der hβ1 hβ2) (chainH_poly_der β) hfar h1 h2 h3 h4
        h5 hn hD1
    hD2 hD3 hD4 hD5 dtop hdv hdh hdp W hW hSA hSP hnum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- four starts with the numbers of the kernel
/-- **THE DENSITIES OF THE SPINS FROM THREE HALVES TO THREE at a link of
the weight cut at the spin one on the window**: at most `1689148 / 10⁹`, `10107815 / 10⁹`,
`32256143 / 10⁹` and `95502197 / 10⁹`. -/
theorem densities_H {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) :
    Dens (h2P β) g (sP 3) (1689148 / 10 ^ 9) ∧ Dens (h2P β) g (sP 4) (10107815 / 10 ^ 9) ∧
      Dens (h2P β) g (sP 5) (32256143 / 10 ^ 9) ∧ Dens (h2P β) g (sP 6) (95502197 / 10 ^ 9) := by
  have dX := dens_X_H hβ1 hβ2 g
  have d2 := dens_two_H hβ1 hβ2 g
  have hW : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      Cert g (oth (far g) i) (3267 / 10000) (0) (0) (1 / 4) (0) (98527497 / 10 ^ 9)
        (10604999 / 10 ^ 9) (1689148 / 10 ^ 9) (10107815 / 10 ^ 9) (32256143 / 10 ^ 9)
        (potsH g (rotc g.2.val (mcode (far g) i))) := fun _ hi ↦ cert_H g hi
  have hn1 : (0 : ℝ) ≤ 98527497 / 10 ^ 9 := by norm_num
  have hn2 : (0 : ℝ) ≤ 10604999 / 10 ^ 9 := by norm_num
  have hn3 : (0 : ℝ) ≤ 1689148 / 10 ^ 9 := by norm_num
  have hn4 : (0 : ℝ) ≤ 10107815 / 10 ^ 9 := by norm_num
  have hn5 : (0 : ℝ) ≤ 32256143 / 10 ^ 9 := by norm_num
  have hv2 : validD (Desc.two 1 0) := (⟨zero_le_one, le_refl 0⟩ : (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0)
  have hv3 : validD (Desc.three 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hv4 : validD (Desc.four 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hv5 : validD (Desc.five 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hp2 : polyD (0) (Desc.two 1 0) = sP (1 + 1) := by
    change C (1 : ℝ) * sP 2 + C 0 = sP 2
    rw [C_1, one_mul, C_0, add_zero]
  have hp3 : polyD (0) (Desc.three 1) = sP (2 + 1) := by
    change C (1 : ℝ) * sP 3 = sP 3
    rw [C_1, one_mul]
  have hp4 : polyD (0) (Desc.four 1) = sP (3 + 1) := by
    change C (1 : ℝ) * sP 4 = sP 4
    rw [C_1, one_mul]
  have hp5 : polyD (0) (Desc.five 1) = sP (4 + 1) := by
    change C (1 : ℝ) * sP 5 = sP 5
    rw [C_1, one_mul]
  have hA2 : ∀ i j : Link3D M4,
      AD (potsH g (rotc g.2.val (mcode (far g) i))) (Desc.two 1 0) g.1 j =
        pot g (cP2 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (cP2 (rotc g.2.val (mcode (far g) i))) g.1 j +
      0 * pot g (cP0 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    ring
  have hA3 : ∀ i j : Link3D M4,
      AD (potsH g (rotc g.2.val (mcode (far g) i))) (Desc.three 1) g.1 j =
        pot g (cP3 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (cP3 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  have hA4 : ∀ i j : Link3D M4,
      AD (potsH g (rotc g.2.val (mcode (far g) i))) (Desc.four 1) g.1 j =
        pot g (cP4 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (cP4 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  have hA5 : ∀ i j : Link3D M4,
      AD (potsH g (rotc g.2.val (mcode (far g) i))) (Desc.five 1) g.1 j =
        pot g (cP5 (rotc g.2.val (mcode (far g) i))) g.1 j := by
    intro i j
    change (1 : ℝ) * pot g (cP5 (rotc g.2.val (mcode (far g) i))) g.1 j = _
    exact one_mul _
  have d3 : Dens (h2P β) g (sP 3) (1689148 / 10 ^ 9) :=
    dens_stage_H hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 1) (le_refl 1) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun h ↦ absurd h (by norm_num)) (fun h ↦ absurd h (by norm_num))
      (fun h ↦ absurd h (by norm_num)) (Desc.two 1 0) hv2 (le_refl 2) hp2
      (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g cP2 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) (Desc.two 1 0)
        hA2)
      (sumErase_AD_le g cP2 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i)))
        (Desc.two 1 0) hA2)
      (stage_num (bn := 3267) (bd := 10000) (i4n := 1) (i4d := 4) (cFn := 0)
        (cFd := 1) (K := 18) (SA := pairsAll g.2.val cP2) (SP := pairs g.2.val cP2)
        (Dn := cG3) (cF := ((1 : ℕ) : ℝ) - 1 + 0) (b := 3267 / 10000) (i4 := 1 / (4 - 0))
        (Kr := (((1 : ℕ) : ℝ) + 2) * (((1 : ℕ) : ℝ) + 5)) (D := 1689148 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (cut_start3 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold cG3; norm_num))
  have d4 : Dens (h2P β) g (sP 4) (10107815 / 10 ^ 9) :=
    dens_stage_H hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 2) (by norm_num) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun _ ↦ d3) (fun h ↦ absurd h (by norm_num))
      (fun h ↦ absurd h (by norm_num)) (Desc.three 1) hv3 (le_refl 3) hp3
      (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g cP3 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) (Desc.three 1)
        hA3)
      (sumErase_AD_le g cP3 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i)))
        (Desc.three 1) hA3)
      (stage_num (bn := 3267) (bd := 10000) (i4n := 1) (i4d := 4) (cFn := 1)
        (cFd := 1) (K := 28) (SA := pairsAll g.2.val cP3) (SP := pairs g.2.val cP3)
        (Dn := cG4) (cF := ((2 : ℕ) : ℝ) - 1 + 0) (b := 3267 / 10000) (i4 := 1 / (4 - 0))
        (Kr := (((2 : ℕ) : ℝ) + 2) * (((2 : ℕ) : ℝ) + 5)) (D := 10107815 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (cut_start4 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold cG4; norm_num))
  have d5 : Dens (h2P β) g (sP 5) (32256143 / 10 ^ 9) :=
    dens_stage_H hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 3) (by norm_num) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun _ ↦ d3) (fun _ ↦ d4) (fun h ↦ absurd h (by norm_num)) (Desc.four 1)
      hv4 (le_refl 4) hp4 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g cP4 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) (Desc.four 1)
        hA4)
      (sumErase_AD_le g cP4 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i)))
        (Desc.four 1) hA4)
      (stage_num (bn := 3267) (bd := 10000) (i4n := 1) (i4d := 4) (cFn := 2)
        (cFd := 1) (K := 40) (SA := pairsAll g.2.val cP4) (SP := pairs g.2.val cP4)
        (Dn := cG5) (cF := ((3 : ℕ) : ℝ) - 1 + 0) (b := 3267 / 10000) (i4 := 1 / (4 - 0))
        (Kr := (((3 : ℕ) : ℝ) + 2) * (((3 : ℕ) : ℝ) + 5)) (D := 32256143 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (cut_start5 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold cG5; norm_num))
  have d6 : Dens (h2P β) g (sP 6) (95502197 / 10 ^ 9) :=
    dens_stage_H hβ1 hβ2 g hn1 hn2 hn3 hn4 hn5 (n := 4) (by norm_num) (fun _ ↦ dX)
      (fun _ ↦ d2) (fun _ ↦ d3) (fun _ ↦ d4) (fun _ ↦ d5) (Desc.five 1) hv5 (le_refl 5) hp5
      (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) hW
      (sumAll_AD_le g cP5 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i))) (Desc.five 1)
        hA5)
      (sumErase_AD_le g cP5 (fun i ↦ potsH g (rotc g.2.val (mcode (far g) i)))
        (Desc.five 1) hA5)
      (stage_num (bn := 3267) (bd := 10000) (i4n := 1) (i4d := 4) (cFn := 3)
        (cFd := 1) (K := 54) (SA := pairsAll g.2.val cP5) (SP := pairs g.2.val cP5)
        (Dn := cG6) (cF := ((4 : ℕ) : ℝ) - 1 + 0) (b := 3267 / 10000) (i4 := 1 / (4 - 0))
        (Kr := (((4 : ℕ) : ℝ) + 2) * (((4 : ℕ) : ℝ) + 5)) (D := 95502197 / 10 ^ 9) (by norm_num)
        (by norm_num) (by norm_num) (cut_start6 g.2.val g.2.isLt) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by unfold cG6; norm_num))
  exact ⟨d3, d4, d5, d6⟩

/-! ## Section 4. The first rung -/

section Rung

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung

set_option maxHeartbeats 1000000 in
-- two inequalities of rational numbers with sixteen digits by `norm_num`
/-- **THE FIRST RUNG OF SU(2) FROM `1/10`, WITH NO HYPOTHESIS.** The coupling of the two-loop
step from `1/10` is a cold coupling, and for all large `M` the swap defect at `1/10` on the side
`M` is at most `1/700` and the swap defect at the step on the side `2 M` is at most that plus
`1/700`. -/
theorem su2_first_rung_from_tenth :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 := by
  exact su2_first_rung_from_tenth_of_densities (F₃ := 2465575 / 10 ^ 9)
    (F₄ := 12637499 / 10 ^ 9) (F₅ := 38296864 / 10 ^ 9) (F₆ := 112436785 / 10 ^ 9)
    (K₃ := 1689148 / 10 ^ 9) (K₄ := 10107815 / 10 ^ 9) (K₅ := 32256143 / 10 ^ 9)
    (K₆ := 95502197 / 10 ^ 9)
    (ΔF := 192 * (57781 / 10000000 * (2465575 / 10 ^ 9) + 47441 / 100000000 * (12637499 / 10 ^ 9) +
        31186 / 1000000000 * (38296864 / 10 ^ 9) + 17097 / 10000000000 * (112436785 / 10 ^ 9)))
    (ΔK := 192 * (57781 / 10000000 * (1689148 / 10 ^ 9) + 47441 / 100000000 * (10107815 / 10 ^ 9) +
        31186 / 1000000000 * (32256143 / 10 ^ 9) + 17097 / 10000000000 * (95502197 / 10 ^ 9)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (le_refl _) (le_refl _) (by norm_num) (by norm_num)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (wP β) (sP 3) e (densities_W h1 h2 e).1)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (wP β) (sP 4) e (densities_W h1 h2 e).2.1)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (wP β) (sP 5) e (densities_W h1 h2 e).2.2.1)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (wP β) (sP 6) e (densities_W h1 h2 e).2.2.2)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (h2P β) (sP 3) e (densities_H h1 h2 e).1)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (h2P β) (sP 4) e (densities_H h1 h2 e).2.1)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (h2P β) (sP 5) e (densities_H h1 h2 e).2.2.1)
    (fun β h1 h2 e ↦ wmean_le_of_pointwise (h2P β) (sP 6) e (densities_H h1 h2 e).2.2.2)

end Rung

end

end Aperanton.FirstRungFromTheDensitiesOfTheTwoSeas4D
