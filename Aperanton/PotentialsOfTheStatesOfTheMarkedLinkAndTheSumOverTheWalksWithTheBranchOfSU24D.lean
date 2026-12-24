/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DensityOfTheSpinOneHalfAtALinkOfASeaOfSU2ByThePotentialOfTheWalksWithTheBranch4D
import Aperanton.DescriptorsOfTheStatesOfTheMarkedLinkUnderTheLoweredStepOfABondOfSU24D
import Aperanton.NumbersOfThePhasesOfTheMarkedLinksFromTablesAndTheDensityOfXAtALinkOfTheSea4D

/-!
# Potentials of the states of the marked link, and the sum over the walks with the branch

Namespace `Aperanton.PotentialsOfTheStatesOfTheMarkedLink4D`.

A bond of SU(2) walks through a sea in which one link `g` is marked. The member of `g` runs
through the ten kinds of state of the module of the descriptors (`Desc`), each a kind with its
scales. Here the potential of numbers of every state is put together from ten potentials, one
for each kind at the scale one, and the bound of the sum over the walks with the branch by a
potential of numbers is read for every state.

* `Dens Q0 g Q r`: the integral of the family of the sea `Q0` with the polynomial `Q` at `g` is
  at most `r` times the integral of the family of the sea, at every field. `Dens.add`,
  `Dens.smul`, `dens_const`: sums, multiples that are not negative, constants.
* `smulA`, `addA`: a multiple and a sum of potentials (`addA_smulA_zero`, `addA_one_zero`).
  `SeaSys g a b eps lamc R A`: the system of the steps of the sea for the potential `A` with
  the density `R` and the target `a`;
  `GSys g a epsg Rn An Rb Ab A`: the system of the two steps through `g`, with the density and
  the potential of the state that goes on (`Rn`, `An`) and of the state of the branch (`Rb`,
  `Ab`). `SeaSys.smul`, `SeaSys.add`, `GSys.smul`, `GSys.congr`, `GSys.mono_A`,
  `GSys.of_noBranch`.
* `Pots`, `AD`, `RD`, `Cert`: ten potentials, the potential and the density of a state, and the
  nineteen inequalities of the ten potentials (ten of the sea, nine at `g`).
* `dens_polyD`: the density of the polynomial of a state from the densities of the spins up to
  its height. `seaSys_AD`, `gSys_AD`: the systems of every state from the nineteen.
* `brSum_le_AD`: THE STATEMENT. For a chain whose members at `g` are given by the descriptors
  (`mem d m`, with `K.nxt (mem d m) = mem (nxD θ d) (bm m)`, `K.brn (mem d m) =
  mem (brD θ d) (lm m)`), a state `st` with `st g = mem d m`, `d` of scales that are not
  negative and of height at most `k`, and the densities of the spins up to `k / 2`: the sum
  over the walks with the branch is at most `seaWt g ml st · AD W d c i` times the integral of
  the family of the sea.
* `seaWt_start`, `stage_bounds`: the state of a start (the member `mem dtop 1` at `g`, the
  member `xd` of the derivative of the sea at one link `i`, the sea elsewhere): the bond at a
  site other than its first site is at most `1 / (4 − θ) · ml xd ·` the sum of the potential
  over the links at the site, and the lowered net arrival through a link `j` is at most
  `ml xd ·` the potential at `j`, both times the integral of the family of the sea.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no number is chosen here. The scales enter
linearly: the potential of `a e_3` is `a` times the potential of `e_3`, and the state
`a e_2 + c e_0` has the potential `a P_2 + c P_0`.

THE CONTROLS: the system at `g` is asked of the states that are not constants only; for the
state `a e_2 + c e_0` the system at `g` is that of `a e_2` (the constant has no derivative), and
its potential is the larger `a P_2 + c P_0`, which the steps of the sea ask.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the densities of the spins from one
to three at a link of the full sea and of the sea cut at the spin one, by the starts of the
spins and the tables that the kernel has checked.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.PotentialsOfTheStatesOfTheMarkedLink4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NumbersOfThePhasesFromTables4D (linkPP_update_add linkPP_update_smul)
open Aperanton.LoweredNetArrival4D
open Aperanton.SumOverTheWalksWithTheBranch4D
open Aperanton.BranchSumByAPotentialOfNumbers4D
open Aperanton.DensityOfTheSpinOneHalfAtALink4D
open Aperanton.StatesOfTheMarkedLink4D

noncomputable section

/-! ## Section 1. Densities at the marked link -/

/-- **The density of a polynomial at the marked link.** The integral of the family of the sea
with `Q` at `g` is at most `r` times the integral of the family of the sea, at every field. -/
def Dens {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (Q0 : ℝ[X]) (g : Link3D M) (Q : ℝ[X]) (r : ℝ) :
    Prop :=
  ∀ V : Link3D M → SU2Group,
    linkPP (Function.update (fun _ : Link3D M ↦ Q0) g Q) V ≤
      r * linkPP (fun _ : Link3D M ↦ Q0) V

theorem Dens.add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {Q0 : ℝ[X]} {g : Link3D M}
    {Q Q' : ℝ[X]} {r r' : ℝ} (h : Dens Q0 g Q r) (h' : Dens Q0 g Q' r') :
    Dens Q0 g (Q + Q') (r + r') := by
  intro V
  rw [linkPP_update_add, add_mul]
  exact add_le_add (h V) (h' V)

theorem Dens.smul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {Q0 : ℝ[X]} {g : Link3D M}
    {Q : ℝ[X]} {r : ℝ} (h : Dens Q0 g Q r) {x : ℝ} (hx : 0 ≤ x) :
    Dens Q0 g (C x * Q) (x * r) := by
  intro V
  rw [linkPP_update_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h V) hx

theorem Dens.of_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {Q0 : ℝ[X]} {g : Link3D M}
    {Q Q' : ℝ[X]} {r r' : ℝ} (h : Dens Q0 g Q r) (hQ : Q = Q') (hr : r = r') :
    Dens Q0 g Q' r' := by
  subst hQ hr
  exact h

/-- The density of a constant that is not negative, in a sea that is at least `1` in the order
of the cone. -/
theorem dens_const {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {Q0 : ℝ[X]} (hQ0 : SNN Q0)
    (hQ1 : SNN (Q0 - 1)) (g : Link3D M) {c : ℝ} (hc : 0 ≤ c) : Dens Q0 g (C c) c := by
  intro V
  have e : (C c : ℝ[X]) = C c * 1 := (mul_one _).symm
  rw [e, linkPP_update_smul]
  exact mul_le_mul_of_nonneg_left (linkPP_update_one_le hQ0 hQ1 g V) hc

/-! ## Section 2. Multiples and sums of potentials, and the two systems -/

/-- A multiple of a potential. -/
def smulA {M : Fin 3 → ℕ} (x : ℝ) (A : Site3D M → Link3D M → ℝ) (c : Site3D M)
    (i : Link3D M) : ℝ :=
  x * A c i

/-- The sum of two potentials. -/
def addA {M : Fin 3 → ℕ} (A B : Site3D M → Link3D M → ℝ) (c : Site3D M) (i : Link3D M) : ℝ :=
  A c i + B c i

/-- A multiple of a potential plus the zero multiple of another is the multiple. -/
theorem addA_smulA_zero {M : Fin 3 → ℕ} (x : ℝ) (A B : Site3D M → Link3D M → ℝ) (c : Site3D M)
    (i : Link3D M) : addA (smulA x A) (smulA 0 B) c i = smulA x A c i := by
  change x * A c i + 0 * B c i = x * A c i
  ring

/-- A potential at the scale one plus the zero multiple of another is the potential. -/
theorem addA_one_zero {M : Fin 3 → ℕ} (A B : Site3D M → Link3D M → ℝ) (c : Site3D M)
    (i : Link3D M) : addA (smulA 1 A) (smulA 0 B) c i = A c i := by
  change 1 * A c i + 0 * B c i = A c i
  ring

/-- **The system of the steps of the sea** for the potential `A` with the density `R` and the
target `a`. -/
def SeaSys {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (g : Link3D M) (a : Site3D M)
    (b eps lamc R : ℝ) (A : Site3D M → Link3D M → ℝ) : Prop :=
  ∀ (c : Site3D M) (i : Link3D M), i ∈ atS Finset.univ c → i ≠ g →
    (if oth c i = a then 4 * b * R else 0) +
        b / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, A (oth c i) k +
        eps * ∑ k ∈ (atS Finset.univ c).erase i, A c k +
        (if c = a then 2 * lamc * R else 0) ≤ A c i

/-- **The system of the two steps through the marked link**: `Rn`, `An` the density and the
potential of the state that goes on, `Rb`, `Ab` those of the state of the branch. -/
def GSys {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (g : Link3D M) (a : Site3D M) (epsg Rn : ℝ)
    (An : Site3D M → Link3D M → ℝ) (Rb : ℝ) (Ab A : Site3D M → Link3D M → ℝ) : Prop :=
  ∀ c : Site3D M, g ∈ atS Finset.univ c →
    (if oth c g = a then 4 * Rn else 0) +
        1 / 2 * ∑ k ∈ (atS Finset.univ (oth c g)).erase g, An (oth c g) k +
        (if c = a then 2 * Rb else 0) +
        epsg * ∑ k ∈ atS Finset.univ c, Ab c k ≤ A c g

theorem SeaSys.smul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {b eps lamc R : ℝ} {A : Site3D M → Link3D M → ℝ} (h : SeaSys g a b eps lamc R A) {x : ℝ}
    (hx : 0 ≤ x) : SeaSys g a b eps lamc (x * R) (smulA x A) := by
  intro c i hi hig
  have h0 := mul_le_mul_of_nonneg_left (h c i hi hig) hx
  have e1 : (if oth c i = a then 4 * b * (x * R) else 0) =
      x * (if oth c i = a then 4 * b * R else 0) := by
    split_ifs <;> ring
  have e2 : (if c = a then 2 * lamc * (x * R) else 0) =
      x * (if c = a then 2 * lamc * R else 0) := by
    split_ifs <;> ring
  have e3 : ∑ k ∈ (atS Finset.univ (oth c i)).erase i, smulA x A (oth c i) k =
      x * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, A (oth c i) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e4 : ∑ k ∈ (atS Finset.univ c).erase i, smulA x A c k =
      x * ∑ k ∈ (atS Finset.univ c).erase i, A c k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e5 : smulA x A c i = x * A c i := rfl
  rw [e1, e2, e3, e4, e5]
  linarith [h0]

theorem SeaSys.add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {b eps lamc R R' : ℝ} {A A' : Site3D M → Link3D M → ℝ} (h : SeaSys g a b eps lamc R A)
    (h' : SeaSys g a b eps lamc R' A') : SeaSys g a b eps lamc (R + R') (addA A A') := by
  intro c i hi hig
  have h0 := add_le_add (h c i hi hig) (h' c i hi hig)
  have e1 : (if oth c i = a then 4 * b * (R + R') else 0) =
      (if oth c i = a then 4 * b * R else 0) + (if oth c i = a then 4 * b * R' else 0) := by
    split_ifs <;> ring
  have e2 : (if c = a then 2 * lamc * (R + R') else 0) =
      (if c = a then 2 * lamc * R else 0) + (if c = a then 2 * lamc * R' else 0) := by
    split_ifs <;> ring
  have e3 : ∑ k ∈ (atS Finset.univ (oth c i)).erase i, addA A A' (oth c i) k =
      ∑ k ∈ (atS Finset.univ (oth c i)).erase i, A (oth c i) k +
        ∑ k ∈ (atS Finset.univ (oth c i)).erase i, A' (oth c i) k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e4 : ∑ k ∈ (atS Finset.univ c).erase i, addA A A' c k =
      ∑ k ∈ (atS Finset.univ c).erase i, A c k +
        ∑ k ∈ (atS Finset.univ c).erase i, A' c k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e5 : addA A A' c i = A c i + A' c i := rfl
  rw [e1, e2, e3, e4, e5]
  linarith [h0]

theorem SeaSys.congr_R {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {b eps lamc R R' : ℝ} {A : Site3D M → Link3D M → ℝ} (h : SeaSys g a b eps lamc R A)
    (e : R = R') : SeaSys g a b eps lamc R' A := by
  subst e
  exact h

theorem GSys.smul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {epsg Rn Rb : ℝ} {An Ab A : Site3D M → Link3D M → ℝ} (h : GSys g a epsg Rn An Rb Ab A)
    {x : ℝ} (hx : 0 ≤ x) :
    GSys g a epsg (x * Rn) (smulA x An) (x * Rb) (smulA x Ab) (smulA x A) := by
  intro c hc
  have h0 := mul_le_mul_of_nonneg_left (h c hc) hx
  have e1 : (if oth c g = a then 4 * (x * Rn) else 0) =
      x * (if oth c g = a then 4 * Rn else 0) := by
    split_ifs <;> ring
  have e2 : (if c = a then 2 * (x * Rb) else 0) = x * (if c = a then 2 * Rb else 0) := by
    split_ifs <;> ring
  have e3 : ∑ k ∈ (atS Finset.univ (oth c g)).erase g, smulA x An (oth c g) k =
      x * ∑ k ∈ (atS Finset.univ (oth c g)).erase g, An (oth c g) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e4 : ∑ k ∈ atS Finset.univ c, smulA x Ab c k = x * ∑ k ∈ atS Finset.univ c, Ab c k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e5 : smulA x A c g = x * A c g := rfl
  rw [e1, e2, e3, e4, e5]
  linarith [h0]

theorem GSys.congr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {epsg Rn Rn' Rb Rb' : ℝ} {An An' Ab Ab' A A' : Site3D M → Link3D M → ℝ}
    (h : GSys g a epsg Rn An Rb Ab A) (e1 : Rn = Rn') (e2 : ∀ c i, An c i = An' c i)
    (e3 : Rb = Rb') (e4 : ∀ c i, Ab c i = Ab' c i) (e5 : ∀ c i, A c i = A' c i) :
    GSys g a epsg Rn' An' Rb' Ab' A' := by
  have f2 : An = An' := funext fun c ↦ funext fun i ↦ e2 c i
  have f4 : Ab = Ab' := funext fun c ↦ funext fun i ↦ e4 c i
  have f5 : A = A' := funext fun c ↦ funext fun i ↦ e5 c i
  subst e1 e3 f2 f4 f5
  exact h

theorem GSys.mono_A {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {epsg Rn Rb : ℝ} {An Ab A A' : Site3D M → Link3D M → ℝ} (h : GSys g a epsg Rn An Rb Ab A)
    (hle : ∀ c i, A c i ≤ A' c i) : GSys g a epsg Rn An Rb Ab A' := by
  intro c hc
  exact le_trans (h c hc) (hle c g)

/-- **The system at the marked link of a state with no branch**, from the inequality of the
state that goes on alone. -/
theorem GSys.of_noBranch {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {Rn kap : ℝ} {A0 A : Site3D M → Link3D M → ℝ}
    (h : ∀ c : Site3D M, g ∈ atS Finset.univ c →
      (if oth c g = a then 4 * Rn else 0) +
          1 / 2 * (kap * ∑ k ∈ (atS Finset.univ (oth c g)).erase g, A0 (oth c g) k) ≤ A c g)
    (epsg : ℝ) (B : Site3D M → Link3D M → ℝ) :
    GSys g a epsg Rn (smulA kap A0) 0 (smulA 0 B) A := by
  intro c hc
  have h0 := h c hc
  have e1 : ∑ k ∈ (atS Finset.univ (oth c g)).erase g, smulA kap A0 (oth c g) k =
      kap * ∑ k ∈ (atS Finset.univ (oth c g)).erase g, A0 (oth c g) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have e2 : ∑ k ∈ atS Finset.univ c, smulA 0 B c k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ show (0 : ℝ) * B c k = 0 from zero_mul _
  have e3 : (if c = a then 2 * (0 : ℝ) else 0) = 0 := by
    rw [mul_zero, ite_self]
  rw [e1, e2, e3]
  linarith [h0]

/-! ## Section 3. The ten potentials, and the potential and the density of a state -/

/-- **Ten potentials**: one for each kind of state of the marked link at the scale one. -/
structure Pots (M : Fin 3 → ℕ) where
  /-- The potential with the constant `1` at the marked link. -/
  t0 : Site3D M → Link3D M → ℝ
  /-- The potential with the spin one half. -/
  t1 : Site3D M → Link3D M → ℝ
  /-- The potential with the spin one. -/
  t2 : Site3D M → Link3D M → ℝ
  /-- The potential with the spin three halves. -/
  t3 : Site3D M → Link3D M → ℝ
  /-- The potential with `4 e_3 + 2 e_1`. -/
  q4 : Site3D M → Link3D M → ℝ
  /-- The potential with the spin two. -/
  t4 : Site3D M → Link3D M → ℝ
  /-- The potential with `5 e_4 + 3 e_2 + θ e_0`. -/
  q5a : Site3D M → Link3D M → ℝ
  /-- The potential with `16 e_1 + 20 e_3`. -/
  q5b : Site3D M → Link3D M → ℝ
  /-- The potential with `12 e_3 + 12 e_1`. -/
  q5c : Site3D M → Link3D M → ℝ
  /-- The potential with the spin five halves. -/
  t5 : Site3D M → Link3D M → ℝ

/-- The potential of a state. -/
def AD {M : Fin 3 → ℕ} (W : Pots M) : Desc → Site3D M → Link3D M → ℝ
  | .flat c => smulA c W.t0
  | .one a => smulA a W.t1
  | .two a c => addA (smulA a W.t2) (smulA c W.t0)
  | .three a => smulA a W.t3
  | .fourN a => smulA a W.q4
  | .four a => smulA a W.t4
  | .fiveN a => smulA a W.q5a
  | .fiveNN a => smulA a W.q5b
  | .fiveB a => smulA a W.q5c
  | .five a => smulA a W.t5

/-- The density of a state, from the densities `D1`, …, `D5` of the spins one half to five
halves. -/
def RD (θ D1 D2 D3 D4 D5 : ℝ) : Desc → ℝ
  | .flat c => c
  | .one a => a * D1
  | .two a c => a * D2 + c
  | .three a => a * D3
  | .fourN a => a * (4 * D3 + 2 * D1)
  | .four a => a * D4
  | .fiveN a => a * (5 * D4 + 3 * D2 + θ)
  | .fiveNN a => a * (16 * D1 + 20 * D3)
  | .fiveB a => a * (12 * D3 + 12 * D1)
  | .five a => a * D5

/-- **The nineteen inequalities of ten potentials** for the target `a`: the ten potentials are
not negative; each satisfies the system of the steps of the sea with its density; the nine that
are not constants satisfy the system of the steps through the marked link. -/
structure Cert {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (g : Link3D M) (a : Site3D M)
    (b eps lamc epsg θ D1 D2 D3 D4 D5 : ℝ) (W : Pots M) : Prop where
  n0 : ∀ c i, 0 ≤ W.t0 c i
  n1 : ∀ c i, 0 ≤ W.t1 c i
  n2 : ∀ c i, 0 ≤ W.t2 c i
  n3 : ∀ c i, 0 ≤ W.t3 c i
  nq4 : ∀ c i, 0 ≤ W.q4 c i
  n4 : ∀ c i, 0 ≤ W.t4 c i
  nq5a : ∀ c i, 0 ≤ W.q5a c i
  nq5b : ∀ c i, 0 ≤ W.q5b c i
  nq5c : ∀ c i, 0 ≤ W.q5c c i
  n5 : ∀ c i, 0 ≤ W.t5 c i
  s0 : SeaSys g a b eps lamc 1 W.t0
  s1 : SeaSys g a b eps lamc D1 W.t1
  s2 : SeaSys g a b eps lamc D2 W.t2
  s3 : SeaSys g a b eps lamc D3 W.t3
  sq4 : SeaSys g a b eps lamc (4 * D3 + 2 * D1) W.q4
  s4 : SeaSys g a b eps lamc D4 W.t4
  sq5a : SeaSys g a b eps lamc (5 * D4 + 3 * D2 + θ) W.q5a
  sq5b : SeaSys g a b eps lamc (16 * D1 + 20 * D3) W.q5b
  sq5c : SeaSys g a b eps lamc (12 * D3 + 12 * D1) W.q5c
  s5 : SeaSys g a b eps lamc D5 W.t5
  g1 : GSys g a epsg (4 / (4 - θ)) (smulA (4 / (4 - θ)) W.t0) 0 (smulA 0 W.t0) W.t1
  g2 : GSys g a epsg (2 * D1) (smulA 2 W.t1) 0 (smulA 0 W.t0) W.t2
  g3 : GSys g a epsg (3 * D2 + θ) (addA (smulA 3 W.t2) (smulA θ W.t0)) (2 * D1)
    (smulA 2 W.t1) W.t3
  gq4 : GSys g a epsg (12 * D2 + 6 * θ) (addA (smulA 12 W.t2) (smulA (6 * θ) W.t0))
    ((8 - 2 * θ) * D1) (smulA (8 - 2 * θ) W.t1) W.q4
  g4 : GSys g a epsg (4 * D3 + 2 * D1) W.q4 (6 * D2 + 4)
    (addA (smulA 6 W.t2) (smulA 4 W.t0)) W.t4
  gq5b : GSys g a epsg (60 * D2 + (6 + 9 * θ))
    (addA (smulA 60 W.t2) (smulA (6 + 9 * θ) W.t0)) ((40 - 16 * θ) * D1)
    (smulA (40 - 16 * θ) W.t1) W.q5b
  gq5c : GSys g a epsg (36 * D2 + (6 + 6 * θ))
    (addA (smulA 36 W.t2) (smulA (6 + 6 * θ) W.t0)) ((24 - 12 * θ) * D1)
    (smulA (24 - 12 * θ) W.t1) W.q5c
  gq5a : GSys g a epsg (16 * D1 + 20 * D3) W.q5b (27 * D2 + 20)
    (addA (smulA 27 W.t2) (smulA 20 W.t0)) W.q5a
  g5 : GSys g a epsg (5 * D4 + 3 * D2 + θ) W.q5a (12 * D3 + 12 * D1) W.q5c W.t5

/-! ## Section 4. The density, the potential and the systems of every state -/

/-- The density of a state with scales that are not negative is not negative. -/
theorem RD_nonneg {θ D1 D2 D3 D4 D5 : ℝ} (hθ0 : 0 ≤ θ) (h1 : 0 ≤ D1) (h2 : 0 ≤ D2)
    (h3 : 0 ≤ D3) (h4 : 0 ≤ D4) (h5 : 0 ≤ D5) (d : Desc) (hd : validD d) :
    0 ≤ RD θ D1 D2 D3 D4 D5 d := by
  cases d with
  | flat c =>
    have hc : 0 ≤ c := hd
    exact hc
  | one a =>
    have ha : 0 ≤ a := hd
    exact mul_nonneg ha h1
  | two a c =>
    have ha : 0 ≤ a ∧ 0 ≤ c := hd
    exact add_nonneg (mul_nonneg ha.1 h2) ha.2
  | three a =>
    have ha : 0 ≤ a := hd
    exact mul_nonneg ha h3
  | fourN a =>
    have ha : 0 ≤ a := hd
    have hs : 0 ≤ 4 * D3 + 2 * D1 := by linarith [h1, h3]
    exact mul_nonneg ha hs
  | four a =>
    have ha : 0 ≤ a := hd
    exact mul_nonneg ha h4
  | fiveN a =>
    have ha : 0 ≤ a := hd
    have hs : 0 ≤ 5 * D4 + 3 * D2 + θ := by linarith [h2, h4, hθ0]
    exact mul_nonneg ha hs
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    have hs : 0 ≤ 16 * D1 + 20 * D3 := by linarith [h1, h3]
    exact mul_nonneg ha hs
  | fiveB a =>
    have ha : 0 ≤ a := hd
    have hs : 0 ≤ 12 * D3 + 12 * D1 := by linarith [h1, h3]
    exact mul_nonneg ha hs
  | five a =>
    have ha : 0 ≤ a := hd
    exact mul_nonneg ha h5

/-- The potential of a state with scales that are not negative is not negative. -/
theorem AD_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {b eps lamc epsg θ D1 D2 D3 D4 D5 : ℝ} {W : Pots M}
    (hW : Cert g a b eps lamc epsg θ D1 D2 D3 D4 D5 W) (d : Desc) (hd : validD d)
    (c : Site3D M) (i : Link3D M) : 0 ≤ AD W d c i := by
  cases d with
  | flat x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.n0 c i)
  | one x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.n1 c i)
  | two x y =>
    have hx : 0 ≤ x ∧ 0 ≤ y := hd
    exact add_nonneg (mul_nonneg hx.1 (hW.n2 c i)) (mul_nonneg hx.2 (hW.n0 c i))
  | three x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.n3 c i)
  | fourN x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.nq4 c i)
  | four x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.n4 c i)
  | fiveN x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.nq5a c i)
  | fiveNN x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.nq5b c i)
  | fiveB x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.nq5c c i)
  | five x =>
    have hx : 0 ≤ x := hd
    exact mul_nonneg hx (hW.n5 c i)

/-- **The density of the polynomial of a state**, from the densities of the spins up to its
height. -/
theorem dens_polyD {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {Q0 : ℝ[X]} (hQ0 : SNN Q0)
    (hQ1 : SNN (Q0 - 1)) (g : Link3D M) {θ D1 D2 D3 D4 D5 : ℝ} (hθ0 : 0 ≤ θ) {k : ℕ}
    (hD1 : 1 ≤ k → Dens Q0 g X D1) (hD2 : 2 ≤ k → Dens Q0 g (sP 2) D2)
    (hD3 : 3 ≤ k → Dens Q0 g (sP 3) D3) (hD4 : 4 ≤ k → Dens Q0 g (sP 4) D4)
    (hD5 : 5 ≤ k → Dens Q0 g (sP 5) D5) (d : Desc) (hd : validD d) (hk : heightD d ≤ k) :
    Dens Q0 g (polyD θ d) (RD θ D1 D2 D3 D4 D5 d) := by
  cases d with
  | flat c =>
    have hc : 0 ≤ c := hd
    exact dens_const hQ0 hQ1 g hc
  | one a =>
    have ha : 0 ≤ a := hd
    have hk1 : 1 ≤ k := hk
    exact (hD1 hk1).smul ha
  | two a c =>
    have ha : 0 ≤ a ∧ 0 ≤ c := hd
    have hk2 : 2 ≤ k := hk
    exact ((hD2 hk2).smul ha.1).add (dens_const hQ0 hQ1 g ha.2)
  | three a =>
    have ha : 0 ≤ a := hd
    have hk3 : 3 ≤ k := hk
    exact (hD3 hk3).smul ha
  | fourN a =>
    have ha : 0 ≤ a := hd
    have hk3 : 3 ≤ k := hk
    have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
    have h := ((((hD3 hk3).smul (by norm_num : (0 : ℝ) ≤ 4)).add
      ((hD1 hk1).smul (by norm_num : (0 : ℝ) ≤ 2))).smul ha)
    have e : C a * (C 4 * sP 3 + C 2 * X) = C a * (4 * sP 3 + 2 * X) := by
      rw [Polynomial.C_ofNat, Polynomial.C_ofNat]
    exact h.of_eq e rfl
  | four a =>
    have ha : 0 ≤ a := hd
    have hk4 : 4 ≤ k := hk
    exact (hD4 hk4).smul ha
  | fiveN a =>
    have ha : 0 ≤ a := hd
    have hk4 : 4 ≤ k := hk
    have hk2 : 2 ≤ k := le_trans (by norm_num) hk4
    have h := (((((hD4 hk4).smul (by norm_num : (0 : ℝ) ≤ 5)).add
      ((hD2 hk2).smul (by norm_num : (0 : ℝ) ≤ 3))).add (dens_const hQ0 hQ1 g hθ0)).smul ha)
    have e : C a * (C 5 * sP 4 + C 3 * sP 2 + C θ) = C a * (5 * sP 4 + 3 * sP 2 + C θ) := by
      rw [Polynomial.C_ofNat, Polynomial.C_ofNat]
    exact h.of_eq e rfl
  | fiveNN a =>
    have ha : 0 ≤ a := hd
    have hk3 : 3 ≤ k := hk
    have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
    have h := ((((hD1 hk1).smul (by norm_num : (0 : ℝ) ≤ 16)).add
      ((hD3 hk3).smul (by norm_num : (0 : ℝ) ≤ 20))).smul ha)
    have e : C a * (C 16 * X + C 20 * sP 3) = C a * (16 * X + 20 * sP 3) := by
      rw [Polynomial.C_ofNat, Polynomial.C_ofNat]
    exact h.of_eq e rfl
  | fiveB a =>
    have ha : 0 ≤ a := hd
    have hk3 : 3 ≤ k := hk
    have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
    have h := ((((hD3 hk3).smul (by norm_num : (0 : ℝ) ≤ 12)).add
      ((hD1 hk1).smul (by norm_num : (0 : ℝ) ≤ 12))).smul ha)
    have e : C a * (C 12 * sP 3 + C 12 * X) = C a * (12 * sP 3 + 12 * X) := by
      rw [Polynomial.C_ofNat]
    exact h.of_eq e rfl
  | five a =>
    have ha : 0 ≤ a := hd
    have hk5 : 5 ≤ k := hk
    exact (hD5 hk5).smul ha

/-- **The system of the steps of the sea for every state.** -/
theorem seaSys_AD {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {b eps lamc epsg θ D1 D2 D3 D4 D5 : ℝ} {W : Pots M}
    (hW : Cert g a b eps lamc epsg θ D1 D2 D3 D4 D5 W) (d : Desc) (hd : validD d) :
    SeaSys g a b eps lamc (RD θ D1 D2 D3 D4 D5 d) (AD W d) := by
  cases d with
  | flat x =>
    have hx : 0 ≤ x := hd
    exact (hW.s0.smul hx).congr_R (mul_one x)
  | one x =>
    have hx : 0 ≤ x := hd
    exact hW.s1.smul hx
  | two x y =>
    have hx : 0 ≤ x ∧ 0 ≤ y := hd
    have e : x * D2 + y * 1 = x * D2 + y := by rw [mul_one]
    exact ((hW.s2.smul hx.1).add (hW.s0.smul hx.2)).congr_R e
  | three x =>
    have hx : 0 ≤ x := hd
    exact hW.s3.smul hx
  | fourN x =>
    have hx : 0 ≤ x := hd
    exact hW.sq4.smul hx
  | four x =>
    have hx : 0 ≤ x := hd
    exact hW.s4.smul hx
  | fiveN x =>
    have hx : 0 ≤ x := hd
    exact hW.sq5a.smul hx
  | fiveNN x =>
    have hx : 0 ≤ x := hd
    exact hW.sq5b.smul hx
  | fiveB x =>
    have hx : 0 ≤ x := hd
    exact hW.sq5c.smul hx
  | five x =>
    have hx : 0 ≤ x := hd
    exact hW.s5.smul hx

/-- **The system of the steps through the marked link for every state that is not a
constant.** -/
theorem gSys_AD {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {g : Link3D M} {a : Site3D M}
    {b eps lamc epsg θ D1 D2 D3 D4 D5 : ℝ} {W : Pots M}
    (hW : Cert g a b eps lamc epsg θ D1 D2 D3 D4 D5 W) (d : Desc) (hd : validD d)
    (hnf : ∀ c0, d ≠ Desc.flat c0) :
    GSys g a epsg (RD θ D1 D2 D3 D4 D5 (nxD θ d)) (AD W (nxD θ d))
      (RD θ D1 D2 D3 D4 D5 (brD θ d)) (AD W (brD θ d)) (AD W d) := by
  cases d with
  | flat x => exact absurd rfl (hnf x)
  | one x =>
    have hx : 0 ≤ x := hd
    have e2 : ∀ (c : Site3D M) (i : Link3D M),
        x * (4 / (4 - θ) * W.t0 c i) = x * (4 / (4 - θ)) * W.t0 c i := fun c i ↦ by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M), x * (0 * W.t0 c i) = 0 * W.t0 c i :=
      fun c i ↦ by ring
    exact (hW.g1.smul hx).congr rfl e2 (mul_zero x) e4 (fun _ _ ↦ rfl)
  | two x y =>
    have hx : 0 ≤ x ∧ 0 ≤ y := hd
    have e1 : x * (2 * D1) = 2 * x * D1 := by ring
    have e2 : ∀ (c : Site3D M) (i : Link3D M), x * (2 * W.t1 c i) = 2 * x * W.t1 c i :=
      fun c i ↦ by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M), x * (0 * W.t0 c i) = 0 * W.t0 c i :=
      fun c i ↦ by ring
    have hle : ∀ (c : Site3D M) (i : Link3D M),
        x * W.t2 c i ≤ x * W.t2 c i + y * W.t0 c i := fun c i ↦
      le_add_of_nonneg_right (mul_nonneg hx.2 (hW.n0 c i))
    exact ((hW.g2.smul hx.1).congr e1 e2 (mul_zero x) e4 (fun _ _ ↦ rfl)).mono_A hle
  | three x =>
    have hx : 0 ≤ x := hd
    have e1 : x * (3 * D2 + θ) = 3 * x * D2 + θ * x := by ring
    have e2 : ∀ (c : Site3D M) (i : Link3D M),
        x * (3 * W.t2 c i + θ * W.t0 c i) = 3 * x * W.t2 c i + θ * x * W.t0 c i :=
      fun c i ↦ by ring
    have e3 : x * (2 * D1) = 2 * x * D1 := by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M), x * (2 * W.t1 c i) = 2 * x * W.t1 c i :=
      fun c i ↦ by ring
    exact (hW.g3.smul hx).congr e1 e2 e3 e4 (fun _ _ ↦ rfl)
  | fourN x =>
    have hx : 0 ≤ x := hd
    have e1 : x * (12 * D2 + 6 * θ) = 12 * x * D2 + 6 * θ * x := by ring
    have e2 : ∀ (c : Site3D M) (i : Link3D M),
        x * (12 * W.t2 c i + 6 * θ * W.t0 c i) =
          12 * x * W.t2 c i + 6 * θ * x * W.t0 c i := fun c i ↦ by ring
    have e3 : x * ((8 - 2 * θ) * D1) = (8 - 2 * θ) * x * D1 := by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M),
        x * ((8 - 2 * θ) * W.t1 c i) = (8 - 2 * θ) * x * W.t1 c i := fun c i ↦ by ring
    exact (hW.gq4.smul hx).congr e1 e2 e3 e4 (fun _ _ ↦ rfl)
  | four x =>
    have hx : 0 ≤ x := hd
    have e3 : x * (6 * D2 + 4) = 6 * x * D2 + 4 * x := by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M),
        x * (6 * W.t2 c i + 4 * W.t0 c i) = 6 * x * W.t2 c i + 4 * x * W.t0 c i :=
      fun c i ↦ by ring
    exact (hW.g4.smul hx).congr rfl (fun _ _ ↦ rfl) e3 e4 (fun _ _ ↦ rfl)
  | fiveN x =>
    have hx : 0 ≤ x := hd
    have e3 : x * (27 * D2 + 20) = 27 * x * D2 + 20 * x := by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M),
        x * (27 * W.t2 c i + 20 * W.t0 c i) = 27 * x * W.t2 c i + 20 * x * W.t0 c i :=
      fun c i ↦ by ring
    exact (hW.gq5a.smul hx).congr rfl (fun _ _ ↦ rfl) e3 e4 (fun _ _ ↦ rfl)
  | fiveNN x =>
    have hx : 0 ≤ x := hd
    have e1 : x * (60 * D2 + (6 + 9 * θ)) = 60 * x * D2 + (6 + 9 * θ) * x := by ring
    have e2 : ∀ (c : Site3D M) (i : Link3D M),
        x * (60 * W.t2 c i + (6 + 9 * θ) * W.t0 c i) =
          60 * x * W.t2 c i + (6 + 9 * θ) * x * W.t0 c i := fun c i ↦ by ring
    have e3 : x * ((40 - 16 * θ) * D1) = (40 - 16 * θ) * x * D1 := by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M),
        x * ((40 - 16 * θ) * W.t1 c i) = (40 - 16 * θ) * x * W.t1 c i := fun c i ↦ by ring
    exact (hW.gq5b.smul hx).congr e1 e2 e3 e4 (fun _ _ ↦ rfl)
  | fiveB x =>
    have hx : 0 ≤ x := hd
    have e1 : x * (36 * D2 + (6 + 6 * θ)) = 36 * x * D2 + (6 + 6 * θ) * x := by ring
    have e2 : ∀ (c : Site3D M) (i : Link3D M),
        x * (36 * W.t2 c i + (6 + 6 * θ) * W.t0 c i) =
          36 * x * W.t2 c i + (6 + 6 * θ) * x * W.t0 c i := fun c i ↦ by ring
    have e3 : x * ((24 - 12 * θ) * D1) = (24 - 12 * θ) * x * D1 := by ring
    have e4 : ∀ (c : Site3D M) (i : Link3D M),
        x * ((24 - 12 * θ) * W.t1 c i) = (24 - 12 * θ) * x * W.t1 c i := fun c i ↦ by ring
    exact (hW.gq5c.smul hx).congr e1 e2 e3 e4 (fun _ _ ↦ rfl)
  | five x =>
    have hx : 0 ≤ x := hd
    exact hW.g5.smul hx

/-! ## Section 5. The sum over the walks with the branch by the potential of a state -/

/-- **THE STATEMENT. The sum over the walks with the branch of a bond, with a state of the
descriptors at the marked link, is at most the potential of the state times the product of the
multipliers and the integral of the family of the sea.** -/
theorem brSum_le_AD {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1)) (g : Link3D M) (a : Site3D M)
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    {b lamc eps epsg : ℝ} (hl0 : 0 ≤ lamc) (heps : lamc ≤ eps * (4 - θ))
    (hepsg : 1 ≤ epsg * (4 - θ))
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ b * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ lamc * ml x) (hbf : ∀ x, sea x → K.flat (K.brn x))
    (mem : Desc → ℝ → κ) {bm lm : ℝ} (hadm : ∀ d m, validD d → K.adm (mem d m))
    (hpoly : ∀ d m, K.poly (mem d m) = polyD θ d)
    (hnxt : ∀ d m, validD d → K.nxt (mem d m) = mem (nxD θ d) (bm * m))
    (hbrn : ∀ d m, validD d → K.brn (mem d m) = mem (brD θ d) (lm * m))
    (hflat : ∀ c m, K.flat (mem (Desc.flat c) m))
    {D1 D2 D3 D4 D5 : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3) (h4 : 0 ≤ D4)
    (h5 : 0 ≤ D5) (k : ℕ)
    (hD1 : 1 ≤ k → Dens Q0 g X D1) (hD2 : 2 ≤ k → Dens Q0 g (sP 2) D2)
    (hD3 : 3 ≤ k → Dens Q0 g (sP 3) D3) (hD4 : 4 ≤ k → Dens Q0 g (sP 4) D4)
    (hD5 : 5 ≤ k → Dens Q0 g (sP 5) D5)
    (W : Pots M) (hW : Cert g a b eps lamc epsg θ D1 D2 D3 D4 D5 W)
    (V : Link3D M → SU2Group) (n : ℕ) (st : Link3D M → κ) (d : Desc) (m : ℝ)
    (hd : validD d) (hk : heightD d ≤ k) (hg : st g = mem d m)
    (hs : ∀ e, e ≠ g → sea (st e)) (c : Site3D M) (p : List (Step M)) (i : Link3D M)
    (hi : i ∈ atS Finset.univ c) :
    brSum K n st a c p i V ≤
      seaWt g ml st * AD W d c i * linkPP (fun _ : Link3D M ↦ Q0) V := by
  have hRd : ∀ (d' : Desc) (m' : ℝ), validD d' → heightD d' ≤ k →
      ∀ V' : Link3D M → SU2Group,
        linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (K.poly (mem d' m'))) V' ≤
          RD θ D1 D2 D3 D4 D5 d' * linkPP (fun _ : Link3D M ↦ Q0) V' := by
    intro d' m' hd' hk' V'
    rw [hpoly d' m']
    exact dens_polyD hQ0 hQ1 g hθ0 hD1 hD2 hD3 hD4 hD5 d' hd' hk' V'
  have hne : ∀ (d' : Desc) (m' : ℝ), ¬ K.flat (mem d' m') → ∀ c0, d' ≠ Desc.flat c0 := by
    intro d' m' hnf c0 h
    rw [h] at hnf
    exact hnf (hflat c0 m')
  exact brSum_le_potential K hθ0 hθ1 hfn hfb Q0 hQ0 g a sea ml hsa hsn hsb hm0 hdom hl0 heps
    hepsg hmn hmb hbf (σ := {x : Desc × ℝ // validD x.1 ∧ heightD x.1 ≤ k})
    (fun s ↦ mem s.1.1 s.1.2)
    (fun s ↦ ⟨(nxD θ s.1.1, bm * s.1.2), validD_nxD hθ0 hθ1 s.1.1 s.2.1,
      le_trans (heightD_nxD_le θ s.1.1) s.2.2⟩)
    (fun s ↦ ⟨(brD θ s.1.1, lm * s.1.2), validD_brD hθ1 s.1.1 s.2.1,
      le_trans (heightD_brD_le θ s.1.1) s.2.2⟩)
    (fun s ↦ hadm s.1.1 s.1.2 s.2.1) (fun s _ ↦ hnxt s.1.1 s.1.2 s.2.1)
    (fun s _ ↦ hbrn s.1.1 s.1.2 s.2.1) (fun s ↦ RD θ D1 D2 D3 D4 D5 s.1.1)
    (fun s ↦ RD_nonneg hθ0 h1 h2 h3 h4 h5 s.1.1 s.2.1)
    (fun s V' ↦ hRd s.1.1 s.1.2 s.2.1 s.2.2 V') (fun s ↦ AD W s.1.1)
    (fun s c' i' ↦ AD_nonneg hW s.1.1 s.2.1 c' i')
    (fun s c' i' hi' hig' ↦ seaSys_AD hW s.1.1 s.2.1 c' i' hi' hig')
    (fun s hnf c' hc' ↦ gSys_AD hW s.1.1 s.2.1 (hne s.1.1 s.1.2 hnf) c' hc')
    V n st ⟨(d, m), hd, hk⟩ hg hs c p i hi

/-! ## Section 6. The state of a start -/

/-- In the state of a start (one member at `g`, one member at a link `i`, a member of
multiplier one elsewhere) the product of the multipliers is the multiplier of the member at
`i`. -/
theorem seaWt_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M)
    (ml : κ → ℝ) {x0 : κ} (hx0 : ml x0 = 1) (y xd : κ) {i : Link3D M} (hig : i ≠ g) :
    seaWt g ml (Function.update (Function.update (fun _ : Link3D M ↦ x0) g y) i xd) =
      ml xd := by
  have h1 := seaWt_update_ne g ml (Function.update (fun _ : Link3D M ↦ x0) g y) hig xd
  have h2 := seaWt_eq g ml (Function.update (fun _ : Link3D M ↦ x0) g y) hig
  rw [seaWt_const g ml hx0 y, Function.update_of_ne hig, hx0, one_mul] at h2
  rw [h1, ← h2, mul_one]

/-- **THE BOUNDS OF A START.** In the state with the member `mem dtop 1` at `g`, the member `xd`
of the derivative of the sea at a link `i` with no end at the site `c`, and the sea elsewhere,
for a bond with the first site `a ≠ c`: the bond at `c` is at most
`1 / (4 − θ) · ml xd · Σ_j AD W dtop c j` times the integral of the family of the sea, and its
lowered net arrival through a link `j ≠ g` at `c` is at most `ml xd · AD W dtop c j` times that
integral. -/
theorem stage_bounds {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1)) (g : Link3D M) (a : Site3D M)
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    {b lamc eps epsg : ℝ} (hl0 : 0 ≤ lamc) (heps : lamc ≤ eps * (4 - θ))
    (hepsg : 1 ≤ epsg * (4 - θ))
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ b * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ lamc * ml x) (hbf : ∀ x, sea x → K.flat (K.brn x))
    (mem : Desc → ℝ → κ) {bm lm : ℝ} (hadm : ∀ d m, validD d → K.adm (mem d m))
    (hpoly : ∀ d m, K.poly (mem d m) = polyD θ d)
    (hnxt : ∀ d m, validD d → K.nxt (mem d m) = mem (nxD θ d) (bm * m))
    (hbrn : ∀ d m, validD d → K.brn (mem d m) = mem (brD θ d) (lm * m))
    (hflat : ∀ c m, K.flat (mem (Desc.flat c) m))
    {x0 xd : κ} (hx0 : sea x0) (hml : ml x0 = 1) (hpx : K.poly x0 = Q0) (hxd : sea xd)
    (hpd : K.poly xd = derivative Q0)
    {D1 D2 D3 D4 D5 : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3) (h4 : 0 ≤ D4)
    (h5 : 0 ≤ D5) (k : ℕ)
    (hD1 : 1 ≤ k → Dens Q0 g X D1) (hD2 : 2 ≤ k → Dens Q0 g (sP 2) D2)
    (hD3 : 3 ≤ k → Dens Q0 g (sP 3) D3) (hD4 : 4 ≤ k → Dens Q0 g (sP 4) D4)
    (hD5 : 5 ≤ k → Dens Q0 g (sP 5) D5)
    (dtop : Desc) (hdv : validD dtop) (hdh : heightD dtop ≤ k)
    (W : Pots M) (hW : Cert g a b eps lamc epsg θ D1 D2 D3 D4 D5 W)
    {c : Site3D M} (hca : c ≠ a) {i : Link3D M} (hig : i ≠ g)
    (hic : ¬(i.1 = c ∨ far i = c)) (p : List (Step M)) (V : Link3D M → SU2Group) :
    linkTP (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (polyD θ dtop)) i
          (derivative Q0)) a c p V ≤
        1 / (4 - θ) * (ml xd * linkPP (fun _ : Link3D M ↦ Q0) V *
          ∑ j ∈ atS Finset.univ c, AD W dtop c j) ∧
      ∀ j ∈ (atS Finset.univ c).erase g,
        linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (polyD θ dtop)) i
            (derivative Q0)) a c p (fun _ ↦ K.sc x0) (fun _ ↦ K.mc x0) j V ≤
          ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * AD W dtop c j := by
  have h45 : 0 < 4 - θ := by linarith [hθ1]
  have hgi : g ≠ i := fun h ↦ hig h.symm
  -- the family of the state
  have e0 : fam K (fun _ : Link3D M ↦ x0) = fun _ : Link3D M ↦ Q0 := funext fun _ ↦ hpx
  have efam : fam K (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1))
        i xd) =
      Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (polyD θ dtop)) i
        (derivative Q0) := by
    rw [fam_update, fam_update, e0, hpd, hpoly dtop 1]
  -- the state
  have hgst : Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd g =
      mem dtop 1 := by
    rw [Function.update_of_ne hgi, Function.update_self]
  have hsea : ∀ e, e ≠ g →
      sea (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd e) := by
    intro e heg
    by_cases hei : e = i
    · rw [hei, Function.update_self]
      exact hxd
    · rw [Function.update_of_ne hei, Function.update_of_ne heg]
      exact hx0
  have hst : ∀ e,
      K.adm (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd e) := by
    intro e
    by_cases heg : e = g
    · rw [heg, hgst]
      exact hadm dtop 1 hdv
    · exact hsa _ (hsea e heg)
  -- the sums over the walks by the potential
  have hb : ∀ j ∈ atS Finset.univ c,
      brSum K (stRk K (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1))
            i xd))
          (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd) a c p
          j V ≤
        ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * AD W dtop c j := by
    intro j hj
    have h := brSum_le_AD K hθ0 hθ1 hfn hfb Q0 hQ0 hQ1 g a sea ml hsa hsn hsb hm0 hdom hl0 heps
      hepsg hmn hmb hbf mem hadm hpoly hnxt hbrn hflat h1 h2 h3 h4 h5 k hD1 hD2 hD3 hD4 hD5 W hW
      V (stRk K (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd))
      (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd) dtop 1 hdv
      hdh hgst hsea c p j hj
    rw [seaWt_start g ml hml (mem dtop 1) xd hig] at h
    linarith [h]
  refine ⟨?_, ?_⟩
  · have hT := linkTP_le_brSum_open hloop K hθ0 hθ1 V
      (stRk K (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd))
      (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd) hst le_rfl
      hca p
    rw [efam] at hT
    have hsum : ∑ j ∈ atS Finset.univ c,
        brSum K (stRk K (Function.update (Function.update (fun _ : Link3D M ↦ x0) g
              (mem dtop 1)) i xd))
            (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd) a c
            p j V ≤
        ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * ∑ j ∈ atS Finset.univ c, AD W dtop c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hb
    exact le_inv_mul_of_mul_le h45 (le_trans hT hsum)
  · intro j hj
    have hjc : j ∈ atS Finset.univ c := Finset.mem_of_mem_erase hj
    have hjg : j ≠ g := Finset.ne_of_mem_erase hj
    have hji : j ≠ i := by
      intro h
      rw [h] at hjc
      exact hic (Finset.mem_filter.mp hjc).2
    have hstj : Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd j =
        x0 := by
      rw [Function.update_of_ne hji, Function.update_of_ne hjg]
    have hL := linkLow_le_brSum hloop K hθ0 hθ1 V
      (stRk K (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd))
      (Function.update (Function.update (fun _ : Link3D M ↦ x0) g (mem dtop 1)) i xd) hst le_rfl
      a c p j hjc
    rw [efam] at hL
    have hcg := linkLow_congr
      (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (polyD θ dtop)) i
        (derivative Q0)) a c p
      (s := fun _ : Link3D M ↦ K.sc x0)
      (s' := fun e ↦ K.sc (Function.update (Function.update (fun _ : Link3D M ↦ x0) g
        (mem dtop 1)) i xd e))
      (μ := fun _ : Link3D M ↦ K.mc x0)
      (μ' := fun e ↦ K.mc (Function.update (Function.update (fun _ : Link3D M ↦ x0) g
        (mem dtop 1)) i xd e))
      (i := j) (congrArg K.sc hstj.symm) (congrArg K.mc hstj.symm) V
    rw [hcg]
    exact le_trans hL (hb j hjc)

end

end Aperanton.PotentialsOfTheStatesOfTheMarkedLink4D
