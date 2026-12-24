/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PotentialsOfTheStatesOfTheMarkedLinkAndTheSumOverTheWalksWithTheBranchOfSU24D
import Aperanton.SpinOneAtALinkOfSU2ByTheLoweredNetArrivalsAtItsBaseWithFifteenLessThreeTheta4D
import Aperanton.EverySpinAtALinkOfSU2ByTheBondsThroughItFromItsTwoEndsWithTheLoweredNetArrivals4D

/-!
# Densities of the spins at a link of a sea of SU(2), from the starts and the potentials of the
states

Namespace `Aperanton.DensitiesFromTheStartsAndThePotentials4D`.

The density of a spin at a link `g` of a sea is the least `D` with
`linkPP[the spin at g] ≤ D · linkPP[the sea]` at every field. A start bounds the integral with
the spin `(n + 2) / 2` at `g` by the bonds and the lowered net arrivals of the bonds that leave
the far site of `g` along a link `i`, pass `g` with the spin `(n + 1) / 2` on it and stand at
the base of `g`; the sum over the walks with the branch bounds these by the potentials of the
states of `g`. Here the two are joined, for a chain whose members at `g` are given by the
descriptors.

* `dens_spin_one_of_start`: THE SPIN ONE. With the density `D1` of `X`, ten potentials for the
  target of each link `i ≠ g` at the far site of `g` that satisfy the nineteen inequalities,
  and `ml xd · SP ≤ (15 − 3 θ) Dn`, where `SP` bounds the sum over `i` and over the links
  `j ≠ g` at the base of the potential with `X` at `g`: `Dens Q0 g (sP 2) Dn`.
* `dens_spin_of_start`: THE SPINS FROM THREE HALVES. For `1 ≤ n`, with the densities of the
  spins up to `(n + 1) / 2`, a state `dtop` of `g` whose polynomial is `sP (n + 1)`, and
  `(n − 1 + θ) · ml xd · (1 / (4 − θ)) · SA + ml xd · SP ≤ (n + 2)(n + 5) Dn`, where `SA`
  bounds the sum over `i` and over all the links at the base of the potential of `dtop` and `SP`
  the sum over the links `j ≠ g`: `Dens Q0 g (sP (n + 2)) Dn`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no number is chosen here. The constants
`15 − 3 θ` and `(n + 2)(n + 5)`, `n − 1 + θ` are those of the two starts; `1 / (4 − θ)` is the
start of a bond at a site that is not its first site; `ml xd` is the multiplier of the member
the start leaves at the link it has passed.

THE CONTROLS: the two statements name no instance of the chain and no table: the members, the
sea, the potentials and the numbers are hypotheses; at `n = 1` the coefficient of the bonds is
`θ`, and at `θ = 0` the start of the spin three halves holds the lowered net arrivals alone.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the densities of the spins from one
to three at a link of the full sea and of the sea cut at the spin one.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.DensitiesFromTheStartsAndThePotentials4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SpinOfALinkAtBothItsEnds4D (othF_not_at)
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D (farWalk)
open Aperanton.LoweredNetArrival4D
open Aperanton.SumOverTheWalksWithTheBranch4D
open Aperanton.StatesOfTheMarkedLink4D
open Aperanton.PotentialsOfTheStatesOfTheMarkedLink4D
open Aperanton.SpinOneByTheLoweredNetArrivals4D (linkPP_spin_one_le_sum_low_fifteen)
open Aperanton.EverySpinByItsTwoEnds4D (linkPP_spin_two_ends_low)

noncomputable section

/-- **THE DENSITY OF THE SPIN ONE AT A LINK OF A SEA**, from the start with the constant
`15 − 3 θ` and the potentials with `X` at the marked link. -/
theorem dens_spin_one_of_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1)) (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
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
    {q0 : ℝ} {R0 : ℝ[X]} (hq0 : 0 ≤ q0) (hR0 : SNN R0)
    (hsplit : Q0 = C (K.sc x0) + C q0 * X + R0)
    (hx2 : SNN (X * derivative Q0 - (C q0 * X + R0 + R0)))
    {D1 D2 D3 D4 D5 : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3) (h4 : 0 ≤ D4)
    (h5 : 0 ≤ D5) (hD1 : Dens Q0 g X D1)
    (W : Link3D M → Pots M)
    (hW : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      Cert g (oth (far g) i) b eps lamc epsg θ D1 D2 D3 D4 D5 (W i))
    {SP Dn : ℝ}
    (hSP : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
      AD (W i) (Desc.one 1) g.1 j ≤ SP)
    (hnum : ml xd * SP ≤ (15 - 3 * θ) * Dn) :
    Dens Q0 g (sP 2) Dn := by
  intro V
  have hZ0 : 0 ≤ linkPP (fun _ : Link3D M ↦ Q0) V :=
    linkPP_nonneg (fun _ : Link3D M ↦ Q0) (fun _ ↦ hQ0) V
  have hx0a := hsa x0 hx0
  have hsub : SNN (Q0 - C (K.sc x0)) := by
    have h := K.sub_snn x0 hx0a
    rwa [hpx] at h
  have hlow : SNN (C θ * (Q0 - C (K.sc x0)) - C (K.mc x0) * X) := by
    have h := K.low_snn x0 hx0a
    rwa [hpx] at h
  have hstart := linkPP_spin_one_le_sum_low_fifteen hloop (fun _ : Link3D M ↦ Q0)
    (fun _ ↦ hQ0) g hB (fun _ ↦ K.sc x0) (fun _ ↦ q0) (fun _ ↦ K.mc x0) (fun _ ↦ R0)
    (fun _ ↦ K.sc_nonneg x0 hx0a) (fun _ _ ↦ hq0) (fun _ _ ↦ hR0) (fun _ _ ↦ hsplit)
    (fun _ _ ↦ hx2) (fun _ _ ↦ hsub) hθ1 (fun _ _ ↦ hlow) V
  have hdv : validD (Desc.one 1) := (zero_le_one : (0 : ℝ) ≤ 1)
  have hdh : heightD (Desc.one 1) ≤ 1 := le_refl 1
  have hdp : polyD θ (Desc.one 1) = X := by
    change C (1 : ℝ) * X = X
    rw [C_1, one_mul]
  have hbd : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      ∀ j ∈ (atS Finset.univ g.1).erase g,
        linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g X) i
            (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) (fun _ ↦ K.sc x0)
            (fun _ ↦ K.mc x0) j V ≤
          ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * AD (W i) (Desc.one 1) g.1 j := by
    intro i hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hca : g.1 ≠ oth (far g) i := othF_not_at (fun e : Link3D M ↦ e.1) far (hB i hi)
    have h := (stage_bounds hloop K hθ0 hθ1 hfn hfb Q0 hQ0 hQ1 g (oth (far g) i) sea ml hsa
      hsn hsb hm0 hdom hl0 heps hepsg hmn hmb hbf mem hadm hpoly hnxt hbrn hflat hx0 hml hpx
      hxd hpd h1 h2 h3 h4 h5 1 (fun _ ↦ hD1) (fun h ↦ absurd h (by norm_num))
      (fun h ↦ absurd h (by norm_num)) (fun h ↦ absurd h (by norm_num))
      (fun h ↦ absurd h (by norm_num)) (Desc.one 1) hdv hdh (W i) (hW i hi) hca hig (hB i hi)
      (farWalk g i) V).2
    rw [hdp] at h
    exact h
  have hL : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g X) i
            (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) (fun _ ↦ K.sc x0)
            (fun _ ↦ K.mc x0) j V ≤
      ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * SP := by
    have hs : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
          linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g X) i
              (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) (fun _ ↦ K.sc x0)
              (fun _ ↦ K.mc x0) j V ≤
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          ml xd * linkPP (fun _ : Link3D M ↦ Q0) V *
            ∑ j ∈ (atS Finset.univ g.1).erase g, AD (W i) (Desc.one 1) g.1 j := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hbd i hi j hj
    rw [← Finset.mul_sum] at hs
    exact le_trans hs (mul_le_mul_of_nonneg_left hSP (mul_nonneg (hm0 xd hxd) hZ0))
  have hK : (0 : ℝ) < 15 - 3 * θ := by linarith [hθ1]
  have h6 := mul_le_mul_of_nonneg_right hnum hZ0
  have h7 : (15 - 3 * θ) * linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (sP 2)) V ≤
      (15 - 3 * θ) * (Dn * linkPP (fun _ : Link3D M ↦ Q0) V) := by
    have h8 := le_trans hstart hL
    linarith [h8, h6]
  exact le_of_mul_le_mul_left h7 hK

/-- **THE DENSITIES OF THE SPINS FROM THREE HALVES AT A LINK OF A SEA**, from the start of
every spin and the potentials of the state `dtop` whose polynomial is `sP (n + 1)`. -/
theorem dens_spin_of_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1)) (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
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
    (hfar : SNN (X * derivative Q0 - (Q0 - C (K.sc x0))))
    {D1 D2 D3 D4 D5 : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3) (h4 : 0 ≤ D4)
    (h5 : 0 ≤ D5) {n : ℕ} (hn : 1 ≤ n)
    (hD1 : 1 ≤ n + 1 → Dens Q0 g X D1) (hD2 : 2 ≤ n + 1 → Dens Q0 g (sP 2) D2)
    (hD3 : 3 ≤ n + 1 → Dens Q0 g (sP 3) D3) (hD4 : 4 ≤ n + 1 → Dens Q0 g (sP 4) D4)
    (hD5 : 5 ≤ n + 1 → Dens Q0 g (sP 5) D5)
    (dtop : Desc) (hdv : validD dtop) (hdh : heightD dtop ≤ n + 1)
    (hdp : polyD θ dtop = sP (n + 1))
    (W : Link3D M → Pots M)
    (hW : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      Cert g (oth (far g) i) b eps lamc epsg θ D1 D2 D3 D4 D5 (W i))
    {SA SP Dn : ℝ}
    (hSA : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ atS Finset.univ g.1,
      AD (W i) dtop g.1 j ≤ SA)
    (hSP : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
      AD (W i) dtop g.1 j ≤ SP)
    (hnum : ((n : ℝ) - 1 + θ) * (ml xd * (1 / (4 - θ) * SA)) + ml xd * SP ≤
      ((n : ℝ) + 2) * ((n : ℝ) + 5) * Dn) :
    Dens Q0 g (sP (n + 2)) Dn := by
  intro V
  have hZ0 : 0 ≤ linkPP (fun _ : Link3D M ↦ Q0) V :=
    linkPP_nonneg (fun _ : Link3D M ↦ Q0) (fun _ ↦ hQ0) V
  have h45 : 0 < 4 - θ := by linarith [hθ1]
  have hx0a := hsa x0 hx0
  have hsub : SNN (Q0 - C (K.sc x0)) := by
    have h := K.sub_snn x0 hx0a
    rwa [hpx] at h
  have hlow : SNN (C θ * (Q0 - C (K.sc x0)) - C (K.mc x0) * X) := by
    have h := K.low_snn x0 hx0a
    rwa [hpx] at h
  have hstart := linkPP_spin_two_ends_low hloop (fun _ : Link3D M ↦ Q0) (fun _ ↦ hQ0) g hB hn
    (fun _ ↦ K.sc x0) (fun _ ↦ K.mc x0) (fun _ ↦ K.sc_nonneg x0 hx0a) (fun _ _ ↦ hsub)
    (fun _ _ ↦ hfar) (fun _ _ ↦ hsub) hθ1 (fun _ _ ↦ hlow) V
  have hbd : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      linkTP (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 1))) i
            (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) V ≤
          1 / (4 - θ) * (ml xd * linkPP (fun _ : Link3D M ↦ Q0) V) *
            ∑ j ∈ atS Finset.univ g.1, AD (W i) dtop g.1 j ∧
        ∀ j ∈ (atS Finset.univ g.1).erase g,
          linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 1))) i
              (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) (fun _ ↦ K.sc x0)
              (fun _ ↦ K.mc x0) j V ≤
            ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * AD (W i) dtop g.1 j := by
    intro i hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hca : g.1 ≠ oth (far g) i := othF_not_at (fun e : Link3D M ↦ e.1) far (hB i hi)
    have h := stage_bounds hloop K hθ0 hθ1 hfn hfb Q0 hQ0 hQ1 g (oth (far g) i) sea ml hsa
      hsn hsb hm0 hdom hl0 heps hepsg hmn hmb hbf mem hadm hpoly hnxt hbrn hflat hx0 hml hpx
      hxd hpd h1 h2 h3 h4 h5 (n + 1) hD1 hD2 hD3 hD4 hD5 dtop hdv hdh (W i) (hW i hi) hca hig
      (hB i hi) (farWalk g i) V
    rw [hdp] at h
    exact ⟨le_of_le_of_eq h.1 (by ring), h.2⟩
  have hT : ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkTP (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 1))) i
          (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) V ≤
      1 / (4 - θ) * (ml xd * linkPP (fun _ : Link3D M ↦ Q0) V) * SA := by
    have hs : ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkTP (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 1))) i
            (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) V ≤
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          1 / (4 - θ) * (ml xd * linkPP (fun _ : Link3D M ↦ Q0) V) *
            ∑ j ∈ atS Finset.univ g.1, AD (W i) dtop g.1 j :=
      Finset.sum_le_sum fun i hi ↦ (hbd i hi).1
    rw [← Finset.mul_sum] at hs
    exact le_trans hs (mul_le_mul_of_nonneg_left hSA
      (mul_nonneg (div_nonneg zero_le_one h45.le) (mul_nonneg (hm0 xd hxd) hZ0)))
  have hL : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 1))) i
            (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) (fun _ ↦ K.sc x0)
            (fun _ ↦ K.mc x0) j V ≤
      ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * SP := by
    have hs : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
          linkLow (Function.update (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 1))) i
              (derivative Q0)) (oth (far g) i) g.1 (farWalk g i) (fun _ ↦ K.sc x0)
              (fun _ ↦ K.mc x0) j V ≤
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          ml xd * linkPP (fun _ : Link3D M ↦ Q0) V *
            ∑ j ∈ (atS Finset.univ g.1).erase g, AD (W i) dtop g.1 j := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ (hbd i hi).2 j hj
    rw [← Finset.mul_sum] at hs
    exact le_trans hs (mul_le_mul_of_nonneg_left hSP (mul_nonneg (hm0 xd hxd) hZ0))
  have hcF : 0 ≤ (n : ℝ) - 1 + θ := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hn', hθ0]
  have hK : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 5) := by positivity
  have h6 := mul_le_mul_of_nonneg_right hnum hZ0
  have h7 : ((n : ℝ) + 2) * ((n : ℝ) + 5) *
        linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (sP (n + 2))) V ≤
      ((n : ℝ) + 2) * ((n : ℝ) + 5) * (Dn * linkPP (fun _ : Link3D M ↦ Q0) V) := by
    have h8 := le_trans hstart (add_le_add (mul_le_mul_of_nonneg_left hT hcF) hL)
    have e9 : ((n : ℝ) - 1 + θ) *
          (1 / (4 - θ) * (ml xd * linkPP (fun _ : Link3D M ↦ Q0) V) * SA) +
          ml xd * linkPP (fun _ : Link3D M ↦ Q0) V * SP =
        (((n : ℝ) - 1 + θ) * (ml xd * (1 / (4 - θ) * SA)) + ml xd * SP) *
          linkPP (fun _ : Link3D M ↦ Q0) V := by
      ring
    have e10 : ((n : ℝ) + 2) * ((n : ℝ) + 5) * Dn * linkPP (fun _ : Link3D M ↦ Q0) V =
        ((n : ℝ) + 2) * ((n : ℝ) + 5) * (Dn * linkPP (fun _ : Link3D M ↦ Q0) V) := by
      ring
    exact le_trans (le_of_le_of_eq h8 e9) (le_of_le_of_eq h6 e10)
  exact le_of_mul_le_mul_left h7 hK

end

end Aperanton.DensitiesFromTheStartsAndThePotentials4D
