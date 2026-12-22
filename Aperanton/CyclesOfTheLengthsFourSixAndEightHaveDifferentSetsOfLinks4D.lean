/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthEightOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D
import Aperanton.EveryClosedTrailOfFourStepsOnTheTorusOfSideFourIsASquareOrALine4D

/-!
# The cycles of the lengths four, six and eight have different sets of links

## What it binds
`descs8`, `good_of_mem8`, `descsO`, `shapesO`, `mem_ofShapes`, `rep_valid`,
`good_of_mem_descsO`, `valid_of_mem_descsO`, `shape_of_mem_descsO`, `dAt_sc`, `sc_mod_three`
of the cycles of the length eight; `maskD`, `maskD_eq_of_linkSet_eq`, `descs_masks_nodup`,
`msortF`, `incB`, `nodup_of_incB_msortF`, `walkD`, `codesD`, `goodD_spec` of the family of the
lengths four and six; `shiftD`, `Valid`, `sc`, `sh`, `shS`, `codesD_shiftD`, `lsum`, `sumAcc`
of the sum over the pairs (root 2053); `maskOf`, `testBit_maskOf`, `dAt` of the walks by moves;
`linkSet` of root 2034; `pairwise_both` of root 2050.

## The statement it supplies
No two of the 42160 descriptors of `descs8` have the same set of links (`descs8_pairwise`),
and the walks `fam8 = descs8.map walkD` are 42160 different walks (`fam8_nodup`,
`length_fam8`); two members with one set of links have one walk
(`walkD_eq_of_linkSet_eq8`).

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the index set of `layer_sub_cycles_posForm` (root 2032) has
to hold walks with pairwise different sets of links.

## What it proves
* `eq_of_maskD_eq`: two cycles of the length eight of the list with one mask are one
  descriptor. The proof has no sort of the 39360 masks. A fingerprint `phi` of the list of the
  codes of the links, a sum over the ordered pairs of links of a function of the differences of
  their coordinates and of their two axes, does not change under a shift (`phi_map_sc`) or a
  change of the order of the list (`phi_perm`), and the kernel reads the 615 fingerprints of the
  shapes at the origin in increasing order after a sort (`shapesO_phi_sorted`): two members with
  one mask have one shape. And no shift but the zero one carries the codes of a shape at the
  origin to themselves (`shapesO_stab`): the two members stand at one site.
* `descs8_masks_nodup`: the 42160 masks are different: the 2800 of the lengths four and six by
  root 2045, the 39360 of the length eight by `eq_of_maskD_eq` and `nodup_ofShapes`, and a mask
  of a member with four or six links is not the mask of a member with eight
  (`length_codes_eq_of_mask`).

## From which hypotheses
None.

## The domain of the theorems
The slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

namespace Aperanton.CyclesFourSixEightDifferent4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D (linkSet)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.PairSumFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.ClosedTrailsOfFourSteps4D (pairwise_both)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCD8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The mask and the codes of the links -/

/-- Two descriptors with one mask have the same codes of links. -/
theorem mem_codes_iff_of_mask {d d' : Desc} (h : maskD d = maskD d') (c : ℕ) :
    c ∈ codesD d ↔ c ∈ codesD d' := by
  have h1 : (maskD d).testBit c = (maskD d').testBit c := by rw [h]
  unfold maskD at h1
  rw [testBit_maskOf, testBit_maskOf] at h1
  exact decide_eq_decide.mp h1

/-- Two descriptors with one mask and different codes of links have as many links. -/
theorem length_codes_eq_of_mask {d d' : Desc} (hn : (codesD d).Nodup)
    (hn' : (codesD d').Nodup) (h : maskD d = maskD d') :
    (codesD d).length = (codesD d').length :=
  ((List.perm_ext_iff_of_nodup hn hn').mpr (mem_codes_iff_of_mask h)).length_eq

/-- **The mask of a shift of a descriptor in range depends on its mask alone.** -/
theorem maskD_shiftD_congr (w : ℕ × ℕ × ℕ) {a b : Desc} (ha : Valid a) (hb : Valid b)
    (h : maskD a = maskD b) : maskD (shiftD w a) = maskD (shiftD w b) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  unfold maskD
  rw [codesD_shiftD w ha, codesD_shiftD w hb, testBit_maskOf, testBit_maskOf]
  refine decide_eq_decide.mpr ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨c, (mem_codes_iff_of_mask h c).mp hc, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨c, (mem_codes_iff_of_mask h c).mpr hc, rfl⟩

/-! ## Section 2. Shifts of shifts -/

theorem sh_sh (a b c : ℕ) : sh a (sh b c) = sh (sh a b) c := by
  unfold sh
  omega

/-- A shift of a shift is a shift. -/
theorem shiftD_shiftD (w y : ℕ × ℕ × ℕ) (r : Desc) :
    shiftD w (shiftD y r) = shiftD (shS w y) r := by
  change (⟨sh w.1 (sh y.1 r.c0), sh w.2.1 (sh y.2.1 r.c1), sh w.2.2 (sh y.2.2 r.c2), r.mvs,
    r.fr⟩ : Desc) = ⟨sh (sh w.1 y.1) r.c0, sh (sh w.2.1 y.2.1) r.c1, sh (sh w.2.2 y.2.2) r.c2,
      r.mvs, r.fr⟩
  rw [sh_sh, sh_sh, sh_sh]

/-- The opposite shift. -/
def negS (y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((4 - y.1 % 4) % 4, (4 - y.2.1 % 4) % 4, (4 - y.2.2 % 4) % 4)

theorem sh_neg (y : ℕ) {c : ℕ} (hc : c < 4) : sh ((4 - y % 4) % 4) (sh y c) = c := by
  unfold sh
  omega

/-- The opposite shift brings a shifted descriptor in range back. -/
theorem shiftD_neg (y : ℕ × ℕ × ℕ) {d : Desc} (hd : Valid d) :
    shiftD (negS y) (shiftD y d) = d := by
  obtain ⟨h0, h1, h2, -⟩ := hd
  change (⟨sh ((4 - y.1 % 4) % 4) (sh y.1 d.c0), sh ((4 - y.2.1 % 4) % 4) (sh y.2.1 d.c1),
    sh ((4 - y.2.2 % 4) % 4) (sh y.2.2 d.c2), d.mvs, d.fr⟩ : Desc) = d
  rw [sh_neg y.1 h0, sh_neg y.2.1 h1, sh_neg y.2.2 h2]

/-! ## Section 3. A fingerprint that the shifts do not change -/

/-- The key of an ordered pair of link codes: the differences of the coordinates of their
sites and their two axes. -/
def pkey (c c' : ℕ) : ℕ :=
  dAt c c' 0 + 4 * dAt c c' 1 + 16 * dAt c c' 2 + 64 * (c % 3) + 192 * (c' % 3)

theorem pkey_sc {y0 y1 y2 c c' : ℕ} (hc : c < 192) (hc' : c' < 192) :
    pkey (sc y0 y1 y2 c) (sc y0 y1 y2 c') = pkey c c' := by
  unfold pkey
  rw [dAt_sc hc hc' (by norm_num : 0 < 3), dAt_sc hc hc' (by norm_num : 1 < 3),
    dAt_sc hc hc' (by norm_num : 2 < 3), sc_mod_three hc, sc_mod_three hc']

/-- The fingerprint of a list of link codes: the sum over its members of the square of the sum
over its members of the squares of the keys of the pairs, each raised by one. -/
def phi (l : List ℕ) : ℕ := lsum (fun c ↦ lsum (fun c' ↦ (pkey c c' + 1) ^ 2) l ^ 2) l

theorem phi_def (l : List ℕ) :
    phi l = lsum (fun c ↦ lsum (fun c' ↦ (pkey c c' + 1) ^ 2) l ^ 2) l := rfl

/-- The fingerprint in the form the kernel evaluates. -/
def phiK (l : List ℕ) : ℕ :=
  sumAcc (fun c ↦ sumAcc (fun c' ↦ (pkey c c' + 1) ^ 2) l 0 ^ 2) l 0

theorem phiK_eq (l : List ℕ) : phiK l = phi l := by
  rw [phiK, sumAcc_eq, Nat.zero_add, phi_def]
  refine lsum_congr fun c _ ↦ ?_
  rw [sumAcc_eq, Nat.zero_add]

-- the fingerprint is read through `phi_def` from here on
attribute [irreducible] phi

/-- The fingerprint does not change when the order of the list changes. -/
theorem phi_perm {l l' : List ℕ} (h : l.Perm l') : phi l = phi l' := by
  rw [phi_def, phi_def]
  have h1 : lsum (fun c ↦ lsum (fun c' ↦ (pkey c c' + 1) ^ 2) l ^ 2) l =
      lsum (fun c ↦ lsum (fun c' ↦ (pkey c c' + 1) ^ 2) l' ^ 2) l :=
    lsum_congr fun c _ ↦ by rw [lsum_perm _ h]
  rw [h1]
  exact lsum_perm _ h

/-- **The fingerprint does not change when the codes are shifted.** -/
theorem phi_map_sc {y0 y1 y2 : ℕ} {l : List ℕ} (hl : ∀ c ∈ l, c < 192) :
    phi (l.map (sc y0 y1 y2)) = phi l := by
  rw [phi_def, phi_def, lsum_map]
  refine lsum_congr fun c hc ↦ ?_
  rw [lsum_map]
  have h1 : lsum (fun c' ↦ (pkey (sc y0 y1 y2 c) (sc y0 y1 y2 c') + 1) ^ 2) l =
      lsum (fun c' ↦ (pkey c c' + 1) ^ 2) l :=
    lsum_congr fun c' hc' ↦ by rw [pkey_sc (hl c hc) (hl c' hc')]
  rw [h1]

set_option maxHeartbeats 4000000 in
-- the kernel sorts the fingerprints of the 615 shapes and reads them in increasing order
theorem shapesO_phi_sorted :
    incB (msortF 10 (shapesO.map fun s ↦ phiK (codesD (rep s)))) = true := by decide +kernel

/-- The fingerprints of the 615 shapes at the origin are different. -/
theorem shapesO_phi_nodup : (shapesO.map fun s ↦ phi (codesD (rep s))).Nodup := by
  have h := nodup_of_incB_msortF shapesO_phi_sorted
  have e : (shapesO.map fun s ↦ phiK (codesD (rep s))) =
      shapesO.map fun s ↦ phi (codesD (rep s)) :=
    List.map_congr_left fun s _ ↦ phiK_eq _
  rw [e] at h
  exact h

/-! ## Section 4. No shift carries a shape to itself -/

/-- No shift but the zero one carries the codes of the links of a shape at the origin to
themselves, as a truth value. -/
def stabB (s : List ℕ × List ℕ) : Bool :=
  sites64.all fun z ↦ decide (z = (0, 0, 0)) ||
    (codesD (rep s)).any fun c ↦ !(codesD (rep s)).contains (sc z.1 z.2.1 z.2.2 c)

set_option maxHeartbeats 4000000 in
-- the kernel shifts the first links of the 615 shapes by the 63 shifts
theorem shapesO_stab : shapesO.all stabB = true := by decide +kernel

/-- A shift that keeps the mask of a shape at the origin is the zero shift. -/
theorem shift_eq_zero_of_mask {s : List ℕ × List ℕ} (hs : s ∈ shapesO) {z : ℕ × ℕ × ℕ}
    (hz : z ∈ sites64) (h : maskD (shiftD z (rep s)) = maskD (rep s)) : z = (0, 0, 0) := by
  have hv := rep_valid hs
  have hst : (sites64.all fun z ↦ decide (z = (0, 0, 0)) ||
      (codesD (rep s)).any fun c ↦ !(codesD (rep s)).contains (sc z.1 z.2.1 z.2.2 c)) =
        true := List.all_eq_true.mp shapesO_stab s hs
  have hzz := List.all_eq_true.mp hst z hz
  rw [Bool.or_eq_true] at hzz
  rcases hzz with h0 | h1
  · exact of_decide_eq_true h0
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h1
    have hb : (maskD (shiftD z (rep s))).testBit (sc z.1 z.2.1 z.2.2 c) = true := by
      unfold maskD
      rw [codesD_shiftD z hv, testBit_maskOf]
      exact decide_eq_true (List.mem_map_of_mem hc)
    rw [h] at hb
    unfold maskD at hb
    rw [testBit_maskOf] at hb
    have hin : sc z.1 z.2.1 z.2.2 c ∈ codesD (rep s) := of_decide_eq_true hb
    have hct := List.contains_iff_mem.mpr hin
    rw [Bool.not_eq_true'] at hnc
    rw [hnc] at hct
    exact Bool.false_ne_true hct

/-! ## Section 5. The cycles of the length eight with one mask -/

/-- **Two cycles of the length eight of the list with one mask are one descriptor.** -/
theorem eq_of_maskD_eq {d d' : Desc} (hd : d ∈ descsO) (hd' : d' ∈ descsO)
    (h : maskD d = maskD d') : d = d' := by
  obtain ⟨s, hs, y, hy, rfl⟩ := mem_ofShapes hd
  obtain ⟨s', hs', y', hy', rfl⟩ := mem_ofShapes hd'
  have hv := rep_valid hs
  have hv' := rep_valid hs'
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := goodD_spec (good_of_mem_descsO hd)
  obtain ⟨-, -, -, -, -, -, hn', -⟩ := goodD_spec (good_of_mem_descsO hd')
  -- the codes of the two are one list in two orders
  have hperm : (codesD (shiftD y (rep s))).Perm (codesD (shiftD y' (rep s'))) :=
    (List.perm_ext_iff_of_nodup hn hn').mpr (mem_codes_iff_of_mask h)
  -- so the fingerprints at the origin are equal, and the shapes are one shape
  have e1 : phi (codesD (shiftD y (rep s))) = phi (codesD (rep s)) := by
    rw [codesD_shiftD y hv]
    exact phi_map_sc hv.2.2.2.2.1
  have e2 : phi (codesD (shiftD y' (rep s'))) = phi (codesD (rep s')) := by
    rw [codesD_shiftD y' hv']
    exact phi_map_sc hv'.2.2.2.2.1
  have hphi : phi (codesD (rep s)) = phi (codesD (rep s')) :=
    e1.symm.trans ((phi_perm hperm).trans e2)
  have hss : s = s' := List.inj_on_of_nodup_map shapesO_phi_nodup hs hs' hphi
  subst hss
  -- one shape: the shift from the first site to the second carries the shape to itself
  have k1 : shiftD (negS y) (shiftD y' (rep s)) = shiftD (shS (negS y) y') (rep s) :=
    shiftD_shiftD _ _ _
  have k2 : maskD (shiftD (negS y) (shiftD y (rep s))) =
      maskD (shiftD (negS y) (shiftD y' (rep s))) :=
    maskD_shiftD_congr (negS y) (valid_of_mem_descsO hd) (valid_of_mem_descsO hd') h
  rw [shiftD_neg y hv, k1] at k2
  have hzmem : shS (negS y) y' ∈ sites64 :=
    mem_sites64.mpr ⟨sh_lt _ _, sh_lt _ _, sh_lt _ _⟩
  have hz0 := shift_eq_zero_of_mask hs hzmem k2.symm
  -- so the two sites are one site
  obtain ⟨y0, y1, y2⟩ := y
  obtain ⟨z0, z1, z2⟩ := y'
  have a0 : y0 < 4 := (mem_sites64.mp hy).1
  have a1 : y1 < 4 := (mem_sites64.mp hy).2.1
  have a2 : y2 < 4 := (mem_sites64.mp hy).2.2
  have b0 : z0 < 4 := (mem_sites64.mp hy').1
  have b1 : z1 < 4 := (mem_sites64.mp hy').2.1
  have b2 : z2 < 4 := (mem_sites64.mp hy').2.2
  simp only [shS, negS, sh, Prod.mk.injEq] at hz0
  obtain ⟨e0, e1', e2'⟩ := hz0
  have f0 : y0 = z0 := by omega
  have f1 : y1 = z1 := by omega
  have f2 : y2 = z2 := by omega
  rw [f0, f1, f2]

/-- The descriptors of a list of different shapes at the 64 sites are different. -/
theorem nodup_ofShapes {shp : List (List ℕ × List ℕ)} (h : shp.Nodup) :
    (ofShapes shp).Nodup := by
  unfold ofShapes
  rw [List.nodup_flatMap]
  refine ⟨fun s _ ↦ ?_, ?_⟩
  · refine sites64_nodup.map_on ?_
    intro c _ c' _ hcc
    simp only [Desc.mk.injEq] at hcc
    exact Prod.ext hcc.1 (Prod.ext hcc.2.1 hcc.2.2.1)
  · refine List.Pairwise.imp ?_ h
    intro s s' hne
    change List.Disjoint
      (sites64.map fun c : ℕ × ℕ × ℕ ↦ (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc))
      (sites64.map fun c : ℕ × ℕ × ℕ ↦ (⟨c.1, c.2.1, c.2.2, s'.1, s'.2⟩ : Desc))
    refine List.disjoint_left.mpr fun a ha ha' ↦ hne ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨c', -, hcc⟩ := List.mem_map.mp ha'
    simp only [Desc.mk.injEq] at hcc
    exact Prod.ext hcc.2.2.2.1.symm hcc.2.2.2.2.symm

/-- The masks of the 39360 cycles of the length eight are different. -/
theorem descsO_masks_nodup : (descsO.map maskD).Nodup :=
  List.Nodup.map_on (fun _ hd _ hd' h ↦ eq_of_maskD_eq hd hd' h)
    (nodup_ofShapes (List.Nodup.of_map _ shapesO_phi_nodup))

/-! ## Section 6. The cycles of the lengths four, six and eight -/

/-- **The masks of the 42160 members are different.** -/
theorem descs8_masks_nodup : (descs8.map maskD).Nodup := by
  unfold descs8
  rw [List.map_append]
  refine List.Nodup.append descs_masks_nodup descsO_masks_nodup ?_
  refine List.disjoint_left.mpr fun m hm hm' ↦ ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
  obtain ⟨d', hd', hmm⟩ := List.mem_map.mp hm'
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := goodD_spec (good_of_mem hd)
  obtain ⟨-, -, -, -, -, -, hn', -⟩ := goodD_spec (good_of_mem_descsO hd')
  have hlen := length_codes_eq_of_mask hn' hn hmm
  rw [codesD, codesD, length_linkCodes, length_linkCodes, (shape_of_mem_descsO hd').1] at hlen
  rcases mvs_length_of_mem hd with h4 | h6
  · rw [h4] at hlen
    exact absurd hlen (by norm_num)
  · rw [h6] at hlen
    exact absurd hlen (by norm_num)

/-- **No two members have the same set of links.** -/
theorem descs8_pairwise :
    descs8.Pairwise fun d d' ↦ linkSet (walkD d) ≠ linkSet (walkD d') := by
  have h : descs8.Pairwise fun d d' ↦ maskD d ≠ maskD d' :=
    List.pairwise_map.mp descs8_masks_nodup
  refine h.imp_of_mem ?_
  intro d d' hd hd' hne heq
  exact hne (maskD_eq_of_linkSet_eq (good_of_mem8 hd) (good_of_mem8 hd') heq)

/-- The walks of the lengths four, six and eight. -/
def fam8 : List (List (Step M4)) := descs8.map walkD

theorem length_fam8 : fam8.length = 42160 := by
  rw [fam8, List.length_map, length_descs8]

/-- **The walks are different.** -/
theorem fam8_nodup : fam8.Nodup := by
  rw [fam8]
  refine List.Nodup.map_on ?_ (List.Nodup.of_map maskD descs8_masks_nodup)
  intro a ha b hb hab
  by_contra hne
  exact pairwise_both (fun _ _ h ↦ h.symm) descs8_pairwise a ha b hb hne (by rw [hab])

/-- Two members with one set of links have one walk. -/
theorem walkD_eq_of_linkSet_eq8 {d d' : Desc} (hd : d ∈ descs8) (hd' : d' ∈ descs8)
    (h : linkSet (walkD d) = linkSet (walkD d')) : walkD d = walkD d' := by
  by_contra hne
  have hdd : d ≠ d' := fun e ↦ hne (by rw [e])
  exact pairwise_both (fun _ _ hab ↦ hab.symm) descs8_pairwise d hd d' hd' hdd h

end

end Aperanton.CyclesFourSixEightDifferent4D
