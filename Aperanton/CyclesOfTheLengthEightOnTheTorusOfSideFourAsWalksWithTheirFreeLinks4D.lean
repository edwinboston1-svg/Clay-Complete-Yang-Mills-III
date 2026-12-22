/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SumOverThePairsOfTheCyclesOfTheLengthsFourAndSixByTheTranslationsOfTheTorus4D

/-!
# The cycles of the length eight on the torus of side four, as walks with their free links

## What it binds
`Desc`, `goodD`, `walkD`, `freeD`, `codesD`, `tcodesD`, `maskD`, `ofShapes`, `sites64`, `descs`
of the family of the cycles of the lengths four and six; `shiftD`, `sh`, `sc`, `Valid`, `rep`,
`codesD_shiftD`, `tcodesD_shiftD`, `sc_inj` of the sum over the pairs; `endC`, `adjC`, `dAt`,
`nonAdjB`, `linkCodes` of the walks by moves.

## The statement it supplies
A list `descsO` of 39360 descriptors on the slice `fun _ ↦ 2 * 2`: the 615 shapes of the cycles
of eight steps with no repeated site that no translation keeps, each at the 64 sites, with
three, four or five free links (8448, 23232 and 7680 of them). For every member `d`:

* `goodD d = true` (`good_of_mem_descsO`), so that the statements of the family of the lengths
  four and six on an admitted descriptor hold for it: `walkD d` is a walk from its first site to
  itself with different links, `freeD d` is a mutually free set of its links with `d.fr.length`
  members;
* it has eight moves, and three, four or five free positions (`shape_of_mem_descsO`).

The list `descs8 = descs ++ descsO` holds the 42160 descriptors of the lengths four, six and
eight, every one admitted (`good_of_mem8`).

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the index set of `centred_le_of_expansion_posType` (root 2026)
and of `layer_sub_cycles_posForm` (root 2032), with the length eight in it.

## What it proves
* A truth value `goodD` that holds at a descriptor in range holds at every shift of it
  (`goodD_shiftD`): the walk stays closed (`endC_sh`), the codes of the links stay different
  (the shift of the codes is one to one), and the test of two links of one square does not
  change under a shift of both (`dAt_sc`, `adjC_sc`, `nonAdjB_map_sc`).
* The 615 shapes are kept as 615 natural numbers (the moves in base six, the free positions as
  bits: `shapeOf`), and the kernel evaluates `goodD` at the 615 descriptors at the origin
  (`repsO_good`), the shapes (`shapesO_shape`) and the numbers of the members by their free
  links.

## From which hypotheses
None.

## The domain of the theorems
The slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

namespace Aperanton.CyclesEightOnTheTorus4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairSumFourSix4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCE8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. A truth value that holds at every shift -/

/-- The coordinates of the last site of a walk from a shifted site are the shifted
coordinates. -/
theorem endC_sh : ∀ (js : List ℕ) (c0 c1 c2 y0 y1 y2 : ℕ),
    endC (sh y0 c0) (sh y1 c1) (sh y2 c2) js =
      (sh y0 (endC c0 c1 c2 js).1, sh y1 (endC c0 c1 c2 js).2.1,
        sh y2 (endC c0 c1 c2 js).2.2)
  | [], _, _, _, _, _, _ => rfl
  | j :: js, c0, c1, c2, y0, y1, y2 => by
      have ih := endC_sh js (mv 0 j c0) (mv 1 j c1) (mv 2 j c2) y0 y1 y2
      change endC (mv 0 j (sh y0 c0)) (mv 1 j (sh y1 c1)) (mv 2 j (sh y2 c2)) js = _
      rw [mv_sh, mv_sh, mv_sh]
      exact ih

theorem nodupB_of_nodup : ∀ {l : List ℕ}, l.Nodup → nodupB l = true
  | [], _ => rfl
  | c :: cs, h => by
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
      have h3 : cs.contains c = false := by
        cases hc : cs.contains c
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) h1
      change (!cs.contains c && nodupB cs) = true
      rw [h3, nodupB_of_nodup h2]
      rfl

/-- A code under 192 is the code of an axis at three coordinates under four. -/
theorem code_decomp (x : ℕ) (hx : x < 192) : ∃ a0 a1 a2 r : ℕ, a0 < 4 ∧ a1 < 4 ∧ a2 < 4 ∧
    r < 3 ∧ x = 3 * (a0 + 4 * a1 + 16 * a2) + r :=
  ⟨x / 3 % 4, x / 12 % 4, x / 48 % 4, x % 3, by omega, by omega, by omega, by omega,
    by omega⟩

theorem sc_mod_three {y0 y1 y2 c : ℕ} (hc : c < 192) : sc y0 y1 y2 c % 3 = c % 3 := by
  obtain ⟨a0, a1, a2, r, ha0, ha1, ha2, hr, rfl⟩ := code_decomp c hc
  rw [sc_code ha0 ha1 ha2 hr]
  omega

/-- The difference of two coordinates under four does not change under a shift of both. -/
theorem sh_diff (y a b : ℕ) (ha : a < 4) (hb : b < 4) :
    (sh y b + 4 - sh y a) % 4 = (b + 4 - a) % 4 := by
  unfold sh
  omega

/-- The differences of the coordinates of two codes do not change under a shift of both. -/
theorem dAt_sc {y0 y1 y2 c c' : ℕ} (hc : c < 192) (hc' : c' < 192) {i : ℕ} (hi : i < 3) :
    dAt (sc y0 y1 y2 c) (sc y0 y1 y2 c') i = dAt c c' i := by
  obtain ⟨a0, a1, a2, r, ha0, ha1, ha2, hr, rfl⟩ := code_decomp c hc
  obtain ⟨b0, b1, b2, s, hb0, hb1, hb2, hs, rfl⟩ := code_decomp c' hc'
  rw [sc_code ha0 ha1 ha2 hr, sc_code hb0 hb1 hb2 hs]
  obtain ⟨p0, p1, p2, -⟩ := code_parts (sh_lt y0 a0) (sh_lt y1 a1) (sh_lt y2 a2) hr
  obtain ⟨q0, q1, q2, -⟩ := code_parts (sh_lt y0 b0) (sh_lt y1 b1) (sh_lt y2 b2) hs
  obtain ⟨u0, u1, u2, -⟩ := code_parts ha0 ha1 ha2 hr
  obtain ⟨v0, v1, v2, -⟩ := code_parts hb0 hb1 hb2 hs
  have e0 : 3 * 4 ^ 0 = 3 := by norm_num
  have e1 : 3 * 4 ^ 1 = 12 := by norm_num
  have e2 : 3 * 4 ^ 2 = 48 := by norm_num
  interval_cases i
  · unfold dAt
    rw [e0, p0, q0, u0, v0]
    exact sh_diff y0 a0 b0 ha0 hb0
  · unfold dAt
    rw [e1, p1, q1, u1, v1]
    exact sh_diff y1 a1 b1 ha1 hb1
  · unfold dAt
    rw [e2, p2, q2, u2, v2]
    exact sh_diff y2 a2 b2 ha2 hb2

/-- **The test of two links of one square does not change under a shift of both.** -/
theorem adjC_sc {y0 y1 y2 c c' : ℕ} (hc : c < 192) (hc' : c' < 192) :
    adjC (sc y0 y1 y2 c) (sc y0 y1 y2 c') = adjC c c' := by
  have m1 := sc_mod_three (y0 := y0) (y1 := y1) (y2 := y2) hc
  have m2 := sc_mod_three (y0 := y0) (y1 := y1) (y2 := y2) hc'
  have hd : ∀ i, i < 3 → dAt (sc y0 y1 y2 c) (sc y0 y1 y2 c') i = dAt c c' i :=
    fun i hi ↦ dAt_sc hc hc' hi
  have k0 : c % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have k0' : c' % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have k1 : (c % 3 + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have k2 : (c % 3 + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold adjC
  rw [m1, m2]
  split_ifs with h
  · rw [hd _ k0, hd _ k1, hd _ k2]
  · have k3 : 3 - c % 3 - c' % 3 < 3 := by omega
    rw [hd _ k3, hd _ k0, hd _ k0']

theorem nonAdjB_map_sc {y0 y1 y2 : ℕ} {L : List ℕ} (hL : ∀ c ∈ L, c < 192)
    (h : nonAdjB L = true) : nonAdjB (L.map (sc y0 y1 y2)) = true := by
  unfold nonAdjB at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rw [List.all_eq_true]
  intro x' hx'
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx'
  have h1 := List.all_eq_true.mp (h c hc) c' hc'
  rw [adjC_sc (hL c hc) (hL c' hc')]
  rw [Bool.or_eq_true] at h1 ⊢
  rcases h1 with h1 | h1
  · left
    rw [beq_iff_eq] at h1 ⊢
    rw [h1]
  · exact Or.inr h1

/-- A descriptor in range, from the truth value and the free positions on the walk. -/
theorem valid_of_good {d : Desc} (hg : goodD d = true) (hfr : ∀ i ∈ d.fr, i < d.mvs.length) :
    Valid d := by
  obtain ⟨h0, h1, h2, h3, -, -, -, -, h8, -⟩ := goodD_spec hg
  have hcode : ∀ c ∈ codesD d, c < 192 := by
    intro c hc
    rw [← map_lcode_walkD hg] at hc
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    exact lcode_lt s.1
  exact ⟨h0, h1, h2, h3, hcode, fun c hc ↦ hcode c (h8 c hc), hfr⟩

/-- **The truth value of a descriptor in range holds at every shift of it.** -/
theorem goodD_shiftD (y : ℕ × ℕ × ℕ) {d : Desc} (hv : Valid d) (hg : goodD d = true) :
    goodD (shiftD y d) = true := by
  obtain ⟨-, -, -, h3, h4, h5, h6, h7, h8, h9⟩ := goodD_spec hg
  have hc := codesD_shiftD y hv
  have ht := tcodesD_shiftD y hv
  obtain ⟨-, -, -, -, hcode, htcode, -⟩ := hv
  unfold goodD
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem]
  refine ⟨sh_lt _ _, sh_lt _ _, sh_lt _ _, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · change endC (sh y.1 d.c0) (sh y.2.1 d.c1) (sh y.2.2 d.c2) d.mvs =
      (sh y.1 d.c0, sh y.2.1 d.c1, sh y.2.2 d.c2)
    rw [endC_sh, h5]
  · rw [hc]
    exact nodupB_of_nodup
      (h6.map_on fun a ha b hb hab ↦ sc_inj (hcode a ha) (hcode b hb) hab)
  · rw [ht]
    exact nodupB_of_nodup
      (h7.map_on fun a ha b hb hab ↦ sc_inj (htcode a ha) (htcode b hb) hab)
  · intro x hx
    rw [ht] at hx
    rw [hc]
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨c, h8 c hcm, rfl⟩
  · rw [ht]
    exact nonAdjB_map_sc htcode h9

/-! ## Section 2. The shapes of the cycles of eight steps -/

/-- The digits of a number in base six, the least first. -/
def digits6 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 6 :: digits6 k (n / 6)

/-- The positions of the bits of a number that are set, counted from `i`. -/
def bitsPos : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, i, m =>
      if m % 2 = 1 then i :: bitsPos k (i + 1) (m / 2) else bitsPos k (i + 1) (m / 2)

/-- The shape kept by a number: eight codes of moves in base six, and the free positions as the
bits from `6 ^ 8` on. -/
def shapeOf (n : ℕ) : List ℕ × List ℕ :=
  (digits6 8 (n % 1679616), bitsPos 8 0 (n / 1679616))

-- the 615 shapes as numbers, five to a list
def oc_0 : List ℕ := [12653280, 13213584, 60358896, 60086736, 32903136]
def oc_1 : List ℕ := [32999040, 33387840, 32953680, 33109200, 19387368]
def oc_2 : List ℕ := [19403352, 19934712, 19395792, 32577876, 32719140]
def oc_3 : List ℕ := [33380100, 32673780, 33101460, 19099908, 19123452]
def oc_4 : List ℕ := [19933452, 19115892, 59876856, 59604696, 33463080]
def oc_5 : List ℕ := [32841000, 33417720, 32562360, 33558984, 19947312]
def oc_6 : List ℕ := [19377072, 19939752, 19963296, 33183180, 32833260]
def oc_7 : List ℕ := [33137820, 32554620, 33233724, 19667412, 19375812]
def oc_8 : List ℕ := [19659852, 19675836, 63617628, 124180608, 123901968]
def oc_9 : List ℕ := [70334832, 70289472, 69685536, 43652784, 70009752]
def oc_10 : List ℕ := [69639096, 43327704, 63720732, 63448572, 36373836]
def oc_11 : List ℕ := [36328476, 22839924, 36292836, 63231492, 63620292]
def oc_12 : List ℕ := [36285276, 63185052, 36293556, 63451236, 36370236]
def oc_13 : List ℕ := [63140412, 63236532, 62964372, 35922036, 36918660]
def oc_14 : List ℕ := [22949292, 23325132, 36285816, 63722136, 36323616]
def oc_15 : List ℕ := [63139152, 35914296, 36593400, 22895112, 23037672]
def oc_16 : List ℕ := [63609858, 35966286, 62950302, 63611262, 35958726]
def oc_17 : List ℕ := [62903862, 35968266, 63404586, 63236322, 62964162]
def oc_18 : List ℕ := [36200466, 36918450, 62814042, 22669362, 23323842]
def oc_19 : List ℕ := [35960526, 63675486, 36192726, 36593190, 62812782]
def oc_20 : List ℕ := [22615182, 23036382, 69790092, 43012140, 70169820]
def oc_21 : List ℕ := [42687060, 70123380, 123727452, 123448812, 36852720]
def oc_22 : List ℕ := [63719016, 63446856, 36313800, 36806100, 36033900]
def oc_23 : List ℕ := [36853440, 36808080, 63241296, 62969136, 63078216]
def oc_24 : List ℕ := [23509176, 63718806, 63446646, 36358950, 36079050]
def oc_25 : List ℕ := [63069186, 13325126, 33574982, 20059214, 33249722]
def oc_26 : List ℕ := [19771754, 23511770, 39613968, 39709872, 39664512]
def oc_27 : List ℕ := [39288888, 39430152, 39384792, 40174272, 40128912]
def oc_28 : List ℕ := [40270176, 39894552, 39849192, 39945096, 72879336]
def oc_29 : List ℕ := [73205928, 72801576, 72810648, 73658232, 73386072]
def oc_30 : List ℕ := [73768392, 73301832, 73651752, 73489752, 73256472]
def oc_31 : List ℕ := [73373112, 166952304, 140071968, 86285376, 140961024]
def oc_32 : List ℕ := [140682384, 73203768, 72799416, 126834840, 72886248]
def oc_33 : List ℕ := [73212840, 72847368, 45967032, 73764072, 73297512]
def oc_34 : List ℕ := [73647432, 126850824, 73773144, 73306584, 73695384]
def oc_35 : List ℕ := [73484352, 73251072, 73367712, 126843264, 73493424]
def oc_36 : List ℕ := [73260144, 73415664, 73081548, 73656972, 73384812]
def oc_37 : List ℕ := [72880668, 73207260, 73090620, 73721772, 73021932]
def oc_38 : List ℕ := [73644012, 73443132, 72976572, 73365372, 140399892]
def oc_39 : List ℕ := [86574420, 140914404, 140635764, 126547380, 73087380]
def oc_40 : List ℕ := [73135332, 73017612, 73639692, 126570924, 73726524]
def oc_41 : List ℕ := [73026684, 73687644, 72971172, 73359972, 126563364]
def oc_42 : List ℕ := [73446804, 72980244, 73407924, 73765872, 73299312]
def oc_43 : List ℕ := [73104912, 73720512, 73020672, 72826272, 73535184]
def oc_44 : List ℕ := [73861776, 73379664, 73085472, 72813312, 73388736]
def oc_45 : List ℕ := [167621112, 140491944, 140213304, 140727816, 86863464]
def oc_46 : List ℕ := [73297152, 127394784, 73102752, 73150704, 73017432]
def oc_47 : List ℕ := [127387224, 72823032, 72870984, 73857456, 73375344]
def oc_48 : List ℕ := [127410768, 73539936, 73866528, 73423296, 46530000]
def oc_49 : List ℕ := [73485972, 73252692, 73097172, 73440612, 72974052]
def oc_50 : List ℕ := [72818532, 73084212, 72812052, 73659636, 73536516]
def oc_51 : List ℕ := [73863108, 73668708, 140445324, 140166684, 141055740]
def oc_52 : List ℕ := [87152508, 127114884, 73095012, 73142964, 127107324]
def oc_53 : List ℕ := [72815292, 72863244, 127123308, 73663308, 73711260]
def oc_54 : List ℕ := [143630940, 286158540, 144198804, 143926644, 144191244]
def oc_55 : List ℕ := [143646924, 143911524, 143639364, 151012992, 150740832]
def oc_56 : List ℕ := [177873888, 286349088, 177595248, 286303728, 177871728]
def oc_57 : List ℕ := [286346928, 339978000, 177592008, 286300488, 339970440]
def oc_58 : List ℕ := [144294348, 144022188, 144281388, 252756588, 144335820]
def oc_59 : List ℕ := [144002748, 252711228, 144057180, 77108628, 76836468]
def oc_60 : List ℕ := [144278148, 143578308, 144332580, 143866020, 144271668]
def oc_61 : List ℕ := [143571828, 145095924, 280368516, 143998428, 143531868]
def oc_62 : List ℕ := [144052860, 143819580, 143991948, 143525388, 145088364]
def oc_63 : List ℕ := [280088796, 89831316, 143462388, 89840388, 144102612]
def oc_64 : List ℕ := [287196564, 90316020, 144277788, 143577948, 144332220]
def oc_65 : List ℕ := [143461308, 143787900, 144271308, 143571468, 151814028]
def oc_66 : List ℕ := [286202748, 286163868, 170980788, 144087492, 90223140]
def oc_67 : List ℕ := [76914732, 77241324, 76875852, 130911276, 76901772]
def oc_68 : List ℕ := [77228364, 76785132, 49904796, 89784696, 143454648]
def oc_69 : List ℕ := [89793768, 286871304, 144430536, 90605064, 143997888]
def oc_70 : List ℕ := [143531328, 144052320, 143453568, 143780160, 143991408]
def oc_71 : List ℕ := [143524848, 151806288, 286201488, 286162608, 144415416]
def oc_72 : List ℕ := [90512184, 76914984, 77241576, 130623816, 77163816]
def oc_73 : List ℕ := [77073096, 144278190, 143578350, 144332622, 143866062]
def oc_74 : List ℕ := [280320606, 145377198, 143998470, 143531910, 144052902]
def oc_75 : List ℕ := [143819622, 280040886, 145369638, 90111258, 90120330]
def oc_76 : List ℕ := [143790282, 144094842, 287188794, 90269370, 170980578]
def oc_77 : List ℕ := [144087282, 90222930, 152095482, 286529562, 76906962]
def oc_78 : List ℕ := [77233554, 76829202, 130864626, 76900482, 77227074]
def oc_79 : List ℕ := [76783842, 49897026, 90064638, 90073710, 143782542]
def oc_80 : List ℕ := [286863534, 144422766, 90558414, 144415206, 90511974]
def oc_81 : List ℕ := [152087742, 286528302, 76907214, 77233806, 130577166]
def oc_82 : List ℕ := [77117166, 77071806, 144206808, 286734408, 340617804]
def oc_83 : List ℕ := [286831212, 177422892, 340610244, 286784772, 177143172]
def oc_84 : List ℕ := [286829052, 177420732, 286783692, 177142092, 150533916]
def oc_85 : List ℕ := [150261756, 49357392, 76250688, 76577280, 144099312]
def oc_86 : List ℕ := [144425904, 144060432, 143827152, 143881584, 286737072]
def oc_87 : List ℕ := [144040992, 143807712, 170312424, 144042504, 144091572]
def oc_88 : List ℕ := [144418164, 144013812, 143547252, 143601684, 286735812]
def oc_89 : List ℕ := [143994372, 143527812, 143995884, 253236192, 143827872]
def oc_90 : List ℕ := [143882304, 253190832, 143549232, 143603664, 143814912]
def oc_91 : List ℕ := [143542752, 144040632, 143807352, 143994192, 143527632]
def oc_92 : List ℕ := [76627032, 76354872, 49349622, 76249398, 76575990]
def oc_93 : List ℕ := [170312214, 144320934, 144274314, 40285814, 39960734]
def oc_94 : List ℕ := [73551182, 73877774, 73473422, 73482494, 167624150]
def oc_95 : List ℕ := [140743814, 86957222, 73875614, 73471262, 127506686]
def oc_96 : List ℕ := [73558094, 73884686, 73519214, 46638878, 73753394]
def oc_97 : List ℕ := [73552514, 73879106, 73762466, 141071738, 87246266]
def oc_98 : List ℕ := [127219226, 73759226, 73807178, 144302786, 286830386]
def oc_99 : List ℕ := [146795760, 147697776, 147425616, 146782800, 92957328]
def oc_100 : List ℕ := [147671856, 147555216, 147393216, 147276576, 147130344]
def oc_101 : List ℕ := [147651336, 147379176, 147110904, 93246552, 147625416]
def oc_102 : List ℕ := [147547656, 147346776, 147269016, 147216096, 146943936]
def oc_103 : List ℕ := [147464928, 147203136, 147008736, 146924496, 146730096]
def oc_104 : List ℕ := [147439008, 93535776, 147169656, 146897496, 147799512]
def oc_105 : List ℕ := [147156696, 147001176, 146878056, 146722536, 147767112]
def oc_106 : List ℕ := [93825000, 153513864, 154415880, 154143720, 181123416]
def oc_107 : List ℕ := [180843696, 153848268, 154369260, 154097100, 181122156]
def oc_108 : List ℕ := [180842436, 154182672, 154517076, 394372416, 367492080]
def oc_109 : List ℕ := [313705488, 394707000, 367820184, 313994712, 293759652]
def oc_110 : List ℕ := [293059812, 293720772, 293481012, 293014452, 293442132]
def oc_111 : List ℕ := [360132132, 307155540, 360124572, 306875820, 198026580]
def oc_112 : List ℕ := [394371876, 197578164, 393705732, 313873644, 184137996]
def oc_113 : List ℕ := [157477980, 157244700, 197746680, 394706280, 393704472]
def oc_114 : List ℕ := [197633928, 313593744, 184192680, 157759464, 157292904]
def oc_115 : List ℕ := [293806566, 293340006, 293527926, 293294646, 360458766]
def oc_116 : List ℕ := [360451206, 394370586, 198082314, 197298234, 394040106]
def oc_117 : List ℕ := [183858066, 157431330, 156964770, 394704990, 197802414]
def oc_118 : List ℕ := [394038846, 197353998, 183912750, 157712814, 157012974]
def oc_119 : List ℕ := [313220364, 366851436, 393705852, 313509588, 367179540]
def oc_120 : List ℕ := [394040436, 313332288, 313052388, 306613464, 306333744]
def oc_121 : List ℕ := [293174376, 292895736, 147467606, 147454646, 93629174]
def oc_122 : List ℕ := [147802190, 147782750, 93918398, 154185710, 154520114]

/-- The numbers of the 615 shapes. -/
def shapeCodesO : List ℕ :=
  oc_0 ++ (oc_1 ++ (oc_2 ++ (oc_3 ++ (oc_4 ++ (oc_5 ++ (oc_6 ++ (oc_7 ++ (oc_8 ++ (oc_9 ++ (
    oc_10 ++ (oc_11 ++ (oc_12 ++ (oc_13 ++ (oc_14 ++ (oc_15 ++ (oc_16 ++ (oc_17 ++ (oc_18 ++ (
    oc_19 ++ (oc_20 ++ (oc_21 ++ (oc_22 ++ (oc_23 ++ (oc_24 ++ (oc_25 ++ (oc_26 ++ (oc_27 ++ (
    oc_28 ++ (oc_29 ++ (oc_30 ++ (oc_31 ++ (oc_32 ++ (oc_33 ++ (oc_34 ++ (oc_35 ++ (oc_36 ++ (
    oc_37 ++ (oc_38 ++ (oc_39 ++ (oc_40 ++ (oc_41 ++ (oc_42 ++ (oc_43 ++ (oc_44 ++ (oc_45 ++ (
    oc_46 ++ (oc_47 ++ (oc_48 ++ (oc_49 ++ (oc_50 ++ (oc_51 ++ (oc_52 ++ (oc_53 ++ (oc_54 ++ (
    oc_55 ++ (oc_56 ++ (oc_57 ++ (oc_58 ++ (oc_59 ++ (oc_60 ++ (oc_61 ++ (oc_62 ++ (oc_63 ++ (
    oc_64 ++ (oc_65 ++ (oc_66 ++ (oc_67 ++ (oc_68 ++ (oc_69 ++ (oc_70 ++ (oc_71 ++ (oc_72 ++ (
    oc_73 ++ (oc_74 ++ (oc_75 ++ (oc_76 ++ (oc_77 ++ (oc_78 ++ (oc_79 ++ (oc_80 ++ (oc_81 ++ (
    oc_82 ++ (oc_83 ++ (oc_84 ++ (oc_85 ++ (oc_86 ++ (oc_87 ++ (oc_88 ++ (oc_89 ++ (oc_90 ++ (
    oc_91 ++ (oc_92 ++ (oc_93 ++ (oc_94 ++ (oc_95 ++ (oc_96 ++ (oc_97 ++ (oc_98 ++ (oc_99 ++ (
    oc_100 ++ (oc_101 ++ (oc_102 ++ (oc_103 ++ (oc_104 ++ (oc_105 ++ (oc_106 ++ (oc_107 ++ (
    oc_108 ++ (oc_109 ++ (oc_110 ++ (oc_111 ++ (oc_112 ++ (oc_113 ++ (oc_114 ++ (oc_115 ++ (
    oc_116 ++ (oc_117 ++ (oc_118 ++ (oc_119 ++ (oc_120 ++ (oc_121 ++ (oc_122))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))

/-- The 615 shapes of the cycles of eight steps that no translation keeps. -/
def shapesO : List (List ℕ × List ℕ) := shapeCodesO.map shapeOf

/-- The descriptors of the 39360 cycles of the length eight. -/
def descsO : List Desc := ofShapes shapesO

theorem length_shapesO : shapesO.length = 615 := by decide +kernel

theorem length_descsO : descsO.length = 39360 := by decide +kernel

-- the kernel evaluates the truth value at the 615 descriptors at the origin
theorem repsO_good : (shapesO.map rep).all goodD = true := by decide +kernel

/-- Every shape has eight moves and three, four or five free positions, all on the walk. -/
theorem shapesO_shape : shapesO.all (fun s ↦ s.1.length == 8 &&
    ((s.2.length == 3 || s.2.length == 4 || s.2.length == 5) &&
      s.2.all fun i ↦ decide (i < 8))) = true := by decide +kernel

/-! ## Section 3. The members -/

theorem mem_ofShapes {shp : List (List ℕ × List ℕ)} {d : Desc} (hd : d ∈ ofShapes shp) :
    ∃ s ∈ shp, ∃ c ∈ sites64, d = shiftD c (rep s) := by
  unfold ofShapes at hd
  obtain ⟨s, hs, hd2⟩ := List.mem_flatMap.mp hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd2
  obtain ⟨a0, a1, a2⟩ := mem_sites64.mp hc
  exact ⟨s, hs, c, hc, (shiftD_zero_coords c a0 a1 a2 s).symm⟩

theorem shape_of_mem_shapesO {s : List ℕ × List ℕ} (hs : s ∈ shapesO) :
    s.1.length = 8 ∧ (s.2.length = 3 ∨ s.2.length = 4 ∨ s.2.length = 5) ∧
      ∀ i ∈ s.2, i < 8 := by
  have h := List.all_eq_true.mp shapesO_shape s hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1, or_assoc.mp h.2.1, h.2.2⟩

theorem rep_good {s : List ℕ × List ℕ} (hs : s ∈ shapesO) : goodD (rep s) = true :=
  List.all_eq_true.mp repsO_good (rep s) (List.mem_map.mpr ⟨s, hs, rfl⟩)

theorem rep_valid {s : List ℕ × List ℕ} (hs : s ∈ shapesO) : Valid (rep s) := by
  obtain ⟨h1, -, h3⟩ := shape_of_mem_shapesO hs
  refine valid_of_good (rep_good hs) fun i hi ↦ ?_
  change i < s.1.length
  rw [h1]
  exact h3 i hi

/-- **Every member of the list is admitted.** -/
theorem good_of_mem_descsO {d : Desc} (hd : d ∈ descsO) : goodD d = true := by
  obtain ⟨s, hs, c, -, rfl⟩ := mem_ofShapes hd
  exact goodD_shiftD c (rep_valid hs) (rep_good hs)

/-- **Every member has eight moves and three, four or five free positions.** -/
theorem shape_of_mem_descsO {d : Desc} (hd : d ∈ descsO) :
    d.mvs.length = 8 ∧ (d.fr.length = 3 ∨ d.fr.length = 4 ∨ d.fr.length = 5) := by
  obtain ⟨s, hs, c, -, rfl⟩ := mem_ofShapes hd
  obtain ⟨h1, h2, -⟩ := shape_of_mem_shapesO hs
  exact ⟨h1, h2⟩

theorem valid_of_mem_descsO {d : Desc} (hd : d ∈ descsO) : Valid d := by
  have hg := good_of_mem_descsO hd
  obtain ⟨s, hs, c, -, rfl⟩ := mem_ofShapes hd
  obtain ⟨h1, -, h3⟩ := shape_of_mem_shapesO hs
  refine valid_of_good hg fun i hi ↦ ?_
  change i < s.1.length
  rw [h1]
  exact h3 i hi

theorem length_walkD_of_mem_descsO {d : Desc} (hd : d ∈ descsO) : (walkD d).length = 8 := by
  rw [length_walkD]
  exact (shape_of_mem_descsO hd).1

set_option maxHeartbeats 4000000 in
-- the kernel counts the members by the number of their free positions
theorem count_descsO_three : (descsO.filter fun d ↦ d.fr.length == 3).length = 8448 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- the kernel counts the members by the number of their free positions
theorem count_descsO_four : (descsO.filter fun d ↦ d.fr.length == 4).length = 23232 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- the kernel counts the members by the number of their free positions
theorem count_descsO_five : (descsO.filter fun d ↦ d.fr.length == 5).length = 7680 := by
  decide +kernel

/-! ## Section 4. The cycles of the lengths four, six and eight -/

/-- The descriptors of the lengths four, six and eight. -/
def descs8 : List Desc := descs ++ descsO

theorem length_descs8 : descs8.length = 42160 := by
  rw [descs8, List.length_append, length_descs, length_descsO]

theorem good_of_mem8 {d : Desc} (hd : d ∈ descs8) : goodD d = true := by
  rcases List.mem_append.mp hd with h | h
  · exact good_of_mem h
  · exact good_of_mem_descsO h

end

end Aperanton.CyclesEightOnTheTorus4D
