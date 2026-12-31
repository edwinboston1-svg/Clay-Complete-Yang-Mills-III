/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D
import Aperanton.LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D
import Aperanton.LayerReflInstances4D

/-!
# The correlators of a rung have the mirrors of the plane, of the layer and of the exchange

Namespace `Aperanton.CorrelatorsOfARungHaveTheMirrorsOfThePlaneTheLayerAndTheExchange4D`.

## What it proves

`wordCorr F ℓ M₁ K β m w` is Wilson's mean, at the rung `m`, of the product of the rescaled cube
field over the cells of a finite word `w`; at the word of `k` cells it is `rungCorr` at `k` points
(`wordCorr_cfg`).

1. `layer_mirror_at_rung`: THE MIRROR OF THE TIME THROUGH A LAYER OF TIME-LIKE LINKS, for finitely
   many words of any lengths whose cells have times from `0` to under half the side of the torus
   less one, with real coefficients: the sum over the pairs of the words, the first one taken by
   `v 0 ↦ - v 0 - 2`, is nonnegative at every rung. With the mirror through a plane of sites
   (`time_mirror_at_rung`, `v 0 ↦ - v 0 - 1`) the correlators have positive sums at every
   distance of the time, odd and even.
2. `mirrors_of_rung`: ALONG A COLD SCHEDULE the correlators of every rung are `Mirrors`: they do
   not change under the shifts, the permutations of the axes and the mirror of the time, and their
   sums over the pairs of four words of at most `κ` cells in the cube of half side `rungRadius`
   are at least `- rungLoss` in the two mirrors of the time and in the mirror of the exchange of
   the time and the first axis.
3. `tendsto_rungLoss`: THE LOSS TIMES ANY POWER `D ^ m` TENDS TO ZERO along the rungs;
   `eventually_le_rungRadius`: the half side times the spacing exceeds every number.

## From which hypotheses

A faithful carrier, the two-loop spacing, a cold schedule (`ColdSchedule`) and `m ≤ K m`. The
mirror through a layer takes a coupling `0 ≤ β m` alone.

## The row in the library

`layer_refl_pos` (`LayerReflectionConfig4D`) is the positivity through a layer for functions of the
configuration that read the half and are invariant at the two ends; its instances
(`LayerReflInstances4D`) are the layer fields and the sums over the slices of a tube. Here it is
read at the sums of products of the cube field, which are the words. The mirror through a plane
of sites and the mirror of the exchange at a rung are statements of
`LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D`.

## The constants at the values the hypotheses force

`rungLoss` is `288 / 5 ((1 + 2 z) ^ κ) ^ 2 √(2 / 19 (19 / 160) ^ (2 ^ K m))` with the scale
`z = c · 16 ^ m` of the field: the exponent `2 ^ K m` of the loss is ahead of every power of
`16 ^ m`. `rungRadius` is a quarter of the half side of the torus in cells, less two.

## The controls

At one word the sum in the mirror through a layer is the correlator of a word and its image, a
reflected second moment. For the field that is one at every cell all sums are the squares of the
sums of the coefficients.

## The field it works towards

The common modulus of the correlators at the configurations with gaps in four directions
(`Mirrors.move`), and with it the invariance of their limits under the rotations without the
hypothesis `ShellModulus` of the end theorem
`complete_of_cold_schedule_and_productBound_from_three`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.CorrelatorsOfARungHaveTheMirrorsOfThePlaneTheLayerAndTheExchange4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.CompactSimpleGaugeData4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClaySpecLatticeVariance4D (aff)
open Aperanton.ContinuumO4Restoration4D (plaqCubeCellField)
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.SecondMirrorAlongAColdSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulTwoLoopBetaSchedule)
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
  (faithfulTwoLoopBetaSchedule_pos_of_floor)
open Aperanton.ContinuumRungBridge4D (reflLinkConfig0 isNegHalfLink)
open Aperanton.WilsonTimeSymmetries4D (shift0Conf shift0Site)
open Aperanton.LayerReflectionConfig4D Aperanton.LayerReflInstances4D
open Aperanton.CubeFieldHalfSupport4D
open Aperanton.LimitsHaveTwoMirrors4D
open Aperanton.MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D

noncomputable section

/-! ## 1. Words of cells -/

/-- Every word is the word of a configuration. -/
lemma exists_cfg (w : Multiset Cell) : ∃ n : Fin w.card → Cell, cfg n = w := by
  induction w using Quotient.inductionOn with
  | _ l => exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩

lemma cfg_append {k k' : ℕ} (x : Fin k → Cell) (y : Fin k' → Cell) :
    cfg (Fin.append x y) = cfg x + cfg y := by
  unfold cfg
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append,
    ← Multiset.coe_add]

lemma cfg_map {ι : Type*} [Fintype ι] (n : ι → Cell) (g : Cell → Cell) :
    (cfg n).map g = cfg fun i ↦ g (n i) := Multiset.map_map _ _ _

lemma mem_cfg {ι : Type*} [Fintype ι] (n : ι → Cell) (i : ι) : n i ∈ cfg n :=
  Multiset.mem_map_of_mem n (Finset.mem_univ i)

lemma timeBack_eq (n : Cell) : timeBack n = actIdx (reflAxis 0) n := by
  funext ν
  by_cases h : ν = 0
  · rw [h, timeBack_zero]
    rfl
  · rw [timeBack_ne _ h]
    unfold actIdx
    rw [reflAxis_neg_apply, decide_eq_false h, ite_eq_right Bool.false_ne_true, reflAxis_perm,
      Equiv.Perm.one_apply]

/-! ## 2. The correlators of a rung at the words -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE CORRELATOR OF A RUNG AT A WORD OF CELLS**: Wilson's mean of the product of the rescaled
    cube field over the cells of the word. -/
def wordCorr (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (m : ℕ) (w : Multiset Cell) : ℝ :=
  ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) fun U ↦
    (w.map fun n ↦ rungField F ℓ M₁ K β m
      (idxSite (cube4 (twoLoopTorusSide M₁ K m)) n) U).prod

variable (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ)

omit [T2Space G] [SecondCountableTopology G] in
lemma wordCorr_cfg {k : ℕ} (m : ℕ) (n : Fin k → Cell) :
    wordCorr F ℓ M₁ K β m (cfg n) = rungCorr F ℓ M₁ K β k m n := by
  rw [rungCorr_eq]
  unfold wordCorr cfg
  congr 1
  funext U
  rw [Multiset.map_map]
  rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- The sums over the pairs of four words are the sums over the pairs of their configurations. -/
lemma sum_words (m : ℕ) {w : Fin 4 → Multiset Cell} {n : ∀ i, Fin (w i).card → Cell}
    (hn : ∀ i, cfg (n i) = w i) (A : Cell → Cell) (a : Fin 4 → ℝ) :
    ∑ i, ∑ j, a i * a j * wordCorr F ℓ M₁ K β m ((w i).map A + w j)
      = ∑ i, ∑ j, a i * a j * rungCorr F ℓ M₁ K β ((w i).card + (w j).card) m
        (Fin.append (fun l ↦ A (n i l)) (n j)) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have e : cfg (fun l ↦ A (n i l)) = (w i).map A :=
    (cfg_map (n i) A).symm.trans (congrArg _ (hn i))
  rw [← wordCorr_cfg, cfg_append, e, hn]

lemma wordCorr_shift (m : ℕ) (v : Cell) (w : Multiset Cell) :
    wordCorr F ℓ M₁ K β m (w.map (· + v)) = wordCorr F ℓ M₁ K β m w := by
  obtain ⟨n, hn⟩ := exists_cfg w
  have e : w.map (· + v) = cfg fun i ↦ n i + v :=
    (congrArg _ hn.symm).trans (cfg_map n (· + v))
  rw [e, wordCorr_cfg, rungCorr_shift, ← wordCorr_cfg, hn]

lemma wordCorr_act (m : ℕ) (g : SignedPerm4) (w : Multiset Cell) :
    wordCorr F ℓ M₁ K β m (w.map (actIdx g)) = wordCorr F ℓ M₁ K β m w := by
  obtain ⟨n, hn⟩ := exists_cfg w
  have e : w.map (actIdx g) = cfg fun i ↦ actIdx g (n i) :=
    (congrArg _ hn.symm).trans (cfg_map n (actIdx g))
  rw [e, wordCorr_cfg, rungCorr_act, ← wordCorr_cfg, hn]

/-- The field of a cell at the mirror image of a configuration through a layer. -/
lemma rungField_layerRefl (m : ℕ) (p : Cell)
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungField F ℓ M₁ K β m (idxSite _ p) (layerRefl U)
      = rungField F ℓ M₁ K β m (idxSite _ (actIdx (reflAxis 0) p - oneTime)) U := by
  have e1 : shift0Conf (-1) U
      = shiftConfig (idxSite (cube4 (twoLoopTorusSide M₁ K m)) oneTime) U := by
    funext e
    obtain ⟨x, μ⟩ := e
    have hx : x = shift0Site (-1) x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) oneTime := by
      funext ν
      by_cases h : ν = 0
      · subst h
        change x 0 = Function.update x 0 (x 0 + ((-1 : ℤ) : ZMod _)) 0
          + ((oneTime 0 : ℤ) : ZMod _)
        rw [Function.update_self, oneTime_zero, add_assoc, ← Int.cast_add]
        norm_num
      · change x ν = Function.update x 0 (x 0 + ((-1 : ℤ) : ZMod _)) ν
          + ((oneTime ν : ℤ) : ZMod _)
        rw [Function.update_of_ne h, oneTime_ne h, Int.cast_zero, add_zero]
    change U (shift0Site (-1) x, μ) = _
    conv_rhs => rw [hx]
    exact (shiftConfig_apply _ U _ μ).symm
  have e2 : idxSite (cube4 (twoLoopTorusSide M₁ K m)) (actIdx (reflAxis 0) p)
      = idxSite _ (actIdx (reflAxis 0) p - oneTime) + idxSite _ oneTime := by
    rw [← idxSite_add, sub_add_cancel]
  rw [layerRefl_def, rungField_refl, e1, e2, rungField_shift]

/-- **THE MIRROR OF THE TIME THROUGH A LAYER AT A RUNG**, for words whose cells have times from `0`
    to under half the side of the torus less one. -/
theorem layer_mirror_at_rung (m : ℕ) (hβ : 0 ≤ β m) (hK : 1 ≤ K m) {I : Type*} (S : Finset I)
    (κ : I → ℕ) (n : ∀ i, Fin (κ i) → Cell) (c : I → ℝ)
    (hn : ∀ i ∈ S, ∀ l, 0 ≤ n i l 0 ∧ n i l 0 + 1 < (2 ^ K m * dyadicConfBase M₁ m : ℕ)) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * rungCorr F ℓ M₁ K β (κ i + κ j) m
      (Fin.append (fun l ↦ actIdx (reflAxis 0) (n i l) - oneTime) (n j)) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hbase : 0 < dyadicConfBase M₁ m :=
    dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) m
  have h2 : 2 ≤ 2 ^ K m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K m := Nat.pow_le_pow_right two_pos hK
  obtain ⟨q, hq, hq0⟩ : ∃ q, 2 ^ K m * dyadicConfBase M₁ m = q + 1 ∧ 0 < q :=
    ⟨2 ^ K m * dyadicConfBase M₁ m - 1, by have := Nat.mul_le_mul h2 hbase; omega,
      by have := Nat.mul_le_mul h2 hbase; omega⟩
  have hside : twoLoopTorusSide M₁ K m = 2 * (q + 1) := by
    unfold twoLoopTorusSide
    rw [hq]
  have hN : cube4 (twoLoopTorusSide M₁ K m)
      = cons4 (2 * (q + 1)) fun _ ↦ twoLoopTorusSide M₁ K m := by
    funext μ
    refine Fin.cases ?_ (fun _ ↦ rfl) μ
    exact hside
  have hqN : q < cube4 (twoLoopTorusSide M₁ K m) 0 := by
    change q < twoLoopTorusSide M₁ K m
    rw [hside]
    omega
  rw [← expect_image F ℓ M₁ K β m (T := layerRefl)
    (A := fun p ↦ actIdx (reflAxis 0) p - oneTime) (rungField_layerRefl F ℓ M₁ K β m) S κ n c]
  refine layer_refl_pos hN hq0 hs (charPlaq_conj G F.rep) (continuous_charFeat F.rep)
    (charPlaq_feat F.rep) hβ
    (F := fun U ↦ ∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l)) U) ?_ ?_ ?_
  · exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun l _ ↦ continuous_rungField F ℓ M₁ K β m _)
  · intro U V hUV
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have h1 := hn i hi l
    rw [hq] at h1
    have h := plaqCubeCellField_notNegHalf F.wilsonPlaq hqN
      (x := idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i l)) (k := n i l 0) h1.1
      (by have := h1.2; push_cast at this; linarith) rfl U V hUV
    unfold rungField faithfulRescaledCubeField aff
    rw [h]
  · refine EndInv.of_gauge_inv (fun g U ↦ ?_) q
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have h : plaqCubeCellField F.wilsonPlaq (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i l))
        (gaugeTransform4D g U) = plaqCubeCellField F.wilsonPlaq (idxSite _ (n i l)) U :=
      plaqCubeCellField_gauge_inv_of_conj (charPlaq_conj G F.rep) _ g U
    unfold rungField faithfulRescaledCubeField aff
    rw [h]

end Rung

/-! ## 3. The mirrors of a rung along a cold schedule -/

/-- the half side, in cells, of the cube of the words of a rung: a quarter of the half side of the
    torus, less two -/
def rungRadius (M₁ : ℕ) (K : ℕ → ℕ) (m : ℕ) : ℤ :=
  ((2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) : ℤ) - 2

section Loss

variable {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}

/-- the loss of the mirror of the exchange at a rung, for four words of at most `κ` cells -/
def rungLoss (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) (K : ℕ → ℕ) (κ m : ℕ) : ℝ :=
  288 / 5 * ((1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ) ^ 2
    * √(2 / 19 * (19 / 160) ^ 2 ^ K m)

/-- **THE LOSS IS BELOW EVERY POWER** along the rungs. -/
lemma tendsto_rungLoss (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) (κ : ℕ) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun m ↦ D ^ m * rungLoss F ℓ M₁ K κ m) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (F.c_R⁻¹ * ((M₁ : ℝ) / ℓ) ^ 4) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have h := F.hc_R_pos
    rw [hc]
    positivity
  have h1 := (tendsto_schedule_loss K hK (D := D * (16 ^ κ) ^ 2) (by positivity)).const_mul
    (288 / 5 * ((1 + c) ^ κ) ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) h1
  · unfold rungLoss
    positivity
  · have h16 : (1 : ℝ) ≤ 16 ^ m := one_le_pow₀ (by norm_num)
    have h2 : 1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m
        ≤ (1 + c) * 16 ^ m := by
      rw [two_scale_eq, ← hc]
      linarith
    have h3 : 0 ≤ 1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m := by
      rw [two_scale_eq, ← hc]
      positivity
    have h4 : ((1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ) ^ 2
        ≤ (((1 + c) * 16 ^ m) ^ κ) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg h3 κ) (pow_le_pow_left₀ h3 h2 κ) 2
    have h5 : (((1 + c) * 16 ^ m) ^ κ) ^ 2 = ((1 + c) ^ κ) ^ 2 * ((16 ^ κ) ^ 2) ^ m := by
      rw [mul_pow, mul_pow]
      congr 1
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h5] at h4
    have hr : 0 ≤ √(2 / 19 * (19 / 160 : ℝ) ^ 2 ^ K m) := Real.sqrt_nonneg _
    have hDm : 0 ≤ D ^ m := pow_nonneg hD.le m
    unfold rungLoss
    calc D ^ m * (288 / 5 * ((1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ) ^ 2
          * √(2 / 19 * (19 / 160) ^ 2 ^ K m))
        ≤ D ^ m * (288 / 5 * (((1 + c) ^ κ) ^ 2 * ((16 ^ κ) ^ 2) ^ m)
          * √(2 / 19 * (19 / 160) ^ 2 ^ K m)) := by gcongr
      _ = 288 / 5 * ((1 + c) ^ κ) ^ 2 * ((D * (16 ^ κ) ^ 2) ^ m
          * √(2 / 19 * (19 / 160) ^ 2 ^ K m)) := by
        rw [mul_pow D]
        ring

end Loss

/-- The half side of the cube of the words exceeds every multiple of the inverse spacing. -/
lemma eventually_le_rungRadius {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) (R : ℝ) :
    ∀ᶠ m in atTop, R / twoLoopSpacing ℓ M₁ m ≤ (rungRadius M₁ K m : ℝ) := by
  obtain ⟨ha, hprod, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hK1 : Tendsto (fun m ↦ K m - 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.sub_le_sub_right (hK m) 1) (tendsto_sub_atTop_nat 1)
  have hside : Tendsto (fun m ↦ (2 : ℝ) ^ (K m - 1) * ℓ) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK1).atTop_mul_const hℓ
  filter_upwards [hside.eventually_ge_atTop (2 * R + 1),
    ha0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with m h1 h2
  have ham := ha m
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (K m - 1) * dyadicConfBase M₁ m := ⟨_, rfl⟩
  have hqa : (q : ℝ) * twoLoopSpacing ℓ M₁ m = 2 ^ (K m - 1) * ℓ := by
    rw [hq]
    push_cast
    rw [mul_assoc, hprod m]
  unfold rungRadius
  rw [← hq, div_le_iff₀ ham, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  obtain ⟨p, hp⟩ : ∃ p, p = q / 2 := ⟨_, rfl⟩
  rw [← hp]
  have hs : (q : ℝ) ≤ 2 * (p : ℝ) + 1 := by
    exact_mod_cast (by omega : q ≤ 2 * p + 1)
  have h3 := mul_le_mul_of_nonneg_right hs ham.le
  rw [hqa, add_mul, one_mul, mul_assoc] at h3
  rw [sub_mul]
  linarith

section Schedule

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE CORRELATORS OF EVERY RUNG OF A COLD SCHEDULE HAVE THE THREE MIRRORS.** -/
theorem mirrors_of_rung (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) (K : ℕ → ℕ) (m : ℕ)
    (hK : 1 ≤ K m) (κ : ℕ) :
    Mirrors (wordCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) m) (rungRadius M₁ K m) κ
      (rungLoss F ℓ M₁ K κ m) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = faithfulTwoLoopBetaSchedule F b e := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β m := by
    rw [hβ]
    exact (faithfulTwoLoopBetaSchedule_pos_of_floor F hcs.1 hcs.2.1 m).le
  rw [← hβ]
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (K m - 1) * dyadicConfBase M₁ m := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = q / 2 := ⟨_, rfl⟩
  have hΛ : rungRadius M₁ K m = (p : ℤ) - 2 := by
    unfold rungRadius
    rw [← hq, ← hp]
  have hqK : 2 ^ K m * dyadicConfBase M₁ m = 2 * q := by
    obtain ⟨k, hk⟩ : ∃ k, K m = k + 1 := ⟨K m - 1, by omega⟩
    rw [hq, hk, Nat.add_sub_cancel, pow_succ]
    ring
  have hz := canonicalCubeScale_nonneg F ℓ M₁ m
  have hloss0 : 0 ≤ rungLoss F ℓ M₁ K κ m := by
    unfold rungLoss
    positivity
  rw [hΛ]
  exact
    { shift := wordCorr_shift F ℓ M₁ K β m
      perm := fun σ w ↦ wordCorr_act F ℓ M₁ K β m (ofPerm σ) w
      refl := fun w ↦ by
        have h : timeBack = actIdx (reflAxis 0) := funext timeBack_eq
        rw [h]
        exact wordCorr_act F ℓ M₁ K β m (reflAxis 0) w
      nonneg := hloss0
      site := fun w a hc hA ha ↦ by
        choose n hn using fun i ↦ exists_cfg (w i)
        have h : timeBack = actIdx (reflAxis 0) := funext timeBack_eq
        rw [h, sum_words F ℓ M₁ K β m hn]
        refine (neg_nonpos.mpr hloss0).trans (time_mirror_at_rung F ℓ M₁ K β m Finset.univ
          (fun i ↦ (w i).card) n a fun i _ l ↦ ?_)
        have h1 := hA i (n i l) (by rw [← hn i]; exact mem_cfg (n i) l)
        have h2 := (abs_le.mp (h1.1 0)).2
        refine ⟨by linarith [h1.2], ?_⟩
        rw [hqK]
        push_cast
        have h3 : (p : ℤ) ≤ q := by exact_mod_cast (by omega : p ≤ q)
        linarith [h1.2]
      layer := fun w a hc hA ha ↦ by
        choose n hn using fun i ↦ exists_cfg (w i)
        have h : timeBack = actIdx (reflAxis 0) := funext timeBack_eq
        rw [h, sum_words F ℓ M₁ K β m hn (fun v ↦ actIdx (reflAxis 0) v - oneTime)]
        refine (neg_nonpos.mpr hloss0).trans (layer_mirror_at_rung F ℓ M₁ K β m hβ0 hK
          Finset.univ (fun i ↦ (w i).card) n a fun i _ l ↦ ?_)
        have h1 := hA i (n i l) (by rw [← hn i]; exact mem_cfg (n i) l)
        have h2 := (abs_le.mp (h1.1 0)).2
        refine ⟨by linarith [h1.2], ?_⟩
        rw [hqK]
        push_cast
        have h3 : (p : ℤ) ≤ q := by exact_mod_cast (by omega : p ≤ q)
        linarith [h1.2]
      exch := fun w a hc hA ha ↦ by
        choose n hn using fun i ↦ exists_cfg (w i)
        have hqpos : 0 < q := by
          rw [hq]
          exact Nat.mul_pos (Nat.two_pow_pos _)
            (dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) m)
        have e1 : ∑ i, ∑ j, a i * a j * wordCorr F ℓ M₁ K β m
              ((w i).map (fun v ↦ v ∘ Equiv.swap 0 1) + w j)
            = ∑ i, ∑ j, a i * a j * rungCorr F ℓ M₁ K β ((w i).card + (w j).card) m
              (Fin.append (fun l ↦ actIdx exch (n i l + fun _ ↦ (p : ℤ)))
                fun l ↦ n j l + fun _ ↦ (p : ℤ)) := by
          rw [sum_words F ℓ M₁ K β m hn (fun v ↦ v ∘ Equiv.swap 0 1)]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [← rungCorr_shift F ℓ M₁ K β _ m (fun _ ↦ (p : ℤ))]
          congr 1
          funext l
          induction l using Fin.addCases with
          | left l =>
            rw [Fin.append_left, Fin.append_left]
            rfl
          | right l => rw [Fin.append_right, Fin.append_right]
        rw [e1]
        have key := exchange_mirror_at_rung F ℓ hcs K m hK (r := q - 1)
          (by rw [← hq]; omega) Finset.univ (fun i ↦ (w i).card)
          (fun i l ↦ n i l + fun _ ↦ (p : ℤ)) a fun i _ l ↦ by
            have h1 := hA i (n i l) (by rw [← hn i]; exact mem_cfg (n i) l)
            have h4 : 3 ≤ n i l 0 - n i l 1 := h1.2
            refine ⟨fun ν ↦ ?_, ?_⟩
            · have h2 := abs_le.mp (h1.1 ν)
              have h3 : (p : ℤ) + p ≤ q := by exact_mod_cast (by omega : p + p ≤ q)
              have h5 : ((q - 1 : ℕ) : ℤ) = q - 1 := by
                rw [Nat.cast_sub hqpos]
                rfl
              rw [Pi.add_apply, h5]
              constructor <;> linarith [h2.1, h2.2]
            · rw [Pi.add_apply, Pi.add_apply]
              linarith
        rw [← hβ] at key
        refine le_trans (neg_le_neg ?_) key
        have h1 : ∑ i, |a i| * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
              ^ (w i).card
            ≤ 4 * (1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ := by
          have h2 : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
              |a i| * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ (w i).card
                ≤ (1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ := fun i _ ↦ by
            have h3 : (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ (w i).card
                ≤ (1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ :=
              (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
                (pow_le_pow_right₀ (by linarith) (hc i))
            calc |a i| * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ (w i).card
                ≤ 1 * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ (w i).card :=
                  mul_le_mul_of_nonneg_right (ha i) (by positivity)
              _ ≤ _ := by rw [one_mul]; exact h3
          have h4 := Finset.sum_le_card_nsmul _ _ _ h2
          rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
        have h0 : 0 ≤ ∑ i, |a i| * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
            ^ (w i).card :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity)
        have h5 := pow_le_pow_left₀ h0 h1 2
        have hr : 0 ≤ √(2 / 19 * (19 / 160 : ℝ) ^ 2 ^ K m) := Real.sqrt_nonneg _
        unfold rungLoss
        calc 18 / 5 * (∑ i, |a i| * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
              ^ (w i).card) ^ 2 * √(2 / 19 * (19 / 160) ^ 2 ^ K m)
            ≤ 18 / 5 * (4 * (1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ) ^ 2
              * √(2 / 19 * (19 / 160) ^ 2 ^ K m) := by gcongr
          _ = 288 / 5 * ((1 + 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ) ^ 2
              * √(2 / 19 * (19 / 160) ^ 2 ^ K m) := by ring }

end Schedule

end

end Aperanton.CorrelatorsOfARungHaveTheMirrorsOfThePlaneTheLayerAndTheExchange4D
