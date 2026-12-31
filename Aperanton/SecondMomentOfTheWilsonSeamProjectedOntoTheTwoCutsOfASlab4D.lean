/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
import Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
import Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
import Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

/-!
# The Wilson seam projected onto the ends of a slab

The two arcs have equal length in the short circle and lengths in ratio
one to three in the long circle. Their densities share the short kernel.
Squaring their likelihood ratio against the short law removes that
kernel and leaves the mass of the triple slab. The resulting second
moment controls the action of the centered seam on the entire slab.
-/

namespace Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D

noncomputable section

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerReflectionForm4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (energy rows_cont rows_total)
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

section Chains

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {k : X → X → ℝ}

private def chain {m : ℕ} (k : X → X → ℝ) (f : Fin (m + 1) → X) (z : X) : ℝ :=
  (∏ i : Fin m, k (f i.castSucc) (f i.succ)) * k (f (Fin.last m)) z

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private lemma chain_cons {m : ℕ} (x z : X) (f : Fin (m + 1) → X) :
    chain k (consFin x f) z = k x (f 0) * chain k f z := by
  unfold chain
  rw [Fin.prod_univ_succ, mul_assoc]
  rfl

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_chain {m : ℕ} (hk : Continuous (Function.uncurry k))
    {Y : Type*} [TopologicalSpace Y] {f : Y → Fin (m + 1) → X} {z : Y → X}
    (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun y ↦ chain k (f y) (z y)) := by
  refine Continuous.mul (continuous_finsetProd _ fun i _ ↦ ?_) ?_
  · exact hk.comp (((continuous_apply i.castSucc).comp hf).prodMk
      ((continuous_apply i.succ).comp hf))
  · exact hk.comp (((continuous_apply (Fin.last m)).comp hf).prodMk hz)

private lemma split_head (m : ℕ) (f : (Fin (m + 1) → X) → ℝ) (hf : Continuous f) :
    (∫ v, f v ∂Measure.pi (fun _ : Fin (m + 1) ↦ μ)) =
      ∫ x, ∫ t, f (consFin x t) ∂Measure.pi (fun _ : Fin m ↦ μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) 0
  have hmp : MeasurePreserving e.symm
      (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  have he : ∀ p : X × (Fin m → X), e.symm p = consFin p.1 p.2 := by
    rintro ⟨x,t⟩
    simp [e, MeasurableEquiv.piFinSuccAbove, consFin]
    rfl
  have hi := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
    (integrable_of_continuous_compact _ hf)
  rw [← hmp.integral_comp' f, integral_prod (fun p ↦ f (e.symm p)) hi]
  simp_rw [he]

private lemma chain_integral (hk : Continuous (Function.uncurry k)) (m : ℕ) (x z : X) :
    (∫ t, chain k (consFin x t) z ∂Measure.pi (fun _ : Fin m ↦ μ)) = slab μ k m x z := by
  induction m generalizing x with
  | zero => simp [chain, slab, Fin.last]
  | succ m ih =>
    have hc : Continuous (fun t : Fin (m + 1) → X ↦ chain k (consFin x t) z) := by
      simp_rw [chain_cons]
      exact (hk.comp (continuous_const.prodMk (continuous_apply 0))).mul
        (continuous_chain hk continuous_id continuous_const)
    rw [split_head μ m _ hc]
    simp_rw [chain_cons (m := m) x, consFin_zero, integral_const_mul, ih]
    rfl

private def mid (m n : ℕ) : Fin (n + m + 1) := ⟨m, by omega⟩

private lemma marked_chain (hk : Continuous (Function.uncurry k))
    (m n : ℕ) (x z : X) (f : X → ℝ) (hf : Continuous f) :
    (∫ t, chain k (consFin x t) z * f (t (mid m n))
      ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ)) =
      ∫ y, slab μ k m x y * slab μ k n y z * f y ∂μ := by
  have hc (a : ℕ) (u : X) :
      Continuous (fun t : Fin (n + a + 1) → X ↦
        chain k (consFin u t) z * f (t (mid a n))) := by
    simp_rw [chain_cons]
    exact ((hk.comp (continuous_const.prodMk (continuous_apply 0))).mul
      (continuous_chain hk continuous_id continuous_const)).mul
      (hf.comp (continuous_apply _))
  induction m generalizing x with
  | zero =>
    rw [split_head μ n _ (hc 0 x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change (∫ t, chain k (consFin x (consFin y t)) z * f y
      ∂Measure.pi (fun _ : Fin n ↦ μ)) = k x y * slab μ k n y z * f y
    simp_rw [chain_cons (m := n) x, consFin_zero, integral_mul_const,
      integral_const_mul, chain_integral μ hk]
  | succ m ih =>
    refine (split_head μ (n + (m + 1)) _ (hc (m + 1) x)).trans ?_
    change (∫ u, ∫ t, chain k (consFin x (consFin u t)) z * f (t (mid m n))
      ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ) ∂μ) =
        ∫ y, joinSlabs μ k (slab μ k m) x y * slab μ k n y z * f y ∂μ
    simp_rw [chain_cons (m := n + m + 1) x, consFin_zero, mul_assoc, integral_const_mul]
    have hi (u : X) :
        (∫ t, chain k (consFin u t) z * f (t (mid m n))
          ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ)) =
          ∫ y, slab μ k m u y * (slab μ k n y z * f y) ∂μ := by
      simpa only [mul_assoc] using ih u
    simp_rw [hi, joinSlabs, ← integral_const_mul, ← integral_mul_const, mul_assoc]
    refine integral_integral_swap (integrable_of_continuous_compact _ ?_)
    exact (hk.comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_slab μ hk m).mul
        (((continuous_slab μ hk n).comp (continuous_snd.prodMk continuous_const)).mul
          (hf.comp continuous_snd)))

private lemma cycle_with_cuts (hk : Continuous (Function.uncurry k)) (m : ℕ) (j : Fin m)
    (F : X × X → ℝ) (hF : Continuous F) :
    (∫ f : ZMod (m + 1) → X, (∏ i, k (f i) (f (i + 1))) *
      F (f ((ZMod.finEquiv (m + 1)) 0), f ((ZMod.finEquiv (m + 1)) j.succ))
      ∂Measure.pi (fun _ : ZMod (m + 1) ↦ μ)) =
      ∫ x, ∫ t, chain k (consFin x t) x * F (x, t j) ∂Measure.pi (fun _ : Fin m ↦ μ) ∂μ := by
  let e := (ZMod.finEquiv (m + 1)).toEquiv
  have hmp := measurePreserving_piCongrLeft (fun _ : ZMod (m + 1) ↦ μ) e
  rw [← hmp.integral_comp']
  have he : ∀ t : Fin (m + 1) → X, (∏ i : ZMod (m + 1),
      k (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e t i)
        (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e t (i + 1))) = chain k t (t 0) := by
    intro t
    rw [← e.prod_comp, Fin.prod_univ_castSucc]
    have hc (i : Fin m) : e i.castSucc + 1 = e i.succ := by
      change (ZMod.finEquiv (m + 1)) i.castSucc + 1 = (ZMod.finEquiv (m + 1)) i.succ
      rw [← map_one (ZMod.finEquiv (m + 1)), ← map_add, Fin.coeSucc_eq_succ]
    have hl : e (Fin.last m) + 1 = e 0 := by
      change (ZMod.finEquiv (m + 1)) _ + 1 = (ZMod.finEquiv (m + 1)) _
      rw [← map_one (ZMod.finEquiv (m + 1)), ← map_add, Fin.last_add_one]
    simp only [hc, hl, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, chain]
  have hev (t : Fin (m + 1) → X) (i : Fin (m + 1)) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ X) e t ((ZMod.finEquiv (m + 1)) i) = t i :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  simp_rw [he, hev]
  rw [split_head μ m (fun t ↦ chain k t (t 0) * F (t 0, t j.succ))
    ((continuous_chain hk continuous_id (continuous_apply 0)).mul
      (hF.comp ((continuous_apply 0).prodMk (continuous_apply j.succ))))]
  rfl

private lemma two_chain (hk : Continuous (Function.uncurry k))
    (hs : ∀ x y, k x y = k y x) (m n : ℕ) (F : X × X → ℝ) (hF : Continuous F) :
    (∫ x, ∫ t, chain k (consFin x t) x * F (x, t (mid m n))
      ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ) ∂μ) =
      ∫ p : X × X, slab μ k m p.1 p.2 * slab μ k n p.1 p.2 * F p ∂μ.prod μ := by
  rw [integral_prod (fun p : X × X ↦ slab μ k m p.1 p.2 * slab μ k n p.1 p.2 * F p)
    (integrable_of_continuous_compact _
      (((continuous_slab μ hk m).mul (continuous_slab μ hk n)).mul hF))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine (marked_chain μ hk m n x x (fun y ↦ F (x,y))
    (hF.comp (continuous_const.prodMk continuous_id))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change slab μ k m x y * slab μ k n y x * F (x,y) =
    slab μ k m x y * slab μ k n x y * F (x,y)
  rw [slab_symm μ hk hs n y x]

end Chains

section Wilson

open Aperanton.LayerBlockSplit4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
  (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]

open Aperanton.SliceInsertionTrace4D Aperanton.WilsonTimeSymmetries4D

private lemma wilson_cycle (L : ℕ) [NeZero L] (i j : ZMod L)
    (A : (Link3D M → G) × (Link3D M → G) → ℝ) (hA : Continuous A) :
    (∫ U : Link4D (cons4 L M) → G, wilsonBoltzmann4D C.wilsonPlaq β U *
      A (sliceAt i U, sliceAt j U) ∂linkHaar4D G (cons4 L M)) =
      ∫ S : ZMod L → Link3D M → G, (∏ t, wilsonLayer C β M (S t) (S (t + 1))) *
        A (S i, S j) ∂spaceHaar G L M := by
  let w := wilsonP C.wilsonPlaq β
  have hw : ∀ p, Continuous (w p) := continuous_wilsonP (continuous_charPlaq G C.rep) β
  let F := fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
    ∏ t : ZMod L, tempW G w (p.1 t) (p.2 t) (p.2 (t + 1)) * spatW G w (p.2 t)
  have hc : Continuous F := by
    refine continuous_finsetProd _ fun t _ ↦ Continuous.mul ?_ ?_
    · exact continuous_tempW_comp G hw ((continuous_apply t).comp continuous_fst)
        ((continuous_apply t).comp continuous_snd) ((continuous_apply (t + 1)).comp continuous_snd)
    · exact (continuous_spatW G hw).comp ((continuous_apply t).comp continuous_snd)
  let B := fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
    F p * A (p.2 i, p.2 j)
  have hB : Continuous B := hc.mul (hA.comp (((continuous_apply i).comp continuous_snd).prodMk
    ((continuous_apply j).comp continuous_snd)))
  rw [← (measurePreserving_sliceSplit G L M).integral_comp']
  refine Eq.trans ?_ ((integral_prod_symm B
    (integrable_of_continuous_compact ((timeHaar G L M).prod (spaceHaar G L M)) hB)).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [wilsonBoltzmann4D_eq_planeBoltzmann4D G C.wilsonPlaq β,
      planeBoltzmann_sliceSplit, sliceAt_sliceSplit, sliceAt_sliceSplit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
  change (∫ T, F (T,S) * A (S i, S j) ∂timeHaar G L M) =
    (∏ t, wilsonLayer C β M (S t) (S (t + 1))) * A (S i, S j)
  rw [integral_mul_const]
  congr 1
  let f := fun (t : ZMod L) (τ : Site3D M → G) ↦
    tempW G w τ (S t) (S (t + 1)) * spatW G w (S t)
  have hf : ∀ t, Continuous (f t) := fun t ↦
    (continuous_tempW_comp G hw continuous_id continuous_const continuous_const).mul
      continuous_const
  refine (integral_fintype_pi_prod (siteHaar3D G M) f hf).trans ?_
  let a := fun t : ZMod L ↦ Real.sqrt (spatW G w (S t))
  have ha : (∏ t, a (t + 1)) = ∏ t, a t := Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) a
  have hb : (∏ t, spatW G w (S t)) = (∏ t, a t) * ∏ t, a (t + 1) := by
    rw [ha, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ (Real.mul_self_sqrt ?_).symm
    exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  unfold f wilsonLayer
  simp_rw [integral_mul_const, Finset.prod_mul_distrib]
  exact congrArg (fun b ↦ (∏ t, ∫ τ, tempW G w τ (S t) (S (t + 1)) ∂siteHaar3D G M) * b) hb

/-- The two arcs from time zero to time m+1 may have different lengths. -/
theorem wilson_integral_two_slices (m n L : ℕ) [NeZero L] (hL : L = n + m + 1 + 1)
    (F : (Link3D M → G) × (Link3D M → G) → ℝ) (hF : Continuous F) :
    (∫ U, wilsonBoltzmann4D C.wilsonPlaq β U *
        F (sliceAt (0 : ZMod L) U, sliceAt ((m + 1 : ℕ) : ZMod L) U)
      ∂linkHaar4D G (cons4 L M)) =
      ∫ p, wilsonSlab C β M m p.1 p.2 * wilsonSlab C β M n p.1 p.2 * F p
        ∂(sliceHaar3D G M).prod (sliceHaar3D G M) := by
  subst L
  have hc := wilsonLayer_continuous C β M
  have hj : (ZMod.finEquiv (n + m + 1 + 1)) (mid m n).succ =
      ((m + 1 : ℕ) : ZMod (n + m + 1 + 1)) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt (by omega : m + 1 < n + m + 1 + 1)]
    rfl
  have e := (wilson_cycle C β M (n + m + 1 + 1)
    ((ZMod.finEquiv _) 0) ((ZMod.finEquiv _) (mid m n).succ) F hF).trans
    ((cycle_with_cuts _ hc (n + m + 1) (mid m n) F hF).trans
      (two_chain _ hc (wilsonLayer_symm C β M) m n F hF))
  rw [map_zero, hj] at e
  exact e


def circle (l : ℕ) [NeZero l] := wilsonPartition4D G C.wilsonPlaq β (cons4 l M)
local notation "Z" => circle C β M
local notation "B" => wilsonSlab C β M
local notation "μ" => sliceHaar3D G M
local notation "Ξ" => (Link3D M → G)

theorem closed_product (m n L : ℕ) [NeZero L] (hL : L = n + m + 1 + 1) :
    Z L = ∫ p : Ξ × Ξ, B m p.1 p.2 * B n p.1 p.2 ∂(μ).prod μ := by
  simpa only [circle, wilsonPartition4D, mul_one] using
    wilson_integral_two_slices C β M m n L hL (fun _ ↦ 1) continuous_const

theorem closed_square (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Z L = ∫ p : Ξ × Ξ, B m p.1 p.2 ^ 2 ∂(μ).prod μ := by
  simpa only [sq] using closed_product C β M m m L hL

/-- The six-arc circle is a two-arc slab paired with a four-arc slab. -/
theorem three_circles (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Z (3 * L) ^ 2 ≤ Z (2 * L) * Z (4 * L) := by
  let i := m + m + 1
  let j := i + i + 1
  have hc := wilsonLayer_continuous C β M
  have hb (k : ℕ) : Continuous (fun p : Ξ × Ξ ↦ B k p.1 p.2) :=
    continuous_slab μ hc k
  rw [closed_product C β M i j _ (by unfold j i; omega),
    closed_product C β M i i _ (by unfold i; omega),
    closed_product C β M j j _ (by unfold j i; omega)]
  exact integral_mul_sq_le ((μ).prod μ) (hb i) (hb j)

theorem arc_contract (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Z (2 * L) ≤ Z L ^ 2 := by
  let i := m + m + 1
  have hc := wilsonLayer_continuous C β M
  have hb : Continuous (Function.uncurry (B m)) := continuous_slab μ hc m
  have hd : Continuous (Function.uncurry (B i)) := continuous_slab μ hc i
  have hs (x y : Ξ) : B m x y = B m y x := slab_symm μ hc (wilsonLayer_symm C β M) m x y
  have e : B i = joinSlabs μ (B m) (B m) := (join_slab μ hc m m).symm
  have h (p : Ξ × Ξ) : B i p.1 p.2 ^ 2 ≤ energy μ (B m p.1) * energy μ (B m p.2) := by
    have hu (u : Ξ) : Continuous (B m u) := hb.comp (continuous_const.prodMk continuous_id)
    rw [e, joinSlabs]
    have he (y : Ξ) : B m p.1 y * B m y p.2 = B m p.1 y * B m p.2 y := by
      rw [hs y p.2]
    simp_rw [he]
    simpa only [energy, sq] using integral_mul_sq_le μ (hu p.1) (hu p.2)
  have hμ : (∫ x, energy μ (B m x) ∂μ) = Z L :=
    (rows_total μ hb).trans (closed_square C β M m L hL).symm
  have he := rows_cont μ hb
  have hi : Integrable (fun p : Ξ × Ξ ↦ energy μ (B m p.1) * energy μ (B m p.2))
      ((μ).prod μ) := integrable_of_continuous_compact _
    ((he.comp continuous_fst).mul (he.comp continuous_snd))
  rw [closed_square C β M i (2 * L) (by unfold i; omega)]
  refine (integral_mono (integrable_of_continuous_compact _ (hd.pow 2)) hi h).trans_eq ?_
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul, integral_mul_const, hμ, sq]

local notation "Ξ₂" => (Ξ × Ξ)
local notation "Y" => ymExpect4D G C.wilsonPlaq β

def tilt (m L : ℕ) [NeZero L] (p : Ξ₂) : ℝ :=
  (Z L / Z (2 * L)) * (B (3*m + 2) p.1 p.2 / B m p.1 p.2)

theorem tilt_cont (m L : ℕ) [NeZero L] : Continuous (tilt C β M m L) := by
  have hc := wilsonLayer_continuous C β M
  exact continuous_const.mul ((continuous_slab μ hc (3*m + 2)).div
    (continuous_slab μ hc m) fun p ↦ (slab_pos μ hc (wilsonLayer_pos C β M) m p.1 p.2).ne')

theorem circle_pos (L : ℕ) [NeZero L] : 0 < Z L :=
  wilsonPartition4D_pos G (continuous_charPlaq G C.rep) β _

def cuts (m L : ℕ) [NeZero L] (U : Link4D (cons4 L M) → G) : Ξ₂ :=
  (sliceAt (0 : ZMod L) U, sliceAt ((m + 1 : ℕ) : ZMod L) U)

theorem integral_cuts (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1)
    {F : Ξ₂ → ℝ} (hF : Continuous F) :
    Y (cons4 L M) (fun U ↦ F (cuts M m L U)) =
      (∫ p : Ξ₂, B m p.1 p.2 ^ 2 * F p ∂(μ).prod μ) / Z L := by
  unfold ymExpect4D cuts
  rw [wilson_integral_two_slices C β M m m L hL F hF]
  simp only [sq, circle]

theorem shifted_cuts (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1)
    {F : Ξ₂ → ℝ} (hF : Continuous F) :
    Y (cons4 L M) (fun U ↦ tilt C β M m L (cuts M m L U) * F (cuts M m L U)) =
      Y (cons4 (2 * L) M) (fun U ↦ F (cuts M m (2 * L) U)) := by
  erw [integral_cuts C β M m L hL ((tilt_cont C β M m L).mul hF)]
  have h (p : Ξ₂) : B m p.1 p.2 ^ 2 * (tilt C β M m L p * F p) =
      Z L / Z (2 * L) * (B m p.1 p.2 * B (3*m+2) p.1 p.2 * F p) := by
    have hp : 0 < B m p.1 p.2 := slab_pos μ (wilsonLayer_continuous C β M)
      (wilsonLayer_pos C β M) m _ _
    unfold tilt
    have hq := circle_pos C β M (2*L)
    field_simp
  change (∫ p : Ξ₂, B m p.1 p.2 ^ 2 * (tilt C β M m L p * F p) ∂(μ).prod μ) / Z L = _
  simp_rw [h]
  rw [integral_const_mul, ymExpect4D]
  unfold cuts
  rw [wilson_integral_two_slices C β M m (3*m+2) (2*L) (by omega) F hF]
  have hp := circle_pos C β M L
  have hq := circle_pos C β M (2*L)
  change _ = _ / Z (2*L)
  field_simp

theorem tilt_second (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Y (cons4 L M) (fun U ↦ tilt C β M m L (cuts M m L U) ^ 2) =
      Z L * Z (3 * L) / Z (2 * L) ^ 2 := by
  erw [integral_cuts C β M m L hL ((tilt_cont C β M m L).pow 2)]
  have h (p : Ξ₂) : B m p.1 p.2 ^ 2 * tilt C β M m L p ^ 2 =
      (Z L / Z (2*L)) ^ 2 * B (3*m+2) p.1 p.2 ^ 2 := by
    have hp : 0 < B m p.1 p.2 := slab_pos μ (wilsonLayer_continuous C β M)
      (wilsonLayer_pos C β M) m _ _
    unfold tilt
    have hq := circle_pos C β M (2*L)
    field_simp
  change (∫ p : Ξ₂, B m p.1 p.2 ^ 2 * tilt C β M m L p ^ 2 ∂(μ).prod μ) / Z L = _
  simp_rw [h]
  rw [integral_const_mul, ← closed_square C β M (3*m+2) (3*L) (by omega)]
  have hp := circle_pos C β M L
  have hq := circle_pos C β M (2*L)
  field_simp

def contrast (m L : ℕ) [NeZero L] (U : Link4D (cons4 L M) → G) :=
  tilt C β M m L (cuts M m L U) - 1

theorem contrast_cont (m L : ℕ) [NeZero L] : Continuous (contrast C β M m L) :=
  ((tilt_cont C β M m L).comp
    ((continuous_sliceAt 0).prodMk (continuous_sliceAt _))).sub continuous_const

theorem contrast_integral (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1)
    {F : Ξ₂ → ℝ} (hF : Continuous F) :
    Y (cons4 L M) (fun U ↦ contrast C β M m L U * F (cuts M m L U)) =
      Y (cons4 (2 * L) M) (fun U ↦ F (cuts M m (2 * L) U)) -
      Y (cons4 L M) (fun U ↦ F (cuts M m L U)) := by
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hc : Continuous (cuts (G := G) M m L) :=
    (continuous_sliceAt 0).prodMk (continuous_sliceAt _)
  unfold contrast
  simp_rw [sub_mul, one_mul]
  have hg : Continuous (fun U ↦ tilt C β M m L (cuts M m L U) * F (cuts M m L U)) :=
    ((tilt_cont C β M m L).comp hc).mul (hF.comp hc)
  have hj : Continuous (fun U ↦ F (cuts M m L U)) := hF.comp hc
  rw [ymExpect4D_sub G hs β _ hg hj]
  exact congrArg (fun r ↦ r - _) (shifted_cuts C β M m L hL hF)

theorem contrast_mean (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Y (cons4 L M) (contrast C β M m L) = 0 := by
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  simpa only [mul_one, ymExpect4D_const G hs, sub_self] using
    contrast_integral C β M m L hL (F := fun _ ↦ 1) continuous_const

theorem contrast_variance (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Y (cons4 L M) (fun U ↦ contrast C β M m L U ^ 2) =
      Z L * Z (3 * L) / Z (2 * L) ^ 2 - 1 := by
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hc := contrast_cont C β M m L
  have he (U : Link4D (cons4 L M) → G) :
      tilt C β M m L (cuts M m L U) ^ 2 =
        contrast C β M m L U ^ 2 + 2 * contrast C β M m L U + 1 := by
    unfold contrast
    ring
  have h := tilt_second C β M m L hL
  simp_rw [he] at h
  have hb : Continuous (fun U ↦ 2 * contrast C β M m L U) := continuous_const.mul hc
  have hk : Continuous (fun U ↦ contrast C β M m L U ^ 2) := hc.pow 2
  have ha : Continuous (fun U ↦ contrast C β M m L U ^ 2 + 2 * contrast C β M m L U) :=
    hk.add hb
  rw [ymExpect4D_add G hs β _ ha continuous_const,
    ymExpect4D_add G hs β _ hk hb, ymExpect4D_const_mul,
    contrast_mean C β M m L hL, ymExpect4D_const G hs] at h
  linarith only [h]

def axisLoss (L : ℕ) [NeZero L] := 2 * Real.log (Z L) - Real.log (Z (2 * L))

theorem axisLoss_nonneg (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    0 ≤ axisLoss C β M L := by
  have h := Real.log_le_log (circle_pos C β M (2*L)) (arc_contract C β M m L hL)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  exact sub_nonneg.mpr h

/-- The drop across a second time doubling enters with coefficient one half. -/
theorem contrast_bound (m L : ℕ) [NeZero L] (hL : L = m + m + 1 + 1) :
    Y (cons4 L M) (fun U ↦ contrast C β M m L U ^ 2) ≤
      Real.exp ((axisLoss C β M L - axisLoss C β M (2*L)) / 2) - 1 := by
  rw [contrast_variance C β M m L hL, sub_le_sub_iff_right]
  have h1 := circle_pos C β M L
  have h2 := circle_pos C β M (2 * L)
  have h3 := circle_pos C β M (3 * L)
  have h4 := circle_pos C β M (4 * L)
  have h := Real.log_le_log (pow_pos h3 2) (three_circles C β M m L hL)
  rw [Real.log_pow, Real.log_mul h2.ne' h4.ne', Nat.cast_ofNat] at h
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_div (mul_pos h1 h3).ne' (pow_pos h2 2).ne', Real.log_mul h1.ne' h3.ne',
    Real.log_pow, Nat.cast_ofNat]
  unfold axisLoss
  have he : Z (2 * (2 * L)) = Z (4 * L) :=
    wilsonPartition4D_congr_sides G
      (congrArg (fun k ↦ cons4 k M) (show 2 * (2 * L) = 4 * L by omega))
  rw [he]
  linarith only [h]

end Wilson

section WilsonSeam

open Aperanton.LayerBlockSplit4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
  (seam seam_cont seam_exchange)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "C" => su2GaugeCarrier
local notation "E" => ymExpect4D G χ
variable {m : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S
local notation "Q" => cons4 (2 * (m + 1)) S
local notation "Ω" => (Link4D P → G)
local notation "Ψ" => (Link4D Q → G)
local notation "X" => (Link3D S → G)

theorem first_slice (V : Ψ) (k : ℕ) (hk : k ≤ m) :
    sliceAt (k : ZMod (m+1)) (firstBlock G S m V) =
      sliceAt (k : ZMod (2*(m+1))) V := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (blockEquiv G S m).surjective V
  let i : Fin (m+1) := ⟨k, by omega⟩
  unfold firstBlock
  rw [MeasurableEquiv.symm_apply_apply]
  exact (sliceAt_selfEquiv G S m x i).trans (sliceAt_blockEquiv_lo G S m x y i).symm

theorem moved_cuts {M : Fin 3 → ℕ} {L : ℕ} [NeZero L] (n a : ℕ)
    (U : Link4D (cons4 L M) → G) :
    cuts M n L (shift0Conf (a : ℤ) U) =
      (sliceAt (a : ZMod L) U, sliceAt ((a + (n+1) : ℕ) : ZMod L) U) := by
  simp only [cuts, sliceAt_shift0Conf, Int.cast_natCast, zero_add, Nat.cast_add]
  rw [add_comm _ (a : ZMod L)]

theorem first_cuts (V : Ψ) (n a : ℕ) (ha : a + (n + 1) ≤ m) :
    cuts S n (m+1) (shift0Conf (a : ℤ) (firstBlock G S m V)) =
      cuts S n (2*(m+1)) (shift0Conf (a : ℤ) V) := by
  rw [moved_cuts, moved_cuts, first_slice V a (by omega), first_slice V _ ha]

theorem seam_on_cuts {t : ℝ} (ht : 0 ≤ t) {n a : ℕ} (hm : m = n + n + 1)
    (ha : a + (n + 1) ≤ m) {F : X × X → ℝ} (hF : Continuous F) :
    E t P (fun U ↦ seam m t U * F (cuts S n (m+1) (shift0Conf (a : ℤ) U))) =
      E t P (fun U ↦ contrast C t S n (m+1) U * F (cuts S n (m+1) U)) := by
  have hc : Continuous (fun U : Ω ↦ F (cuts S n (m+1) (shift0Conf (a : ℤ) U))) := by
    simp_rw [moved_cuts]
    exact hF.comp ((continuous_sliceAt _).prodMk (continuous_sliceAt _))
  rw [seam_exchange ht hc]
  simp_rw [first_cuts _ n a ha]
  rw [ymExpect4D_shift0Conf G χ t Q a (fun U ↦ F (cuts S n (2*(m+1)) U)),
    ymExpect4D_shift0Conf G χ t P a (fun U ↦ F (cuts S n (m+1) U))]
  exact (contrast_integral C t S n (m+1) (by omega) hF).symm

theorem seam_exterior_slab (t : ℝ) {a w : ℕ} (ha : 0 < a) (hw : a + w ≤ m)
    (U V : Ω) (h : ∀ e : Link4D P, ¬ slabInterior (a : ZMod (m+1)) w e → U e = V e) :
    seam m t U = seam m t V := by
  have hsame (j : Fin (m+1)) (hj : j.val = 0 ∨ j.val = m) (y : Site3D S) (l : Fin 4) :
      U (consSite4D (timeOf m j) y,l) = V (consSite4D (timeOf m j) y,l) := by
    apply h
    intro he
    have ht : inSeg (a : ZMod (m+1)) w (timeOf m j) := by
      rcases he with he | he
      · exact he.2
      · exact inSeg_of_succ he.2
    obtain ⟨k,hk,heq⟩ := ht
    rw [timeOf, ← Nat.cast_add] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt (by omega : a+k < m+1)] at hv
    omega
  let v := (selfEquiv G S m).symm V
  let u := (selfEquiv G S m).symm U
  have hb (j : Fin (m+1)) (hj : j.val = 0 ∨ j.val = m) : bS u j = bS v j := by
    funext e
    change (selfEquiv G S m).symm U (Sum.inl (j,e)) = (selfEquiv G S m).symm V (Sum.inl (j,e))
    rw [selfEquiv_symm_apply,selfEquiv_symm_apply,selfLinkEquiv_slice]
    exact hsame j hj e.1 e.2.succ
  have hc : bC u = bC v := by
    funext y
    change (selfEquiv G S m).symm U (Sum.inr (Sum.inr y)) =
      (selfEquiv G S m).symm V (Sum.inr (Sum.inr y))
    rw [selfEquiv_symm_apply,selfEquiv_symm_apply,selfLinkEquiv_cut]
    exact hsame (Fin.last m) (Or.inr rfl) y 0
  have e := swapInner_congr_boundary G χ t S m (hb 0 (Or.inl rfl)) (hb (Fin.last m) (Or.inr rfl)) hc
  simp only [u,v,MeasurableEquiv.apply_symm_apply] at e
  unfold seam
  rw [e]

def reading (t : ℝ) (a n : ℕ) (f : Ω → ℝ) (U : Ω) :=
  let p := cuts S n (m+1) U
  slabTwoSliceFn G χ t (a : ZMod (m+1)) (n+1) f p.1 p.2

theorem reading_cont (t : ℝ) (a n : ℕ) {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (reading t a n f) :=
  (continuous_slabTwoSliceFn G (continuous_charPlaq G su2FundRep) t
    (a : ZMod (m+1)) (n+1) hf).comp (show Continuous (cuts S n (m+1) : Ω → X × X) from
    (continuous_sliceAt 0).prodMk (continuous_sliceAt _))

/-- The projected seam represents the original seam on every continuous slab test. -/
theorem projected_seam {t : ℝ} (ht : 0 ≤ t) {n a : ℕ} (hm : m = n + n + 1)
    (ha : 0 < a) (hw : a + (n + 1) ≤ m) {f : Ω → ℝ} (hf : Continuous f)
    (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed (a : ZMod (m+1)) (n+1) e → U e = V e) →
      f U = f V) :
    E t P (fun U ↦ seam m t U * f U) =
      E t P (fun U ↦ contrast C t S n (m+1) U * reading t a n f U) := by
  have hc := continuous_charPlaq G su2FundRep
  rw [ymExpect4D_mul_slab_eq G hc t (a : ZMod (m+1)) (w := n+1) (by omega)
    (by omega) (seam_cont m t) hf (seam_exterior_slab t ha hw) hl]
  have he := seam_on_cuts ht hm hw (continuous_slabTwoSliceFn G hc t a (n+1) hf)
  simp_rw [moved_cuts, Nat.cast_add] at he
  simpa only [reading, Nat.cast_add] using he

theorem axisLoss_eq_defect {t : ℝ} (ht : 0 ≤ t) :
    axisLoss C t S (m+1) = swapDefect4D G χ t (m+1) := by
  have hH : boxHalf4D (m+1) = P := boxHalf4D_eq_cons4 _
  have hF : boxFull4D (m+1) = Q := boxFull4D_eq_cons4 _
  rw [swapDefect4D, dite_eq_left (Nat.succ_pos m), max_eq_left ht]
  rw [wilsonPartition4D_congr_sides G hH, wilsonPartition4D_congr_sides G hF]
  rfl

/-- Only the conditional second moment in the half box is needed. The center is free. -/
theorem seam_second_moment {t : ℝ} (ht : 0 ≤ t) {n a : ℕ} (hm : m = n + n + 1)
    (ha : 0 < a) (hw : a + (n + 1) ≤ m) {f : Ω → ℝ} (hf : Continuous f)
    (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed (a : ZMod (m+1)) (n+1) e → U e = V e) →
      f U = f V) (c : ℝ) :
    E t P (fun U ↦ seam m t U * f U) ^ 2 ≤
      (Real.exp ((swapDefect4D G χ t (m+1) - axisLoss C t S (2*(m+1))) / 2) - 1) *
        E t P (fun U ↦ (reading t a n f U - c) ^ 2) := by
  have hL : m + 1 = n + n + 1 + 1 := by omega
  have hc := continuous_charPlaq G su2FundRep
  have he : Continuous (contrast C t S n (m+1)) := contrast_cont C t S n (m+1)
  have hd := reading_cont t a n hf
  have hg : Continuous (fun U ↦ reading t a n f U - c) := hd.sub continuous_const
  have hcs := ymExpect4D_cauchy_schwarz_sq hc t he hg
  have hsub (U : Ω) :
      contrast C t S n (m+1) U * (reading t a n f U - c) =
        contrast C t S n (m+1) U * reading t a n f U - c * contrast C t S n (m+1) U := by ring
  simp_rw [hsub] at hcs
  have hz : E t P (contrast C t S n (m+1)) = 0 := contrast_mean C t S n (m+1) hL
  have h₁ : Continuous (fun U ↦ contrast C t S n (m+1) U * reading t a n f U) := he.mul hd
  have h₂ : Continuous (fun U ↦ c * contrast C t S n (m+1) U) := continuous_const.mul he
  rw [ymExpect4D_sub G hc t P h₁ h₂,
    ymExpect4D_const_mul, hz, mul_zero, sub_zero] at hcs
  rw [projected_seam ht hm ha hw hf hl, ← axisLoss_eq_defect (m := m) ht]
  exact hcs.trans (mul_le_mul_of_nonneg_right (contrast_bound C t S n (m+1) hL)
    (ymExpect4D_nonneg G hc t P fun _ ↦ sq_nonneg _))


open Aperanton.Klitys (defectSlope)
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D (seam_cov)

theorem midpoint_local {a n : ℕ} (hm : m = n + n + 1) (hp : 0 < m)
    (ha : 0 < a) (ha' : a ≤ n) (U V : Ω)
    (h : ∀ e : Link4D P, slabClosed (a : ZMod (m+1)) (n+1) e → U e = V e) :
    midpointPlaqSum G χ m hp U = midpointPlaqSum G χ m hp V := by
  let x : Site4D P := consSite4D (timeOf m (midpointFin m hp).castSucc) 0
  have ht : x 0 = (n : ZMod (m+1)) := by
    change ((m/2 : ℕ) : ZMod (m+1)) = _
    rw [show m/2 = n by omega]
  have hs (y : Site4D P) (hy : y 0 = (n : ZMod (m+1)) ∨ y 0 = ((n : ZMod (m+1)) + 1 : ZMod (m+1)))
      (i : Fin 4) : U (y,i) = V (y,i) := by
    have hw : inSeg (a : ZMod (m+1)) (n+1) (y 0) := by
      rcases hy with h0 | h1
      · refine ⟨n-a,by omega,?_⟩
        rw [h0, ← Nat.cast_add, Nat.add_sub_of_le ha']
      · refine ⟨n+1-a,by omega,?_⟩
        rw [h1, ← Nat.cast_add, Nat.add_sub_of_le (by omega : a ≤ n+1), Nat.cast_add,
          Nat.cast_one]
    apply h
    by_cases hi : i = 0
    · exact Or.inl ⟨hi,hw⟩
    · exact Or.inr ⟨hi,inSeg_mono (by omega : n+1 ≤ n+1+1) hw⟩
  have hu (i j : Fin 4) : U (shiftSite4D x i,j) = V (shiftSite4D x i,j) := by
    apply hs
    by_cases hi : i = 0
    · subst i
      right
      simp only [shiftSite4D, Function.update_self, ht]
      rfl
    · left
      rw [shiftSite4D, Function.update_of_ne (Ne.symm hi), ht]
  change sitePlaqSum G χ x U = sitePlaqSum G χ x V
  unfold sitePlaqSum
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [plaquetteHolonomy4D]
  simp only [hs x (Or.inl ht), hu]

/-- A half-box second moment for the actual, unnormalized Wilson slope.
The center can be chosen after evaluating the conditional expectation. -/
theorem slope_second_moment {t : ℝ} (ht : 0 ≤ t) {n a : ℕ} (hm : m = n + n + 1)
    (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n) (c : ℝ) :
    defectSlope χ t (m+1) ^ 2 ≤ (16 * ((m+1 : ℕ) : ℝ) ^ 4) ^ 2 *
      ((Real.exp ((swapDefect4D G χ t (m+1) - axisLoss C t S (2*(m+1))) / 2) - 1) *
        E t P (fun U ↦ (reading t a n (midpointPlaqSum G χ m hp) U - c) ^ 2)) := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (midpointPlaqSum G χ m hp) := continuous_sitePlaqSum G hc _
  have eq : defectSlope χ t (m+1) = -(16 * ((m+1 : ℕ) : ℝ) ^ 4) *
      E t P (fun U ↦ seam m t U * midpointPlaqSum G χ m hp U) := by
    rw [defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint G hc ht hp,
      seam_cov ht hf]
    ring
  rw [eq, mul_pow, neg_sq]
  exact mul_le_mul_of_nonneg_left (seam_second_moment ht hm ha (by omega) hf
    (midpoint_local hm hp ha ha') c) (sq_nonneg _)

end WilsonSeam

end
end Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
