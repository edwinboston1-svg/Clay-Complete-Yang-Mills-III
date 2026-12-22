/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.MultiFunctionSlabChessboardJointBound4D
import Aperanton.LayerReflectionForm4D
import Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
import Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D

/-!
# Opposite motions on every spatial slice of the Wilson circle

Each occurrence of a slice in its two neighboring kernels may be
changed by its own continuous map preserving spatial Haar measure.
The integral of the product is bounded by the integral without any
changes, for every even length. Use a two-coloring of the slices to
put both maps on one edge label. A constant arrangement then acts
by one measure-preserving change of variables on the whole circle.

Apply this to the spatial and temporal factors of the Wilson density
on the original torus, keeping the temporal links as parameters.
Transport along temporal columns reduces their effect to a single
seam. Conditional mixing of each straight Wilson line bounds the
joint density at every seam, including the identity. The price is
(1 + 2^(-2^b)) per spatial site whenever 768 β ≤ 2^k and 2^(k+b)
fits in the time direction. No bound on a spatial transport enters.

-/

namespace Aperanton.OppositeMotionsOnEverySpatialSliceOfTheWilsonCircle4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.LayerBlockSplit4D
open Aperanton.LayerReflectionForm4D Aperanton.BondMoveDecimation4D
open Aperanton.MultiFunctionSlabChessboardJointBound4D
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {L n : ℕ} [NeZero L]
local notation "X" => (Link3D M → G)
local notation "Y" => (Site3D M → G)
local notation "T" => ZMod L
local notation "Nx" => cons4 L M
local notation "Ω" => (Link4D Nx → G)
local notation "μₛ" => sliceHaar3D G M

abbrev spatialLaw (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :=
  Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M

abbrev columnLaw (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :=
  Measure.pi fun _ : ZMod L ↦ siteHaar3D G M

section Comparison

variable {I : Type} (K : (Link3D M → SU2Group) → (Link3D M → SU2Group) → ℝ)
  (F : I → ZMod 2 → (Link3D M → SU2Group) → (Link3D M → SU2Group))
  (u : ZMod L →+* ZMod 2)

def bandRead (c : T) (a : I) (U : Ω) (t : T) : ℝ :=
  K (F a (u (t+c)) (sliceAt t U)) (F a (u (t+1+c)) (sliceAt (t+1) U))

def test (τ : T → I) :=
  ∫ x : T → X, ∏ t : T,
    K (F (τ t) (u t) (x t)) (F (τ t) (u (t+1)) (x (t+1))) ∂spatialLaw L M

theorem shifted (τ : T → I) (c : T) :
    slabArrangement (fun _ ↦ (0:ℝ)) 0 (bandRead K F u c) (fun t : T ↦ τ (t+c)) =
    test K F u τ := by
  have ht := measurePreserving_sliceSplit G L M
  unfold slabArrangement ymExpect4D
  rw [wilsonPartition4D_beta_zero,div_one,← ht.map_eq,
    (sliceSplit G L M).measurableEmbedding.integral_map]
  let f (x : T → X) := ∏ t : T,
    K (F (τ t) (u t) (x t)) (F (τ t) (u (t+1)) (x (t+1)))
  let P := MeasurableEquiv.piCongrLeft (fun _ : T ↦ X) (Equiv.addRight c)
  have hp : MeasurePreserving P (spatialLaw L M) (spatialLaw L M) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : T ↦ μₛ) (Equiv.addRight c)
  have htest : test K F u τ =
      ∫ x : T → X, f (P x) ∂spatialLaw L M := by
    change (∫ x : T → X, f x ∂spatialLaw L M) = _
    conv_lhs => rw [← hp.map_eq, P.measurableEmbedding.integral_map]
  rw [htest]
  refine Eq.trans (b := ∫ p : (T → Y) × (T → X), f (P p.2)
    ∂(columnLaw L M).prod (spatialLaw L M)) ?_ ?_
  swap
  · rw [integral_fun_snd (fun x ↦ f (P x)),probReal_univ,one_smul]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [wilsonBoltzmann4D_beta_zero,one_mul]
  refine Fintype.prod_equiv (Equiv.addRight c) _ _ fun t ↦ ?_
  have he (s : T) : P p.2 (s+c) = p.2 s := by
    change P p.2 ((Equiv.addRight c) s) = _
    exact Equiv.piCongrLeft_apply_apply (fun _ : T ↦ X) (Equiv.addRight c) p.2 s
  change bandRead K F u c (τ (t+c)) (sliceSplit G L M p) t =
    K (F (τ (t+c)) (u (t+c)) (P p.2 (t+c))) (F (τ (t+c)) (u (t+c+1)) (P p.2 (t+c+1)))
  unfold bandRead
  rw [sliceAt_sliceSplit,sliceAt_sliceSplit,show t+c+1 = t+1+c by ring,he,he]

theorem cut (hl : L = 2 * n) (hn : 0 < n)
    (hk : Continuous (Function.uncurry K)) (hs : ∀ x y, K x y = K y x)
    (hf : ∀ i p, Continuous (F i p)) (c : T) (τ : T → I) :
    test K F u τ ^ 2 ≤
      test K F u (keepRefl n c τ) * test K F u (otherRefl n c τ) := by
  have hc (a : I) (t : T) : Continuous (fun U ↦ bandRead K F u c a U t) :=
    hk.comp (((hf a _).comp (continuous_sliceAt t)).prodMk
      ((hf a _).comp (continuous_sliceAt (t+1))))
  have hsp (a : I) (t : ℕ) (ht : t < n) (U V : Ω)
      (h : ∀ e : Link4D Nx, ¬ isNegHalfLink n e → U e = V e) :
      bandRead K F u c a U (t:T) = bandRead K F u c a V (t:T) := by
    have hslice (j : ℕ) (hj : j ≤ n) : sliceAt (j:T) U = sliceAt (j:T) V := by
      funext e
      apply h
      simp only [isNegHalfLink,Fin.succ_ne_zero,↓reduceIte]
      change ¬ n < (j : T).val
      rw [ZMod.val_natCast_of_lt (show j < L by omega)]
      exact not_lt.mpr hj
    unfold bandRead
    rw [hslice t ht.le,← Nat.cast_succ,hslice (t+1) ht]
  have hr (a : I) (U : Ω) (t : T) :
      bandRead K F u c a (reflLinkConfig0 U) t = bandRead K F u c a U (-t - 1) := by
    have hneg : ∀ i : ZMod 2, -i = i := by decide
    unfold bandRead
    rw [sliceAt_reflLinkConfig0,sliceAt_reflLinkConfig0,hs,
      sub_add_cancel,show -t-1 = -(t+1) by ring]
    simp only [map_add,map_neg,hneg]
  have h := slabArrangement_rp_zero (N := Nx) (n := n) hl hn
    (s := fun _ : G ↦ (0:ℝ)) continuous_const (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    0 (bandRead K F u c) hc hsp hr (fun t : T ↦ τ (t+c))
  have hk' : keepRefl n 0 (fun t ↦ τ (t+c)) = fun t ↦ keepRefl n c τ (t+c) := by
    funext t
    simp only [keepRefl,sub_zero,add_sub_cancel_right,
      show 2 * (0:T) - 1 - t + c = 2*c-1-(t+c) by ring]
  have ho : otherRefl n 0 (fun t ↦ τ (t+c)) = fun t ↦ otherRefl n c τ (t+c) := by
    funext t
    simp only [otherRefl,sub_zero,add_sub_cancel_right,
      show 2 * (0:T) - 1 - t + c = 2*c-1-(t+c) by ring]
  erw [hk',ho,shifted,shifted,shifted] at h
  exact h

def base (L : ℕ) [NeZero L] :=
  ∫ x : ZMod L → X, ∏ t : ZMod L, K (x t) (x (t+1)) ∂spatialLaw L M

theorem constant (hk : Continuous (Function.uncurry K))
    (hf : ∀ i p, MeasurePreserving (F i p) μₛ μₛ) (a : I) :
    test K F u (fun _ ↦ a) = base K L := by
  let φ (x : T → X) := ∏ t : T, K (x t) (x (t+1))
  have hc : Continuous φ :=
    continuous_finsetProd _ fun t _ ↦ hk.comp
        (show Continuous (fun x : T → X ↦ (x t,x (t+1))) from
          (continuous_apply t).prodMk (continuous_apply _))
  let f (x : T → X) (t : T) := F a (u t) (x t)
  have hp : MeasurePreserving f (spatialLaw L M) (spatialLaw L M) :=
    measurePreserving_pi (fun _ : T ↦ μₛ) (fun _ ↦ μₛ) (fun t ↦ hf a (u t))
  change (∫ x, φ (f x) ∂spatialLaw L M) = ∫ x, φ x ∂spatialLaw L M
  exact (integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
    (congrArg (fun ν ↦ ∫ x, φ x ∂ν) hp.map_eq)

theorem colored [Finite I] (hl : L = 2 * n) (hn : 0 < n)
    (hk : Continuous (Function.uncurry K)) (hs : ∀ x y, K x y = K y x)
    (hK : ∀ x y, 0 < K x y) (hf : ∀ i p, Continuous (F i p))
    (hp : ∀ i p, MeasurePreserving (F i p) μₛ μₛ) (τ : T → I) :
    test K F u τ ≤ base K L := by
  have hpos : 0 < base K L := by
    let φ (x : T → X) := ∏ t : T, K (x t) (x (t+1))
    have hc : Continuous φ := continuous_finsetProd _ fun t _ ↦
      hk.comp
        (show Continuous (fun x : T → X ↦ (x t,x (t+1))) from
          (continuous_apply t).prodMk (continuous_apply _))
    have he (x : T → X) : 0 < φ x := Finset.prod_pos fun _ _ ↦ hK _ _
    have : (spatialLaw L M).IsOpenPosMeasure := by
      unfold spatialLaw sliceHaar3D
      infer_instance
    exact integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x ↦ (he x).le) (he 1).ne'
  let z (σ : T → I) := test K F u σ / base K L
  have hz (σ : T → I) : 0 ≤ z σ := div_nonneg
    (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (hK _ _).le) hpos.le
  have hr (c : T) (σ : T → I) :
      z σ ^ 2 ≤ z (keepRefl n c σ) * z (otherRefl n c σ) := by
    unfold z
    rw [div_pow,div_mul_div_comm,←sq]
    exact div_le_div_of_nonneg_right (cut K F u hl hn hk hs hf c σ) (sq_nonneg _)
  have hc (a : I) : z (fun _ ↦ a) ≤ 1 := by
    unfold z
    rw [constant K F u hk hp,div_self hpos.ne']
  exact (div_le_one hpos).mp
    (arrangement_le_one_of_reflection_positive hl z hz hr hc τ)

/-- Separate Haar-preserving maps at the two ends of every edge.
They can be unrelated on the two edges incident at one vertex. -/
theorem circular_motion (hl : L = 2 * n) (hn : 0 < n)
    (hk : Continuous (Function.uncurry K)) (hs : ∀ x y, K x y = K y x)
    (hK : ∀ x y, 0 < K x y) {A B : T → X → X}
    (ha : ∀ t, Continuous (A t)) (hb : ∀ t, Continuous (B t))
    (hp : ∀ t, MeasurePreserving (A t) μₛ μₛ) (hq : ∀ t, MeasurePreserving (B t) μₛ μₛ) :
    (∫ x : T → X, ∏ t : T, K (A t (x t)) (B t (x (t+1))) ∂spatialLaw L M) ≤
      base K L := by
  let π : T →+* ZMod 2 := ZMod.castHom ⟨n,hl⟩ (ZMod 2)
  let f (t : T) (i : ZMod 2) := if i = π t then A t else B t
  have hf (t : T) (i) : Continuous (f t i) := by
    unfold f
    split
    · exact ha t
    · exact hb t
  have hm (t : T) (i) : MeasurePreserving (f t i) μₛ μₛ := by
    unfold f
    split
    · exact hp t
    · exact hq t
  have hd (t : T) : π (t+1) ≠ π t := by
    rw [map_add,map_one]
    exact fun h ↦ one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
  have h := colored K f π hl hn hk hs hK hf hm (fun t ↦ t)
  simpa only [test,f,ite_true,ite_eq_right (hd _)] using h

end Comparison

section Wilson

variable (β : ℝ)
local notation "W" => wilsonP chi β

def bond (g : Y) (x y : X) :=
  tempW G W g x y * (Real.sqrt (spatW G W x) * Real.sqrt (spatW G W y))

def flat : X → X → ℝ := bond β (1 : Y)

theorem bond_pos (g : Y) (x y : X) : 0 < bond β g x y := by
  have hs (u : X) : 0 < spatW G W u := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (mul_pos (Real.sqrt_pos.mpr (hs _)) (Real.sqrt_pos.mpr (hs _)))

theorem bond_cont {Z : Type*} [TopologicalSpace Z] {g : Z → Y} {x y : Z → X}
    (hg : Continuous g) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z ↦ bond β (g z) (x z) (y z)) := by
  have h := continuous_wilsonP (continuous_charPlaq G su2FundRep) β
  exact (continuous_tempW_comp G h hg hx hy).mul
    ((continuous_spatW_comp G h hx).sqrt.mul (continuous_spatW_comp G h hy).sqrt)

theorem flat_symm (x y : X) : flat β x y = flat β y x := by
  have he := tempW_inv_swap (wilsonP_conj (charPlaq_conj G su2FundRep) β)
    (wilsonP_inv (charPlaq_inv G su2FundRep) β) (1 : Y) x y
  rw [inv_one] at he
  unfold flat bond
  rw [he,mul_comm (Real.sqrt _)]

theorem bond_eq (g : Y) (x y : X) :
    bond β g x y = flat β x (gauge3D g y) := by
  unfold flat bond
  rw [tempW_gauge_upper,one_mul,spatW_gauge (wilsonP_conj (charPlaq_conj G su2FundRep) β)]

def density (g : T → Y) (x : T → X) :=
  ∏ t : T, bond β (g t) (x t) (x (t+1))

theorem density_cont :
    Continuous (Function.uncurry (density (L := L) (M := M) β)) :=
  continuous_finsetProd _ fun t _ ↦
    bond_cont β ((continuous_apply t).comp continuous_fst)
      ((continuous_apply t).comp continuous_snd) ((continuous_apply _).comp continuous_snd)

theorem weight (g : T → Y) (x : T → X) :
    wilsonBoltzmann4D chi β (sliceSplit G L M (g,x)) = density β g x := by
  rw [wilsonBoltzmann4D_eq_planeBoltzmann4D,planeBoltzmann_sliceSplit]
  unfold density bond
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have h : (∏ t : T, Real.sqrt (spatW G W (x (t+1)))) =
      ∏ t : T, Real.sqrt (spatW G W (x t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun _ ↦ rfl)
  rw [h,← Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun t ↦ Real.sqrt (spatW G W (x t)))]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun t _ ↦ ?_)
  exact (Real.mul_self_sqrt (show 0 ≤ spatW G W (x t) from
    Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).symm

def total (g : T → Y) := ∫ x, density β g x ∂spatialLaw L M

theorem total_cont : Continuous (total (M := M) (L := L) β) :=
  continuous_integral_compact _ _ (density_cont β)

theorem total_one : total (M := M) (L := L) β 1 = base (flat (M := M) β) L := rfl

theorem split (H : Ω → ℝ) (hc : Continuous H) :
    (∫ U, wilsonBoltzmann4D chi β U * H U ∂linkHaar4D G Nx) =
      ∫ g, ∫ x, density β g x * H (sliceSplit G L M (g,x))
        ∂spatialLaw L M ∂columnLaw L M := by
  have h := measurePreserving_sliceSplit G L M
  rw [← h.map_eq,(sliceSplit G L M).measurableEmbedding.integral_map]
  have hh : Continuous (fun x ↦ wilsonBoltzmann4D chi β (sliceSplit G L M x) *
      H (sliceSplit G L M x)) :=
    ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul
    hc).comp (continuous_sliceSplit G L M)
  rw [integral_prod _ (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [weight]

theorem partition :
    wilsonPartition4D G chi β Nx = ∫ g, total β g ∂columnLaw L M := by
  simpa only [wilsonPartition4D,total,mul_one] using split β (fun _ : Ω ↦ (1:ℝ)) continuous_const

/-- Uniform in the prescribed temporal links. The two spatial arguments at
one time may be changed independently in the incoming and outgoing layers. -/
theorem opposite (hl : L = 2 * n) (hn : 0 < n) (g : T → Y) {A B : T → X → X}
    (ha : ∀ t, Continuous (A t)) (hb : ∀ t, Continuous (B t))
    (hp : ∀ t, MeasurePreserving (A t) μₛ μₛ) (hq : ∀ t, MeasurePreserving (B t) μₛ μₛ) :
    (∫ x : T → X, ∏ t : T, bond β (g t) (A t (x t)) (B (t+1) (x (t+1)))
       ∂spatialLaw L M) ≤ total (M := M) (L := L) β 1 := by
  simp only [bond_eq,total_one]
  exact circular_motion (flat (M := M) β) hl hn
    (bond_cont β continuous_const continuous_fst continuous_snd)
    (flat_symm β) (bond_pos β 1) (B := fun t y ↦ gauge3D (g t) (B (t+1) y))
    ha (fun t ↦ (gaugeHomeomorph3D G (g t)).continuous.comp (hb _))
    hp (fun t ↦ (measurePreserving_gauge3D G _).comp (hq _))

theorem frozen (hl : L = 2 * n) (hn : 0 < n) (g : T → Y) :
    total β g ≤ total (M := M) (L := L) β 1 :=
  opposite β hl hn g (A := fun _ ↦ id) (B := fun _ ↦ id)
    (fun _ ↦ continuous_id) (fun _ ↦ continuous_id)
    (fun _ ↦ MeasurePreserving.id μₛ) (fun _ ↦ MeasurePreserving.id μₛ)

end Wilson

section Windings
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
  (line_identity line_decay line_cont path_add path_cont path_congr wire_add wire_separate
    wire Outside Bundle read read_cont read_update)
open Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
  (fibre fibre_cont fibre_disintegration)

local notation "ρ" => probHaar G
local notation "η" => siteHaar3D G M
local notation "D" => Site3D M

def surcharge (b : ℕ) := (1/2:ℝ) ^ (2 ^ b)

private lemma compact_int {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z]
    [CompactSpace Z] [BorelSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {f : Z → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma hχ : Continuous chi := continuous_charPlaq G su2FundRep

variable {β : ℝ} {k b : ℕ}

local notation "EL" => ymExpect4D G chi β Nx

theorem on_path (hN : ∀ i, 2 ≤ Nx i) (hb : 0 ≤ β)
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    (x : Site4D Nx) {F : Ω → G → ℝ} (hf : Continuous (Function.uncurry F))
    (hp : ∀ U z, 0 ≤ F U z) (ho : Outside 0 x L F) :
    EL (fun U ↦ F U (axisPathHolonomy U 0 L x)) ≤
      (1 + surcharge b) * EL (fun U ↦ ∫ z, F U z ∂ρ) := by
  let m := 2 ^ (k + b)
  let y := iterShiftSite 0 m x
  let R (U : Ω) := axisPathHolonomy U 0 (L-m) y
  let A (U : Ω) (z : G) := F U (z * R U)
  have ha : Continuous (Function.uncurry A) :=
    hf.comp (continuous_fst.prodMk (continuous_snd.mul ((path_cont 0 y _).comp continuous_fst)))
  have hh : Outside 0 x m A := by
    intro r hr U z
    have he : R (Function.update U (wire 0 x r) z) = R U := by
      refine path_congr 0 y _ fun s hs ↦ ?_
      unfold y
      rw [← wire_add]
      refine Function.update_of_ne ?_ _ _
      intro h
      exact wire_separate 0 x (r := m+s) (s := r) (by change m+s < L; omega)
        (by change r < L; exact hr.trans_le hd) (by omega)
        (congrArg (fun e ↦ e.1 0) h)
    unfold A
    rw [he,ho r (hr.trans_le hd)]
  have he (U : Ω) : F U (axisPathHolonomy U 0 L x) =
      A U (axisPathHolonomy U 0 m x) := by
    have h := path_add 0 x U m (L-m)
    rw [Nat.add_sub_of_le hd] at h
    rw [h]
  have h₁ := (line_cont β 0 x (k + b)).mul ha
  simp_rw [he]
  rw [line_identity β 0 x (k := k+b) hd ha hh, ← ymExpect4D_const_mul]
  apply ymExpect4D_mono G hχ β Nx (continuous_integral_compact ρ _ h₁)
    (continuous_const.mul (continuous_integral_compact ρ _ hf))
  intro U
  have hi : Continuous (fun z : G ↦ (U,z)) := continuous_const.prodMk continuous_id
  have hU : Continuous (A U) := ha.comp hi
  change _ ≤ (1 + surcharge b) * ∫ y, F U y ∂ρ
  rw [← integral_mul_right_eq_self (μ := ρ) (F U) (R U), ← integral_const_mul]
  refine integral_mono (compact_int (h₁.comp hi))
    ((compact_int hU).const_mul _) fun z ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hp U (z * R U))
  have hl := (abs_le.mp (line_decay β 0 x hN hb hk b U z)).2
  exact (sub_le_iff_le_add.mp hl).trans_eq (add_comm _ _)

omit [∀ a, NeZero (M a)] [NeZero L] in
theorem column_site (x : D) (j : ℕ) :
    iterShiftSite (N := Nx) 0 j (consSite4D 0 x) = consSite4D (j:T) x := by
  induction j with
  | zero => simp [iterShiftSite]
  | succ j ih =>
    rw [iterShiftSite,ih,shiftSite4D_cons_zero,Nat.cast_succ]

def columns (L : ℕ) (M : Fin 3 → ℕ) : Bundle (cons4 L M) (Site3D M) where
  dir _ := 0
  base p := consSite4D 0 p
  len _ := L
  short _ := le_rfl
  separate p q hp r _ s _ := by
    intro h
    unfold wire at h
    have he := (Prod.mk.inj h).1
    simp only [column_site] at he
    apply hp
    exact (tail_consSite4D (r:ZMod L) p).symm.trans
      ((congrArg Fin.tail he).trans (tail_consSite4D (s:ZMod L) q))

theorem one_winding (hN : ∀ i, 2 ≤ Nx i) (hb : 0 ≤ β)
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    (p : D) {f : Y → ℝ} (hc : Continuous f) (hp : ∀ V, 0 ≤ f V) :
    EL (fun U ↦ f (read (columns L M) U)) ≤ (1+surcharge b) *
      EL (fun U ↦ ∫ z, f (Function.update (read (columns L M) U) p z) ∂ρ) := by
  let F (U : Ω) (z : G) := f (Function.update (read (columns L M) U) p z)
  have hf : Continuous (Function.uncurry F) :=
    hc.comp (((read_cont _).comp continuous_fst).update p continuous_snd)
  have ho : Outside 0 (consSite4D 0 p) L F := by
    intro i hi U z
    funext a
    exact congrArg f (read_update (columns L M) p hi U z a)
  have he := on_path hN hb hk hd _ hf (fun U z ↦ hp _) ho
  have ha (U : Ω) : F U (axisPathHolonomy U 0 L (consSite4D 0 p)) =
      f (read (columns L M) U) := by
    change f (Function.update (read (columns L M) U) p (read (columns L M) U p)) = _
    rw [Function.update_eq_self]
  simp_rw [ha] at he
  exact he

open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)

theorem subset_windings (hN : ∀ i, 2 ≤ Nx i) (hb : 0 ≤ β)
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    (s : Finset D) {f : Y → ℝ} (hc : Continuous f) (hp : ∀ V, 0 ≤ f V)
    (hs : ∀ V W : Y, (∀ q ∈ s, V q = W q) → f V = f W) :
    EL (fun U ↦ f (read (columns L M) U)) ≤
      (1+surcharge b)^s.card * ∫ V, f V ∂η := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ ↦ f 1 := funext fun V ↦ hs V 1 (by simp)
    conv_lhs => rw [he,ymExpect4D_const G hχ]
    conv_rhs => rw [he,integral_const,probReal_univ,one_smul]
    simp
  | @insert p s hps ih =>
    let a (V : Y) := ∫ z, f (Function.update V p z) ∂ρ
    have ha : Continuous a := continuous_integral_compact ρ _
      (hc.comp (continuous_fst.update p continuous_snd))
    have hs' (V W : Y) (h : ∀ q ∈ s, V q = W q) : a V = a W := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ hs _ _ ?_)
      intro q hq
      by_cases e : q = p
      · subst q
        rw [Function.update_self,Function.update_self]
      rw [Function.update_of_ne e,Function.update_of_ne e]
      exact h q ((Finset.mem_insert.mp hq).resolve_left e)
    have he := ih ha (fun V ↦ integral_nonneg fun z ↦ hp _) hs'
    have hf : (∫ V, a V ∂η) = ∫ V, f V ∂η :=
      (integral_eq_integral_integral_update
        ρ p hc.measurable (compact_int hc)).symm
    rw [hf] at he
    rw [Finset.card_insert_of_notMem hps,pow_succ',mul_assoc]
    exact (one_winding hN hb hk hd p hc hp).trans
      (mul_le_mul_of_nonneg_left he (by unfold surcharge; positivity))

def factor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (b : ℕ) :=
  (1+surcharge b) ^ Fintype.card (Site3D M)

theorem windings (hN : ∀ i, 2 ≤ Nx i) (hb : 0 ≤ β)
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    {f : Y → ℝ} (hc : Continuous f) (hp : ∀ V, 0 ≤ f V) :
    EL (fun U ↦ f (read (columns L M) U)) ≤ factor M b * ∫ V, f V ∂η := by
  simpa only [Finset.card_univ,factor] using
    subset_windings hN hb hk hd Finset.univ hc hp
      (fun V W h ↦ congrArg f (funext fun p ↦ h p (Finset.mem_univ p)))

/-! ## Recovering the original normalizing constant -/

def along (g : T → Y) : ℕ → Y
  | 0 => 1
  | m+1 => along g m * g (m:T)

omit [∀ a, NeZero (M a)] [NeZero L] in
theorem along_cont (j : ℕ) : Continuous (fun g : T → Y ↦ along g j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih => exact ih.mul (continuous_apply _)

omit [∀ a, NeZero (M a)] [NeZero L] in
theorem read_columns (g : T → Y) (x : T → X) :
    read (columns L M) (sliceSplit G L M (g,x)) = along g L := by
  funext p
  suffices ∀ j : ℕ, axisPathHolonomy (sliceSplit G L M (g,x)) 0 j (consSite4D 0 p) =
      along g j p from this L
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [axisPathHolonomy,column_site,sliceSplit_zero,along,Pi.mul_apply,ih]

def seam (L : ℕ) (y : Y) (t : ZMod L) := if t.val + 1 = L then y else 1

omit [∀ a, NeZero (M a)] in
theorem transport (g : T → Y) (t : T) :
    along g t.val * g t = seam L (along g L) t * along g (t+1).val := by
  have h : along g t.val * g t = along g (t.val+1) := by
    rw [along,ZMod.natCast_zmod_val]
  rw [h,seam]
  have he : ((t.val+1 : ℕ) : T) = t+1 := by rw [Nat.cast_add_one,ZMod.natCast_zmod_val]
  have ht := t.val_lt
  split
  next e =>
    rw [e] at he ⊢
    rw [← he,ZMod.natCast_self,ZMod.val_zero,along,mul_one]
  next e =>
    rw [← he,ZMod.val_natCast_of_lt (show t.val+1 < L by omega),one_mul]

theorem gauge_pair (β : ℝ) (g h s v : Y) (he : h * g = s * v) (x y : X) :
    bond β s (gauge3D h x) (gauge3D v y) = bond β g x y := by
  have hj := wilsonP_conj (charPlaq_conj G su2FundRep) β
  unfold bond
  rw [spatW_gauge hj,spatW_gauge hj,tempW_gauge_upper,← he,tempW_gauge_lower hj]

def sweep (g : T → Y) (x : T → X) (t : T) := gauge3D (along g t.val) (x t)

theorem preserve_sweep (g : T → Y) :
    MeasurePreserving (sweep g) (spatialLaw L M) (spatialLaw L M) :=
  measurePreserving_pi (fun _ : T ↦ μₛ) (fun _ ↦ μₛ)
    (fun t ↦ measurePreserving_gauge3D G (along g t.val))

theorem density_seam (β : ℝ) (g : T → Y) (x : T → X) :
    density β g x = density β (seam L (along g L)) (sweep g x) := by
  unfold density
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  unfold sweep
  exact (gauge_pair β (g t) (along g t.val) (seam L (along g L) t)
    (along g (t+1).val) (transport g t) (x t) (x (t+1))).symm

theorem total_seam (β : ℝ) (g : T → Y) :
    total β g = total β (seam L (along g L)) := by
  have hc : Continuous (fun x : T → X ↦ density β (seam L (along g L)) x) := by
    unfold density
    exact continuous_finsetProd _ fun t _ ↦
      bond_cont β continuous_const (continuous_apply t) (continuous_apply (t+1))
  have hp := preserve_sweep g
  unfold total
  conv_rhs =>
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (density_seam β g))

def atSeam (L : ℕ) [NeZero L] (β : ℝ) (V : Y) := total β (seam L V)

theorem seam_cont (β : ℝ) : Continuous (atSeam (M := M) L β) :=
  (total_cont β).comp (show Continuous (seam (M := M) L) from continuous_pi fun t ↦ by
    unfold seam
    by_cases he : t.val+1 = L
    · simp only [he,ite_true]
      exact continuous_id
    · simp only [ite_eq_right he]
      exact continuous_const)

theorem column_haar {f : Y → ℝ} (hc : Continuous f) :
    (∫ g : T → Y, f (along g L) ∂columnLaw L M) = ∫ V, f V ∂η := by
  let H (U : Ω) := f (read (columns L M) U)
  have h := split 0 H (hc.comp (read_cont _))
  have h0 (g : T → Y) (x : T → X) : density 0 g x = 1 :=
    (weight 0 g x).symm.trans (wilsonBoltzmann4D_beta_zero _ _)
  have he (g : T → Y) (x : T → X) : H (sliceSplit G L M (g,x)) = f (along g L) :=
    congrArg f (read_columns _ _)
  simp only [h0,he,one_mul,integral_const,probReal_univ,one_smul] at h
  have hy := fibre_disintegration (columns L M) 0 (fun _ ↦ (1:Y)) (fun _ ↦ (1:ℝ))
    (fun _ ↦ NeZero.pos L) continuous_const (fun _ _ _ ↦ rfl)
    continuous_const (fun _ _ _ ↦ rfl) hc
  rw [← h]
  simpa only [H,fibre,wilsonBoltzmann4D_beta_zero,integral_const,probReal_univ,
    one_smul,mul_one,inv_one,one_mul,siteHaar3D] using hy.symm

theorem winding_integral (β : ℝ) {f : Y → ℝ} (hc : Continuous f) :
    (∫ U, wilsonBoltzmann4D chi β U * f (read (columns L M) U) ∂linkHaar4D G Nx) =
      ∫ V, atSeam L β V * f V ∂η := by
  rw [split β (fun U ↦ f (read (columns L M) U)) (hc.comp (read_cont _)),
    ← column_haar (L := L) (f := fun v ↦ atSeam L β v * f v) ((seam_cont β).mul hc)]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  simp only [read_columns,integral_mul_const,atSeam]
  exact congrArg (· * f (along g L)) (total_seam β g)

theorem seam_bound (hN : ∀ i, 2 ≤ Nx i) (hb : 0 ≤ β)
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L) (V : Y) :
    atSeam L β V ≤ factor M b * wilsonPartition4D G chi β Nx := by
  let Z := wilsonPartition4D G chi β Nx
  let B := factor M b * Z
  let f (v : Y) := max (atSeam L β v - B) 0
  have hc : Continuous f := ((seam_cont β).sub continuous_const).max continuous_const
  have hw := windings hN hb hk hd hc (fun _ ↦ le_max_right _ _)
  unfold ymExpect4D at hw
  rw [winding_integral β hc,div_le_iff₀ (wilsonPartition4D_pos G hχ β Nx)] at hw
  have he : ∫ v, f v ^ 2 ∂η ≤ 0 := by
    have h (v : Y) : f v ^ 2 = atSeam L β v * f v - B * f v := by
      rw [← sub_mul]
      unfold f
      rcases le_total (atSeam L β v - B) 0 with h|h
      · rw [max_eq_right h]
        ring
      · rw [max_eq_left h,sq]
    simp_rw [h]
    have hq : Integrable (fun v ↦ atSeam L β v * f v) η := compact_int ((seam_cont β).mul hc)
    have hB : Integrable (fun v ↦ B * f v) η := (compact_int hc).const_mul _
    rw [integral_sub hq hB,integral_const_mul,sub_nonpos]
    exact hw.trans_eq (by unfold B Z; ring)
  by_contra! h
  have h₁ : 0 < f V := lt_max_of_lt_left (sub_pos.mpr h)
  have : (siteHaar3D G M).IsOpenPosMeasure := by unfold siteHaar3D; infer_instance
  have h₂ : 0 < ∫ v, f v ^ 2 ∂η := integral_pos_of_integrable_nonneg_nonzero
    (hc.pow 2) (compact_int (hc.pow 2)) (fun _ ↦ sq_nonneg _) (pow_pos h₁ 2).ne'
  exact h₂.not_ge he

/-- The product of all deformed layers, divided by the physical partition
function, costs at most one factor per spatial site. That factor differs
from one by at most two to the power minus two to the power b. -/
theorem motion_bound (hl : L = 2 * n) (hn : 0 < n) (hN : ∀ i, 2 ≤ Nx i)
    (hb : 0 ≤ β) (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    (g : T → Y) {A B : T → X → X}
    (ha : ∀ t, Continuous (A t)) (hh : ∀ t, Continuous (B t))
    (hp : ∀ t, MeasurePreserving (A t) μₛ μₛ) (hq : ∀ t, MeasurePreserving (B t) μₛ μₛ) :
    (∫ x : T → X, ∏ t : T, bond β (g t) (A t (x t)) (B (t+1) (x (t+1)))
       ∂spatialLaw L M) ≤ factor M b * wilsonPartition4D G chi β Nx := by
  have he : seam L (1:Y) = 1 := by
    funext t
    simp [seam]
  have h := seam_bound hN hb hk hd (1:Y)
  rw [atSeam,he] at h
  exact (opposite β hl hn g ha hh hp hq).trans h
end Windings

end
end Aperanton.OppositeMotionsOnEverySpatialSliceOfTheWilsonCircle4D
