/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
import Aperanton.RegionConditionalExpectation4D
import Aperanton.FineFibreGaussianShift4D

/-!
# The self-calibrating chessboard for conditional exponential moments

Namespace
`Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's expectation `ymExpect4D` on the torus, the conditional expectation `regionCondExpect` of
a set `P` of links given the links outside `P` (root 661), and the copies `H (tilePull L t U)` of
a function `H` of the closed base tile at the tiles `t` of the side `L` (root 2292).

## What it proves

1. `regionCondExpect_pos`: the conditional expectation of a continuous positive function is
   positive.
2. `ymExpect4D_mul_prod_regionCondExpect_eq`: THE PRODUCT LAW ON SEVERAL REGIONS. If every
   plaquette that reads the region `P i` lies in `Q i`, the function `Φ i` reads only `Q i`, and
   `Q j` holds no link of `P i` for `j ≠ i`, then under a factor `F` that reads no `P i` the mean
   of `F` times the product of the conditional expectations is the mean of `F` times the product
   of the functions.
3. `ymExpect4D_reflAtConf`, `ymExpect4D_tilePull`: Wilson's expectation does not change under the
   reflection at a hyperplane, and `ymExpect4D (F (tilePull L t U)) = ymExpect4D F`.
4. `condLogMoment`: the logarithm of the conditional mean of `exp (a H)` given the links outside
   `P`. `tileLogMoment`: one over the number of the tiles times the logarithm of the mean of
   `exp (a ∑ t, H (tilePull L t U))`. `ymExpect4D_exp_le_exp_tileLogMoment`: the exponential
   moment of `H` is at most the exponential of the second.
5. `self_calibrating_tile`: ONE TILE. Every side of the torus is an even number of tiles of the
   side `L`. For every compact group, every continuous class function `s` with `s u⁻¹ = s u`,
   every real coupling, every real `a`, every set `P` of links, every tile `t` and every
   continuous `H` that reads only the closed base tile:

       ymExpect4D (exp (condLogMoment P (H ∘ tilePull L t) a U - tileLogMoment H a)) ≤ 1.

6. `self_calibrating_tiles`: SEVERAL TILES. The same for the sum over a set `B` of tiles, with a
   function `H t`, a real `a t` and a region `P t` at each tile, when the regions are apart in
   the sense of the product law:

       ymExpect4D (exp (∑ t ∈ B, (condLogMoment (P t) .. (a t) U - tileLogMoment (H t) (a t))))
         ≤ 1.

7. `mul_ymExpect4D_le_tileLogMoment`: `a * ymExpect4D H ≤ tileLogMoment H a`.
   `one_le_linear_counterterm`: with `a * ymExpect4D H` in the place of `tileLogMoment H a` the
   mean of 5 is at least `1`, for every `P`, every `a` and every continuous `H`.

## The row

`ymExpect4D_mul_regionCondExpect_eq` (root 661) holds the product law for one region, and
`ymExpect4D_disjoint_balls_prod_eq` (root 552) holds it for the pinned balls of the torus
distance. The chessboard of closed tiles for several functions is root 2292. A bound of the
exponential moment of a conditional logarithmic moment with no hypothesis on the coupling was in
no statement of the library.

## The constants

No constant enters: the right side is `1`. For a constant function `H` both logarithmic moments
are `a` times the constant and the mean is `1`; at `a = 0` it is `1` for every `H`.

## The controls

`one_le_linear_counterterm` is the control of the calibration: the linear counterterm reverses
the inequality. The logarithmic moment of all tiles cannot be replaced by its linear part.

## The field it works towards

The first conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626), the exponential moment of the
centred annulus mean of the cell field on the spanning event; it is the premise `h2A` of root
1594, the end theorem. The conditional logarithmic moment is `a` times the conditional mean plus
a term of the second order in `a`; statement 5 bounds its exponential moment at every coupling.

## The proofs

The product law by induction on the set of the regions: one conditional expectation is taken out
at a time, and the others read no link of its region. The invariance under `tilePull`: two mirrors
or one carry a coordinate of the tile to `0`. Statements 5 and 6: the exponential of the
conditional logarithmic moment is a conditional mean, the product law takes the conditional means
out, and the chessboard of closed tiles bounds the mean of the product.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeGroup4D
open Aperanton.Peristrophe Aperanton.RegionConditionalExpectation4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D

namespace Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D

noncomputable section

/-! ## Section 1. The product law of conditional expectations on several regions -/

section ProductLaw

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The conditional expectation of a continuous positive function is positive. -/
theorem regionCondExpect_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    (hpos : ∀ U, 0 < Φ U) (W : Link4D N → G) : 0 < regionCondExpect G s β P Φ W := by
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hΦ.continuousOn
  have hpatch : Continuous fun u : Subtype P → G ↦ patchLinks P u W :=
    continuous_patchLinks_left P W
  have hw : Continuous fun u : Subtype P → G ↦ wilsonBoltzmann4D s β (patchLinks P u W) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hZ := regionCondPartition_pos G hs β P W
  have hle : Φ U₀ * regionCondPartition G s β P W ≤
      ∫ u, wilsonBoltzmann4D s β (patchLinks P u W) * Φ (patchLinks P u W)
        ∂(regionHaar G N P) := by
    unfold regionCondPartition
    rw [← integral_const_mul]
    refine integral_mono
      ((continuous_const.mul hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hw.mul (hΦ.comp hpatch)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun u ↦ ?_
    change Φ U₀ * wilsonBoltzmann4D s β (patchLinks P u W) ≤
      wilsonBoltzmann4D s β (patchLinks P u W) * Φ (patchLinks P u W)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hU₀ (Set.mem_univ _)) (wilsonBoltzmann4D_pos s β _).le
  unfold regionCondExpect
  exact div_pos (lt_of_lt_of_le (mul_pos (hpos U₀) hZ) hle) hZ

/-- **THE PRODUCT LAW ON SEVERAL REGIONS.** Every plaquette that reads the region `P i` lies in
    `Q i`, the function `Φ i` reads only `Q i`, and `Q j` holds no link of `P i` for `j ≠ i`:
    under a factor that reads no `P i`, the mean of the product of the conditional expectations
    is the mean of the product of the functions. -/
theorem ymExpect4D_mul_prod_regionCondExpect_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {J : Type*} (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)]
    (Q : J → Link4D N → Prop) (Φ : J → (Link4D N → G) → ℝ) (hΦ : ∀ i, Continuous (Φ i))
    (S : Finset J) :
    (∀ i ∈ S, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ e, Q j e → ¬ P i e) →
    (∀ i ∈ S, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → Φ i U = Φ i V) →
    ∀ F : (Link4D N → G) → ℝ, Continuous F →
      (∀ i ∈ S, ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → F U = F V) →
      ymExpect4D G s β N (fun U ↦ F U * ∏ i ∈ S, regionCondExpect G s β (P i) (Φ i) U) =
        ymExpect4D G s β N (fun U ↦ F U * ∏ i ∈ S, Φ i U) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ F _ _
    simp only [Finset.prod_empty]
  | insert a S ha ih =>
    intro hPQ hdisj hloc F hF hF_loc
    have hC : ∀ i, Continuous (regionCondExpect G s β (P i) (Φ i)) := fun i ↦
      (continuous_regionCondExpect G hs β (P i) (hΦ i)).2
    have ha' : a ∈ insert a S := Finset.mem_insert_self a S
    have hsub : ∀ i ∈ S, i ∈ insert a S := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hne : ∀ i ∈ S, i ≠ a := fun i hi h ↦ ha (h ▸ hi)
    have h1 := ymExpect4D_mul_regionCondExpect_eq G hs β (P a)
      (H := fun U ↦ F U * ∏ i ∈ S, regionCondExpect G s β (P i) (Φ i) U) (Φ := Φ a)
      (hF.mul (continuous_finsetProd _ fun i _ ↦ hC i)) (hΦ a) fun U V hUV ↦ by
        rw [hF_loc a ha' U V hUV]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        exact regionCondExpect_congr_closure G s β (P i) (hPQ i (hsub i hi))
          (hloc i (hsub i hi)) fun e he _ ↦
            hUV e (hdisj a ha' i (hsub i hi) (hne i hi).symm e he)
    have h2 := ih (fun i hi ↦ hPQ i (hsub i hi))
      (fun i hi j hj ↦ hdisj i (hsub i hi) j (hsub j hj)) (fun i hi ↦ hloc i (hsub i hi))
      (fun U ↦ F U * Φ a U) (hF.mul (hΦ a)) fun i hi U V hUV ↦ by
        rw [hF_loc i (hsub i hi) U V hUV, hloc a ha' U V fun e he ↦
          hUV e (hdisj i (hsub i hi) a ha' (hne i hi) e he)]
    calc ymExpect4D G s β N
          (fun U ↦ F U * ∏ i ∈ insert a S, regionCondExpect G s β (P i) (Φ i) U)
        = ymExpect4D G s β N (fun U ↦
            (F U * ∏ i ∈ S, regionCondExpect G s β (P i) (Φ i) U) *
              regionCondExpect G s β (P a) (Φ a) U) := by
          refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
          rw [Finset.prod_insert ha]
          ring
      _ = ymExpect4D G s β N (fun U ↦
            (F U * ∏ i ∈ S, regionCondExpect G s β (P i) (Φ i) U) * Φ a U) := h1.symm
      _ = ymExpect4D G s β N (fun U ↦
            (F U * Φ a U) * ∏ i ∈ S, regionCondExpect G s β (P i) (Φ i) U) := by
          refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
          ring
      _ = ymExpect4D G s β N (fun U ↦ (F U * Φ a U) * ∏ i ∈ S, Φ i U) := h2
      _ = ymExpect4D G s β N (fun U ↦ F U * ∏ i ∈ insert a S, Φ i U) := by
          refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
          rw [Finset.prod_insert ha]
          ring

end ProductLaw

/-! ## Section 2. Wilson's expectation does not change under the maps of the tiles -/

section Invariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- Wilson's expectation does not change under the reflection at a hyperplane. -/
theorem ymExpect4D_reflAtConf (μ : Fin 4) (h : ZMod (N μ)) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (reflAtConf μ h U)) = ymExpect4D G s β N F := by
  have h1 := ymExpect4D_actConf G (SignedPerm4.reflAxis μ) (reflAxisCompat μ N) hs_conj hs_inv β
    (fun V ↦ F (shiftConfig (axisSite μ h) V))
  have e : (fun U : Link4D N → G ↦ F (reflAtConf μ h (shiftConfig (axisSite μ h) U))) =
      fun U ↦ F (shiftConfig (axisSite μ h) (reflLinkConfigAxis μ U)) :=
    funext fun U ↦ by rw [reflAtConf_shiftConfig]
  rw [← ymExpect4D_shiftConfig s β (axisSite μ h) (fun U ↦ F (reflAtConf μ h U)), e]
  exact h1.symm.trans (ymExpect4D_shiftConfig s β (axisSite μ h) F)

/-- Two mirrors carry the coordinate of a tile on one axis to `0`. -/
theorem exists_mirror_to_zero (μ : Fin 4) (t : ∀ κ, ZMod (m κ)) :
    (∃ c, update t μ 0 = mirrorTile μ c t) ∨
      ∃ c c', update t μ 0 = mirrorTile μ c' (mirrorTile μ c t) := by
  have hv : ((t μ).val : ZMod (m μ)) = t μ := ZMod.natCast_zmod_val _
  rcases Nat.even_or_odd' (t μ).val with ⟨k, hk | hk⟩
  · right
    refine ⟨0, -(k : ZMod (m μ)), ?_⟩
    have e : 2 * -(k : ZMod (m μ)) - 1 - (2 * 0 - 1 - t μ) = 0 := by
      rw [← hv, hk, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [mirrorTile, mirrorTile, update_self, update_idem, e]
  · left
    refine ⟨(k : ZMod (m μ)) + 1, ?_⟩
    have e : 2 * ((k : ZMod (m μ)) + 1) - 1 - t μ = 0 := by
      rw [← hv, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [mirrorTile, e]

/-- **WILSON'S EXPECTATION OF A FUNCTION READ FROM ANY TILE IS THAT OF THE FUNCTION.** -/
theorem ymExpect4D_tilePull (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (t : ∀ κ, ZMod (m κ)) (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (tilePull L t U)) = ymExpect4D G s β N F := by
  have h2 : ∀ μ, 2 ∣ m μ := fun μ ↦ ⟨n μ, hm μ⟩
  have hmir : ∀ (μ : Fin 4) (c : ZMod (m μ)) (t : ∀ κ, ZMod (m κ)),
      ymExpect4D G s β N (fun U ↦ F (tilePull L (mirrorTile μ c t) U)) =
        ymExpect4D G s β N (fun U ↦ F (tilePull L t U)) := by
    intro μ c t
    rw [← ymExpect4D_reflAtConf μ (tileOff (N μ) L c) hs_conj hs_inv β
      (fun U ↦ F (tilePull L t U))]
    refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
    rw [tilePull_reflAtConf hN h2]
  have hupd : ∀ (μ : Fin 4) (t : ∀ κ, ZMod (m κ)),
      ymExpect4D G s β N (fun U ↦ F (tilePull L (update t μ 0) U)) =
        ymExpect4D G s β N (fun U ↦ F (tilePull L t U)) := by
    intro μ t
    rcases exists_mirror_to_zero μ t with ⟨c, hc⟩ | ⟨c, c', hc⟩
    · rw [hc, hmir]
    · rw [hc, hmir, hmir]
  have hall : ∀ S : Finset (Fin 4),
      ymExpect4D G s β N (fun U ↦ F (tilePull L (S.piecewise 0 t) U)) =
        ymExpect4D G s β N (fun U ↦ F (tilePull L t U)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert μ S _ ih => rw [Finset.piecewise_insert, Pi.zero_apply, hupd, ih]
  have h := hall Finset.univ
  rw [Finset.piecewise_univ] at h
  rw [← h]
  refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
  rw [tilePull_zero]

end Invariance

/-! ## Section 3. The conditional and the all-tile logarithmic moments -/

section LogMoments

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The logarithm of the conditional exponential moment of `a * H` given the links outside
    `P`. -/
def condLogMoment (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) : ℝ :=
  Real.log (regionCondExpect G s β P (fun U ↦ Real.exp (a * H U)) W)

/-- The sum of the copies of `H` read from all tiles. -/
def tileSum (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ) (H : (Link4D N → G) → ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ t : (∀ κ, ZMod (m κ)), H (tilePull L t U)

/-- The logarithm, for one tile, of the exponential moment of `a` times the sum of the copies of
    `H` read from all tiles. -/
def tileLogMoment (s : G → ℝ) (β : ℝ) (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ)
    (H : (Link4D N → G) → ℝ) (a : ℝ) : ℝ :=
  (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
    Real.log (ymExpect4D G s β N (fun U ↦ Real.exp (a * tileSum G m L H U)))

end LogMoments

section Continuity

variable {G : Type*} [TopologicalSpace G] {N : Fin 4 → ℕ}

theorem continuous_exp_mul {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ) :
    Continuous fun U ↦ Real.exp (a * H U) :=
  Real.continuous_exp.comp (continuous_const.mul hH)

variable [Group G] [IsTopologicalGroup G] {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

theorem continuous_tileSum {H : (Link4D N → G) → ℝ} (hH : Continuous H) :
    Continuous (tileSum G m L H) :=
  continuous_finsetSum _ fun t _ ↦ hH.comp (continuous_tilePull L t)

end Continuity

section SelfCalibrating

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- The exponential of the all-tile logarithmic moment is the all-tile mean of the exponential
    moment. -/
theorem exp_tileLogMoment {s : G → ℝ} (hs : Continuous s) (β : ℝ) {H : (Link4D N → G) → ℝ}
    (hH : Continuous H) (a : ℝ) :
    Real.exp (tileLogMoment G s β m L H a) =
      ymExpect4D G s β N
        (fun U ↦ ∏ t : (∀ κ, ZMod (m κ)), Real.exp (a * H (tilePull L t U))) ^
          ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := by
  have e : (fun U : Link4D N → G ↦
      ∏ t : (∀ κ, ZMod (m κ)), Real.exp (a * H (tilePull L t U))) =
        fun U ↦ Real.exp (a * tileSum G m L H U) :=
    funext fun U ↦ by rw [← Real.exp_sum, tileSum, Finset.mul_sum]
  have hpos : 0 < ymExpect4D G s β N (fun U ↦ Real.exp (a * tileSum G m L H U)) :=
    ymExpect4D_pos_of_pos hs β (continuous_exp_mul (continuous_tileSum hH) a) fun _ ↦
      Real.exp_pos _
  rw [e, Real.rpow_def_of_pos hpos, tileLogMoment, mul_comm]

/-- The exponential of the conditional logarithmic moment is the conditional exponential
    moment. -/
theorem exp_condLogMoment {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ)
    (W : Link4D N → G) :
    Real.exp (condLogMoment G s β P H a W) =
      regionCondExpect G s β P (fun U ↦ Real.exp (a * H U)) W :=
  Real.exp_log (regionCondExpect_pos hs β P (continuous_exp_mul hH a) (fun _ ↦ Real.exp_pos _) W)

/-- **THE TILTED BOX CHESSBOARD.** The exponential moment of a function of one closed tile is at
    most the exponential of its all-tile logarithmic moment. -/
theorem ymExpect4D_exp_le_exp_tileLogMoment (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) :
    ymExpect4D G s β N (fun U ↦ Real.exp (a * H U)) ≤
      Real.exp (tileLogMoment G s β m L H a) := by
  rw [exp_tileLogMoment hs β hH a]
  exact ymExpect4D_closed_tile_le_rpow hN hm hs hs_conj hs_inv β (continuous_exp_mul hH a)
    (fun _ ↦ (Real.exp_pos _).le) fun U V hUV ↦ by rw [hH_loc U V hUV]

/-- **THE SELF-CALIBRATING INEQUALITY FOR ONE TILE.** For every coupling, every real `a`, every
    set `P` of links and every continuous `H` that reads one closed tile: the mean of the
    exponential of the conditional logarithmic moment of `H` given the links outside `P`, less
    the all-tile logarithmic moment, is at most `1`. -/
theorem self_calibrating_tile (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) :
    ymExpect4D G s β N (fun U ↦ Real.exp
      (condLogMoment G s β P (fun V ↦ H (tilePull L t V)) a U - tileLogMoment G s β m L H a)) ≤
        1 := by
  have hHt : Continuous fun V : Link4D N → G ↦ H (tilePull L t V) :=
    hH.comp (continuous_tilePull L t)
  have hpull := ymExpect4D_mul_regionCondExpect_eq G hs β P (H := fun _ ↦ (1 : ℝ))
    (Φ := fun V ↦ Real.exp (a * H (tilePull L t V))) continuous_const
    (continuous_exp_mul hHt a) fun _ _ _ ↦ rfl
  simp only [one_mul] at hpull
  have e : (fun U : Link4D N → G ↦ Real.exp
      (condLogMoment G s β P (fun V ↦ H (tilePull L t V)) a U - tileLogMoment G s β m L H a)) =
        fun U ↦ Real.exp (-tileLogMoment G s β m L H a) *
          regionCondExpect G s β P (fun V ↦ Real.exp (a * H (tilePull L t V))) U :=
    funext fun U ↦ by
      rw [sub_eq_add_neg, Real.exp_add, exp_condLogMoment hs β P hHt, mul_comm]
  rw [e, ymExpect4D_const_mul G s β N, ← hpull,
    ymExpect4D_tilePull hN hm hs_conj hs_inv β t fun U ↦ Real.exp (a * H U)]
  calc Real.exp (-tileLogMoment G s β m L H a) *
        ymExpect4D G s β N (fun U ↦ Real.exp (a * H U))
      ≤ Real.exp (-tileLogMoment G s β m L H a) * Real.exp (tileLogMoment G s β m L H a) :=
        mul_le_mul_of_nonneg_left
          (ymExpect4D_exp_le_exp_tileLogMoment hN hm hs hs_conj hs_inv β hH hH_loc a)
          (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **THE SELF-CALIBRATING INEQUALITY FOR SEVERAL TILES.** A set `B` of tiles, for each tile a
    function `H t` of the closed base tile, a real `a t`, and a region `P t` whose plaquettes
    lie in a set `Q t` that holds what the copy of `H t` reads and no link of the other regions:
    the mean of the exponential of the sum of the calibrated conditional logarithmic moments is
    at most `1`. -/
theorem self_calibrating_tiles (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (B : Finset (∀ κ, ZMod (m κ)))
    (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop) [∀ t, DecidablePred (P t)]
    (Q : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    (hPQ : ∀ t ∈ B, ∀ p : Plaquette4D N, plaqReads (P t) p → plaqInside (Q t) p)
    (hdisj : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → ∀ e, Q t' e → ¬ P t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V)
    (hQ : ∀ t ∈ B, ∀ U V : Link4D N → G, (∀ e, Q t e → U e = V e) →
      H t (tilePull L t U) = H t (tilePull L t V))
    (a : (∀ κ, ZMod (m κ)) → ℝ) :
    ymExpect4D G s β N (fun U ↦ Real.exp (∑ t ∈ B,
      (condLogMoment G s β (P t) (fun V ↦ H t (tilePull L t V)) (a t) U -
        tileLogMoment G s β m L (H t) (a t)))) ≤ 1 := by
  classical
  have hHt : ∀ t, Continuous fun V : Link4D N → G ↦ H t (tilePull L t V) := fun t ↦
    (hH t).comp (continuous_tilePull L t)
  have hprod := ymExpect4D_mul_prod_regionCondExpect_eq hs β P Q
    (fun t V ↦ Real.exp (a t * H t (tilePull L t V))) (fun t ↦ continuous_exp_mul (hHt t) (a t))
    B hPQ hdisj (fun t ht U V hUV ↦ by rw [hQ t ht U V hUV]) (fun _ ↦ 1) continuous_const
    fun _ _ _ _ _ ↦ rfl
  simp only [one_mul] at hprod
  have e : (fun U : Link4D N → G ↦ Real.exp (∑ t ∈ B,
      (condLogMoment G s β (P t) (fun V ↦ H t (tilePull L t V)) (a t) U -
        tileLogMoment G s β m L (H t) (a t)))) =
      fun U ↦ (∏ t ∈ B, Real.exp (tileLogMoment G s β m L (H t) (a t)))⁻¹ *
        ∏ t ∈ B, regionCondExpect G s β (P t)
          (fun V ↦ Real.exp (a t * H t (tilePull L t V))) U := by
    funext U
    rw [Real.exp_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add, exp_condLogMoment hs β (P t) (hHt t), Real.exp_neg,
      mul_comm]
  have hpos : 0 < ∏ t ∈ B, Real.exp (tileLogMoment G s β m L (H t) (a t)) :=
    Finset.prod_pos fun t _ ↦ Real.exp_pos _
  have hchess := ymExpect4D_closed_tile_chessboard_finset hN hm hs hs_conj hs_inv β B
    (fun t U ↦ Real.exp (a t * H t U)) (fun t ↦ continuous_exp_mul (hH t) (a t))
    (fun _ _ ↦ (Real.exp_pos _).le) fun t U V hUV ↦ by rw [hH_loc t U V hUV]
  have hchess' : ymExpect4D G s β N
      (fun U ↦ ∏ t ∈ B, Real.exp (a t * H t (tilePull L t U))) ≤
        ∏ t ∈ B, Real.exp (tileLogMoment G s β m L (H t) (a t)) :=
    hchess.trans (le_of_eq (Finset.prod_congr rfl fun t _ ↦
      (exp_tileLogMoment hs β (hH t) (a t)).symm))
  rw [e, ymExpect4D_const_mul G s β N, hprod]
  calc (∏ t ∈ B, Real.exp (tileLogMoment G s β m L (H t) (a t)))⁻¹ *
        ymExpect4D G s β N (fun U ↦ ∏ t ∈ B, Real.exp (a t * H t (tilePull L t U)))
      ≤ (∏ t ∈ B, Real.exp (tileLogMoment G s β m L (H t) (a t)))⁻¹ *
          ∏ t ∈ B, Real.exp (tileLogMoment G s β m L (H t) (a t)) :=
        mul_le_mul_of_nonneg_left hchess' (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-! ## Section 4. The linear counterterm -/

/-- The mean of the exponential of a continuous function less its mean is at least `1`. -/
theorem one_le_ymExpect4D_exp_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    1 ≤ ymExpect4D G s β N (fun U ↦ Real.exp (F U - ymExpect4D G s β N F)) := by
  have hc : Continuous fun _ : Link4D N → G ↦ 1 - ymExpect4D G s β N F := continuous_const
  have hlin : Continuous fun U : Link4D N → G ↦ F U + (1 - ymExpect4D G s β N F) := hF.add hc
  have hexp : Continuous fun U : Link4D N → G ↦ Real.exp (F U - ymExpect4D G s β N F) :=
    Real.continuous_exp.comp (hF.sub continuous_const)
  have h := ymExpect4D_mono G hs β N hlin hexp fun U ↦ by
    have := Real.add_one_le_exp (F U - ymExpect4D G s β N F)
    linarith
  rw [ymExpect4D_add G hs β N hF hc, ymExpect4D_const G hs β N] at h
  linarith

/-- **THE ALL-TILE LOGARITHMIC MOMENT IS AT LEAST ITS LINEAR PART** `a` times the mean of `H`. -/
theorem mul_ymExpect4D_le_tileLogMoment (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (a : ℝ) :
    a * ymExpect4D G s β N H ≤ tileLogMoment G s β m L H a := by
  have h1 := one_le_ymExpect4D_exp_sub (N := N) (F := fun U ↦ a * H U) hs β
    (continuous_const.mul hH)
  rw [ymExpect4D_const_mul G s β N a H] at h1
  have e : (fun U : Link4D N → G ↦ Real.exp (a * H U - a * ymExpect4D G s β N H)) =
      fun U ↦ Real.exp (-(a * ymExpect4D G s β N H)) * Real.exp (a * H U) :=
    funext fun U ↦ by rw [← Real.exp_add, neg_add_eq_sub]
  rw [e, ymExpect4D_const_mul G s β N] at h1
  have h2 := ymExpect4D_exp_le_exp_tileLogMoment hN hm hs hs_conj hs_inv β hH hH_loc a
  have h3 : 1 ≤ Real.exp (-(a * ymExpect4D G s β N H)) *
      Real.exp (tileLogMoment G s β m L H a) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff] at h3
  linarith

/-- **THE LINEAR COUNTERTERM REVERSES THE INEQUALITY.** With `a` times the mean of `H` in the
    place of the all-tile logarithmic moment the mean is at least `1`, for every set of links,
    every `a` and every continuous `H`. -/
theorem one_le_linear_counterterm {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) :
    1 ≤ ymExpect4D G s β N (fun U ↦
      Real.exp (condLogMoment G s β P H a U - a * ymExpect4D G s β N H)) := by
  have hpull := ymExpect4D_mul_regionCondExpect_eq G hs β P (H := fun _ ↦ (1 : ℝ))
    (Φ := fun V ↦ Real.exp (a * H V)) continuous_const (continuous_exp_mul hH a)
    fun _ _ _ ↦ rfl
  simp only [one_mul] at hpull
  have e : (fun U : Link4D N → G ↦
      Real.exp (condLogMoment G s β P H a U - a * ymExpect4D G s β N H)) =
        fun U ↦ Real.exp (-(a * ymExpect4D G s β N H)) *
          regionCondExpect G s β P (fun V ↦ Real.exp (a * H V)) U :=
    funext fun U ↦ by
      rw [sub_eq_add_neg, Real.exp_add, exp_condLogMoment hs β P hH, mul_comm]
  have e2 : (fun U : Link4D N → G ↦ Real.exp (a * H U - a * ymExpect4D G s β N H)) =
      fun U ↦ Real.exp (-(a * ymExpect4D G s β N H)) * Real.exp (a * H U) :=
    funext fun U ↦ by rw [← Real.exp_add, neg_add_eq_sub]
  have h1 := one_le_ymExpect4D_exp_sub (N := N) (F := fun U ↦ a * H U) hs β
    (continuous_const.mul hH)
  rw [ymExpect4D_const_mul G s β N a H, e2, ymExpect4D_const_mul G s β N] at h1
  rw [e, ymExpect4D_const_mul G s β N, ← hpull]
  exact h1

end SelfCalibrating

end

end Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
