/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D
import Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
import Aperanton.SwapDefectAnalytic4D
import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
import Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D
import Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D
import Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
import Aperanton.UniformExponentialMomentForTheActualStapledWilsonLink4D
import Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
import Aperanton.AFreeExponentialBudgetForEveryWilsonCellAndItsFourLinks4D

/-!
# Local exponential bounds for the normalized SU(2) Wilson measures

Compare two partition functions before reflecting a selected plaquette
set. The transverse and longitudinal line counts cancel the extensive
one-link logarithm. This leaves a uniform cost per site. Reflect one
plane and parity class at a time and combine the centered estimates.
For a set of p plaquettes the exponential moment of β/48 times their
total deficit is at most exp((8 + 6 log 50)p/6) on sides divisible by
four with 0 ≤ β no larger than the shortest side.

A centered estimate on each output link propagates a common cost per
face under the normalized staple kernels. One integration reduces
the guaranteed exponent by a factor of 132825600. At interval j the
proof allows all depths k ≤ log base 132825600⁴ of j. This depth tends
to infinity. A site is rough if its six deficits sum to at least j⁻¹ᐟ⁴.
We remove configurations with a connected set of j rough sites at
range seven. The remaining configurations have separating shells with
three layers of good neighbors at every center for R ≥ 7j.

The estimates use the mass of the density being tested. Disintegration
over a set of links gives a bound on the marginal weight of exteriors
with large local loss. On the two periodic volumes the restrictions
apply at every visited level, including the original field. They change
the signed log ratio and its first two derivatives at fixed stiffnesses
by summable amounts on the two-loop intervals. The source estimates
also control exponential growth on the support of the insertion.
-/

namespace Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D

noncomputable section

open MeasureTheory Filter Topology
open LatticeGaugeModel4D Klitys ClayYangMillsDefs
open WilsonTimeSymmetries4D ContinuumRungBridge4D
open CentreFluxSwapSplit4D MonopoleFreeOpenCylinder4D WeakCouplingFloor4D
open PlaquetteChessboard4D PlaquetteLargeFieldRate4D
open EvenSideChessboard4D EvenBoxPlaquetteChessboard4D
open PlaquetteArrangementChessboardJointBound4D PlaquetteSetJointLargeFieldBound4D
open PlaquetteClassJointLargeFieldBound4D PlaquetteSetLargeFieldBoundAllClasses4D
open Aperanton.SU2StapledNormalizer4D (chi peak)
open Aperanton.SU2CentredStapleCoercivity4D (peak_ratio)
open CarrierSmallBallRate4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.SignedWilson (loss)
open AxialHaarCancellationInTheSignedWilsonComparison4D

local notation "G" => SU2Group
local notation "μ₀" => probHaar SU2Group

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {t : ℝ}

/-! ## Removing the one-link partition cost -/

private lemma cchi : Continuous chi := continuous_charPlaq G su2FundRep

private lemma at_one : chi 1 = 2 := by
  change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 2
  simp

private lemma max_chi (g : G) : chi g ≤ chi 1 := by
  rw [at_one]
  have h := (abs_le.mp (abs_charPlaq_le_dim G su2FundRep g)).2
  simpa using h

private lemma link_int (t : ℝ) : Integrable (linkWeight t) μ₀ := by
  have hc : Continuous (linkWeight t) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub cchi))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma peak_mono : Monotone peak := by
  intro s t h
  have hn (g : G) : 0 ≤ 2 - chi g := sub_nonneg.mpr (by rw [← at_one]; exact max_chi g)
  have hl : ∀ g, linkWeight t g ≤ linkWeight s g := fun g ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (hn g))
  have hp := integral_mono (link_int _) (link_int _) hl
  rwa [link_integral, link_integral, Real.exp_le_exp, neg_le_neg_iff] at hp

private lemma peak_cap (ht : 0 ≤ t) : peak t ≤ 4 * t := by
  have hl : ∀ g : G, Real.exp (-(4 * t)) ≤ linkWeight t g := by
    intro g
    have hb : |chi g| ≤ 2 := by simpa using abs_charPlaq_le_dim G su2FundRep g
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht])
  have h := integral_mono (integrable_const _) (link_int _) hl
  rwa [integral_const, probReal_univ, one_smul, link_integral, Real.exp_le_exp,
    neg_le_neg_iff] at h

/-- Cost per site independent of the coupling and the lattice size. -/
def siteCost : ℝ := 8 + 6 * Real.log 50

theorem siteCost_pos : 0 < siteCost := by
  unfold siteCost
  have := Real.log_pos (by norm_num : (1 : ℝ) < 50)
  positivity

/-- A comparison at two couplings in the same box. The residual line cost
is bounded using only the number of cuts and the length of a line. -/
theorem half_loss (ht : 0 ≤ t) (hside : t ≤ N 3) :
    loss su2F N t - loss su2F N (t / 2) ≤ Fintype.card (Site4D N) * siteCost := by
  have hu := upper_loss N ht
  rw [card_link4D, ← card_site4D, Nat.cast_mul, Nat.cast_ofNat] at hu
  have hh : 0 ≤ t / 2 := by positivity
  have hd := lower_loss N hh
  have hratio : peak (25 * t) - peak (t / 2) ≤ 3 / 2 * Real.log 50 := by
    have h := peak_ratio hh (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 50)
    rwa [one_mul, show 50 * (t / 2) = 25 * t by ring, Real.log_one, sub_zero] at h
  let V : ℝ := Fintype.card (Site4D N)
  let S : ℝ := (linesOpen N).card
  have hv : 0 ≤ V := Nat.cast_nonneg _
  have hs : 0 ≤ S := Nat.cast_nonneg _
  have hvs : S ≤ V := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hcuts : V * N 3 ≤ S * N 3 + V := by
    unfold V S
    exact_mod_cast open_count N
  have he : (V - S) * peak (t / 2) ≤ 2 * V := by
    calc
      _ ≤ (V - S) * (2 * (N 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [peak_cap hh, hside])
          (sub_nonneg.mpr hvs)
      _ ≤ _ := by linarith only [hcuts]
  unfold siteCost
  linarith! only [hu, hd, he, mul_le_mul_of_nonneg_left hratio hv,
    mul_le_mul_of_nonneg_left (peak_mono (half_le_self ht)) hs]

def deficit (p : Plaquette4D N) (U : Link4D N → G) : ℝ :=
  2 - chi (plaquetteHolonomy4D U p)

section Charges
omit [∀ i, NeZero (N i)]

theorem deficit_nonneg (p : Plaquette4D N) (U : Link4D N → G) : 0 ≤ deficit p U := by
  unfold deficit
  rw [← at_one]
  exact sub_nonneg.mpr (max_chi _)

theorem deficit_cont (p : Plaquette4D N) : Continuous (deficit p) :=
  continuous_const.sub (cchi.comp (continuous_plaquetteHolonomy4D G p))

def charge (P : Finset (Plaquette4D N)) (U : Link4D N → G) : ℝ := ∑ p ∈ P, deficit p U

theorem charge_cont (P : Finset (Plaquette4D N)) : Continuous (charge P) :=
  continuous_finsetSum _ fun p _ ↦ deficit_cont p

theorem charge_nonneg (P : Finset (Plaquette4D N)) (U : Link4D N → G) : 0 ≤ charge P U :=
  Finset.sum_nonneg fun p _ ↦ deficit_nonneg p U

end Charges

private lemma total (U : Link4D N → G) :
    charge Finset.univ U = 2 * Fintype.card (Plaquette4D N) - plaqSum chi U := by
  unfold charge deficit plaqSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Exact change of coupling inside the normalized Wilson measure. -/
theorem exponential_tilt (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t b : ℝ) :
    ymExpect4D G chi t N (fun U ↦ Real.exp (b * charge Finset.univ U)) =
      Real.exp (loss su2F N t - loss su2F N (t - b)) := by
  have he (U : Link4D N → G) :
      wilsonBoltzmann4D chi t U * Real.exp (b * charge Finset.univ U) =
        Real.exp (b * (2 * Fintype.card (Plaquette4D N))) * wilsonBoltzmann4D chi (t - b) U := by
    rw [total, wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hl (x : ℝ) : loss su2F N x =
      x * (2 * Fintype.card (Plaquette4D N)) - Real.log (wilsonPartition4D G chi x N) := by
    unfold loss
    change x * (↑(2 : ℕ) * Fintype.card (Plaquette4D N)) -
      Real.log (wilsonPartition4D G chi x N) = _
    norm_num
  unfold ymExpect4D
  simp_rw [he]
  rw [integral_const_mul, hl, hl]
  rw [show t * (2 * Fintype.card (Plaquette4D N)) - Real.log (wilsonPartition4D G chi t N) -
      ((t - b) * (2 * Fintype.card (Plaquette4D N)) -
        Real.log (wilsonPartition4D G chi (t - b) N)) =
      b * (2 * Fintype.card (Plaquette4D N)) + Real.log (wilsonPartition4D G chi (t - b) N) -
        Real.log (wilsonPartition4D G chi t N) by ring, Real.exp_sub, Real.exp_add,
    Real.exp_log (wilsonPartition4D_pos G cchi _ _),
    Real.exp_log (wilsonPartition4D_pos G cchi _ _)]
  rfl

theorem full_moment (ht : 0 ≤ t) (hside : t ≤ N 3) :
    ymExpect4D G chi t N (fun U ↦ Real.exp (t / 2 * charge Finset.univ U)) ≤
      Real.exp (Fintype.card (Site4D N) * siteCost) := by
  rw [exponential_tilt, show t - t / 2 = t / 2 by ring, Real.exp_le_exp]
  exact half_loss ht hside

/-! ## Reflection on the four-dimensional torus -/

private lemma reflected_moment (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    (ht : 0 ≤ t) (hside : t ≤ N 3) :
    ymExpect4D G chi t N
      (fun U ↦ evenOrbitProd (fun r ↦ Real.exp (t / 2 * (chi 1 - r))) chi n U) ≤
        Real.exp (4 * siteCost) ^ (2 * n 0 * (2 * n 1) * n 2 * n 3) := by
  have hcard : Fintype.card (Site4D N) = 4 * (2 * n 0 * (2 * n 1) * n 2 * n 3) := by
    rw [card_site4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3]
    ring
  refine le_trans (ymExpect4D_mono G cchi t N
    (continuous_evenOrbitProd
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))) cchi n)
    (Real.continuous_exp.comp (continuous_const.mul (charge_cont Finset.univ))) ?_)
    ((full_moment ht hside).trans_eq ?_)
  · intro U
    change _ ≤ Real.exp (t / 2 * charge Finset.univ U)
    rw [evenOrbitProd_exp_eq, Real.exp_le_exp, total, mul_sub]
    have h := evenOrbitDeficit_le n hN max_chi (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)) le_rfl U
    rwa [at_one] at h
  · rw [hcard, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring

private lemma reflected_set (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ} (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃')
    (ht : 0 ≤ t) (hside : t ≤ N 3)
    (S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))) :
    ymExpect4D G chi t N (fun U ↦ ∏ i ∈ S,
        Real.exp (t / 2 * (chi 1 - orbitPlaqVal chi n U i.1 i.2.1 i.2.2.1 i.2.2.2))) ≤
      Real.exp (4 * siteCost) ^ S.card := by
  have ho := reflected_moment n hN ht hside
  refine ymExpect4D_orbit_set_joint_le n hN h2 h3 cchi (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) t (h := fun r ↦ Real.exp (t / 2 * (chi 1 - r)))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    (fun r ↦ (Real.exp_pos _).le) (Real.exp_pos (4 * siteCost)) ?_ S
  simp_rw [orbitProd_eq_evenOrbitProd n (fun r ↦ Real.exp (t / 2 * (chi 1 - r))) chi]
  simp only [Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul, hN 0, hN 1]
  exact ho

-- Use the same odd-coordinate encoding as the plane-class theorem, now
-- with the half-coupling estimate in place of a small-ball floor.
private lemma shifted_set {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (m : Fin 4 → ℕ) (hM : ∀ μ, M μ = 2 * m μ) [NeZero (m 2)] [NeZero (m 3)] {m₂' m₃' : ℕ}
    (h2 : m 2 = 2 * m₂') (h3 : m 3 = 2 * m₃') (ht : 0 ≤ t) (hside : t ≤ M 3)
    {e₂ e₃ : ℕ} (he₂ : e₂ < 2) (he₃ : e₃ < 2)
    (Z : Finset (Site4D M)) (hZ : ∀ z ∈ Z, (z 2).val % 2 = e₂ ∧ (z 3).val % 2 = e₃) :
    ymExpect4D G chi t M (fun U ↦ ∏ z ∈ Z,
        Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U z))) ≤
      Real.exp (4 * siteCost) ^ Z.card := by
  classical
  have hm2 : 2 ≤ m 2 := by
    have := NeZero.pos (m 2)
    omega
  have hm3 : 2 ≤ m 3 := by
    have := NeZero.pos (m 3)
    omega
  obtain ⟨v, hv⟩ : ∃ v : Site4D M, v = mkSite4D (N := M) 0 0
      ((1 + e₂ : ℕ) : ZMod (M 2)) ((1 + e₃ : ℕ) : ZMod (M 3)) := ⟨_, rfl⟩
  have hv2 : ∀ z : Site4D M, (z + v) 2 = z 2 + ((1 + e₂ : ℕ) : ZMod (M 2)) := fun z ↦ by
    rw [hv]
    rfl
  have hv3 : ∀ z : Site4D M, (z + v) 3 = z 3 + ((1 + e₃ : ℕ) : ZMod (M 3)) := fun z ↦ by
    rw [hv]
    rfl
  have hodd : ∀ z ∈ Z, ((z + v) 2).val % 2 = 1 ∧ ((z + v) 3).val % 2 = 1 := fun z hz ↦ by
    rw [hv2 z, hv3 z]
    exact ⟨val_add_parity (hM 2) hm2 (z 2) he₂ (hZ z hz).1,
      val_add_parity (hM 3) hm3 (z 3) he₃ (hZ z hz).2⟩
  -- the shift
  have hshift : ymExpect4D G chi t M (fun U ↦ ∏ z ∈ Z,
      Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U z))) =
      ymExpect4D G chi t M (fun U ↦ ∏ z ∈ Z,
        Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U (z + v)))) := by
    have h := Aperanton.Peristrophe.ymExpect4D_shiftConfig chi t v
      (fun U : Link4D M → G ↦ ∏ z ∈ Z, Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U (z + v))))
    simp only [plaqVal_shiftConfig] at h
    exact h
  -- the index of a shifted site in the orbit
  obtain ⟨idx, hidx⟩ : ∃ idx : Site4D M → ZMod (M 0) × ZMod (M 1) × ZMod (m 2) × ZMod (m 3),
      idx = fun z ↦ ((z + v) 0, (z + v) 1, ((((z + v) 2).val / 2 : ℕ) : ZMod (m 2)),
        ((((z + v) 3).val / 2 : ℕ) : ZMod (m 3))) := ⟨_, rfl⟩
  have hpv : ∀ z ∈ Z, ∀ U : Link4D M → G,
      orbitPlaqVal chi m U (idx z).1 (idx z).2.1 (idx z).2.2.1 (idx z).2.2.2 =
        plaqVal chi 0 1 lt01 U (z + v) := by
    intro z hz U
    obtain ⟨h2o, h3o⟩ := hodd z hz
    rw [hidx]
    change plaqVal chi 0 1 lt01 U (mkSite4D (N := M) ((z + v) 0) ((z + v) 1)
      ((2 * ((((z + v) 2).val / 2 : ℕ) : ZMod (m 2)).val + 1 : ℕ) : ZMod (M 2))
      ((2 * ((((z + v) 3).val / 2 : ℕ) : ZMod (m 3)).val + 1 : ℕ) : ZMod (M 3))) =
        plaqVal chi 0 1 lt01 U (z + v)
    rw [odd_val_eq_oddPos (hM 2) ((z + v) 2) h2o, odd_val_eq_oddPos (hM 3) ((z + v) 3) h3o]
    congr 1
    ext ν
    fin_cases ν <;> rfl
  have hinj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, idx z₁ = idx z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ h
    rw [hidx] at h
    have h0 : (z₁ + v) 0 = (z₂ + v) 0 := congrArg (fun p ↦ p.1) h
    have h1 : (z₁ + v) 1 = (z₂ + v) 1 := congrArg (fun p ↦ p.2.1) h
    have h2c : ((((z₁ + v) 2).val / 2 : ℕ) : ZMod (m 2)) =
        ((((z₂ + v) 2).val / 2 : ℕ) : ZMod (m 2)) := congrArg (fun p ↦ p.2.2.1) h
    have h3c : ((((z₁ + v) 3).val / 2 : ℕ) : ZMod (m 3)) =
        ((((z₂ + v) 3).val / 2 : ℕ) : ZMod (m 3)) := congrArg (fun p ↦ p.2.2.2) h
    have e2 : (z₁ + v) 2 = (z₂ + v) 2 :=
      calc (z₁ + v) 2
          = ((2 * ((((z₁ + v) 2).val / 2 : ℕ) : ZMod (m 2)).val + 1 : ℕ) : ZMod (M 2)) :=
            (odd_val_eq_oddPos (hM 2) ((z₁ + v) 2) (hodd z₁ hz₁).1).symm
        _ = ((2 * ((((z₂ + v) 2).val / 2 : ℕ) : ZMod (m 2)).val + 1 : ℕ) : ZMod (M 2)) := by
            rw [h2c]
        _ = (z₂ + v) 2 := odd_val_eq_oddPos (hM 2) ((z₂ + v) 2) (hodd z₂ hz₂).1
    have e3 : (z₁ + v) 3 = (z₂ + v) 3 :=
      calc (z₁ + v) 3
          = ((2 * ((((z₁ + v) 3).val / 2 : ℕ) : ZMod (m 3)).val + 1 : ℕ) : ZMod (M 3)) :=
            (odd_val_eq_oddPos (hM 3) ((z₁ + v) 3) (hodd z₁ hz₁).2).symm
        _ = ((2 * ((((z₂ + v) 3).val / 2 : ℕ) : ZMod (m 3)).val + 1 : ℕ) : ZMod (M 3)) := by
            rw [h3c]
        _ = (z₂ + v) 3 := odd_val_eq_oddPos (hM 3) ((z₂ + v) 3) (hodd z₂ hz₂).2
    have hsum : z₁ + v = z₂ + v := by
      ext ν
      fin_cases ν
      · exact h0
      · exact h1
      · exact e2
      · exact e3
    exact add_right_cancel hsum
  have hfun : (fun U : Link4D M → G ↦ ∏ z ∈ Z,
      Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U (z + v)))) = fun U ↦
      ∏ i ∈ Z.image idx,
        Real.exp (t / 2 * (chi 1 - orbitPlaqVal chi m U i.1 i.2.1 i.2.2.1 i.2.2.2)) :=
    funext fun U ↦ by
      rw [Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun z hz ↦ by rw [hpv z hz U]
  have hcard : (Z.image idx).card = Z.card := Finset.card_image_of_injOn hinj
  rw [hshift, hfun, ← hcard]
  exact reflected_set m hM h2 h3 ht hside (Z.image idx)

/-- In one plane and transverse parity class the full half-coupling
exponent is available on every subset, with cost per plaquette. -/
theorem plane_moment (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ) (ht : 0 ≤ t) (hside : ∀ i, t ≤ N i)
    {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) {e₂ e₃ : ℕ} (he₂ : e₂ < 2)
    (he₃ : e₃ < 2) (Y : Finset (Site4D N))
    (hY : ∀ y ∈ Y, (y (σ 2)).val % 2 = e₂ ∧ (y (σ 3)).val % 2 = e₃) :
    ymExpect4D G chi t N (fun U ↦ ∏ y ∈ Y,
        Real.exp (t / 2 * (chi 1 - plaqVal chi a b hab U y))) ≤
      Real.exp (4 * siteCost) ^ Y.card := by
  have hs_inv : ∀ g, chi g⁻¹ = chi g := charPlaq_inv G su2FundRep
  classical
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have hpt : ∀ (U : Link4D (N ∘ σ) → G) (y : Site4D N),
      plaqVal chi a b hab (permLinkConfig G σ U) y =
        plaqVal chi 0 1 lt01 U (permSitePull σ y) :=
    fun U y ↦ plaqVal_perm_rev hs_inv σ U y hab lt01 hσ1 hσ0
  rw [← ymExpect4D_perm_axes G hs_inv t N σ]
  simp only [hpt]
  have himg : (fun U : Link4D (N ∘ σ) → G ↦ ∏ y ∈ Y,
      Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U (permSitePull σ y)))) = fun U ↦
      ∏ z ∈ Y.image (permSitePull σ), Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U z)) :=
    funext fun U ↦
      (Finset.prod_image (f := fun z ↦ Real.exp (t / 2 * (chi 1 - plaqVal chi 0 1 lt01 U z)))
        fun x _ y _ h ↦ (permSitePull (N := N) σ).injective h).symm
  rw [himg, ← Finset.card_image_of_injective Y (permSitePull (N := N) σ).injective]
  have hi2 : NeZero ((n ∘ σ) 2) := inferInstanceAs (NeZero (n (σ 2)))
  have hi3 : NeZero ((n ∘ σ) 3) := inferInstanceAs (NeZero (n (σ 3)))
  exact shifted_set (M := N ∘ σ) (n ∘ σ)
    (fun μ ↦ hN (σ μ)) (hn' (σ 2)) (hn' (σ 3)) ht (hside (σ 3))
    he₂ he₃ (Y.image (permSitePull σ)) fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hY y hy

abbrev FaceClass := {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 2 × Fin 2

private lemma class_moment (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ) (ht : 0 ≤ t) (hside : ∀ i, t ≤ N i)
    (P : Finset (Plaquette4D N)) (c : FaceClass) :
    let Q := P.filter fun p ↦ plaqClass p = c
    ymExpect4D G chi t N (fun U ↦ Real.exp (t / 2 * charge Q U)) ≤
      Real.exp (4 * siteCost) ^ Q.card := by
  classical
  obtain ⟨cpq, c2, c3⟩ := c
  have hmem : ∀ p ∈ P.filter (fun p ↦ plaqClass p = (cpq, c2, c3)),
      p ∈ P ∧ p.2 = cpq ∧ (p.1 (planePerm cpq 2)).val % 2 = c2.val ∧
        (p.1 (planePerm cpq 3)).val % 2 = c3.val := by
    intro p hp
    obtain ⟨hpP, hcl⟩ := Finset.mem_filter.mp hp
    obtain ⟨y, pq⟩ := p
    have h1 : pq = cpq := congrArg Prod.fst hcl
    subst h1
    exact ⟨hpP, rfl, congrArg (fun t ↦ t.2.1.val) hcl, congrArg (fun t ↦ t.2.2.val) hcl⟩
  have hinj : ∀ p₁ ∈ P.filter (fun p ↦ plaqClass p = (cpq, c2, c3)),
      ∀ p₂ ∈ P.filter (fun p ↦ plaqClass p = (cpq, c2, c3)), p₁.1 = p₂.1 → p₁ = p₂ :=
    fun p₁ h₁ p₂ h₂ h ↦ Prod.ext h ((hmem p₁ h₁).2.1.trans (hmem p₂ h₂).2.1.symm)
  let Q := P.filter fun p ↦ plaqClass p = (cpq, c2, c3)
  let Y := Q.image Prod.fst
  have hy : ∀ y ∈ Y, (y (planePerm cpq 2)).val % 2 = c2.val ∧
      (y (planePerm cpq 3)).val % 2 = c3.val := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (hmem p hp).2.2
  have h := plane_moment n hN n' hn' ht hside cpq.2 (planePerm cpq)
    (planePerm_spec cpq).1 (planePerm_spec cpq).2 c2.isLt c3.isLt Y hy
  have eq : (fun U : Link4D N → G ↦ Real.exp (t / 2 * charge Q U)) = fun U ↦
      ∏ y ∈ Y, Real.exp (t / 2 * (chi 1 - plaqVal chi cpq.1.1 cpq.1.2 cpq.2 U y)) := by
    funext U
    unfold charge Y
    rw [Finset.prod_image hinj, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hm := (hmem p hp).2.1
    rw [at_one, ← hm]
    rfl
  change ymExpect4D G chi t N (fun U ↦ Real.exp (t / 2 * charge Q U)) ≤ _ ^ Q.card
  rw [eq, ← show Y.card = Q.card from Finset.card_image_of_injOn hinj]
  exact h

private lemma center_moment (P : Finset (Plaquette4D N)) (a b : ℝ) :
    ymExpect4D G chi t N (fun U ↦ Real.exp (a * charge P U - P.card * b)) ≤ 1 ↔
      ymExpect4D G chi t N (fun U ↦ Real.exp (a * charge P U)) ≤ Real.exp b ^ P.card := by
  have he : (fun U : Link4D N → G ↦ Real.exp (a * charge P U - P.card * b)) =
      fun U ↦ (Real.exp b ^ P.card)⁻¹ * Real.exp (a * charge P U) := by
    funext U
    rw [Real.exp_sub, Real.exp_nat_mul, div_eq_inv_mul]
  rw [he, ymExpect4D_const_mul, inv_mul_le_iff₀ (pow_pos (Real.exp_pos _) _), mul_one]

/-- A joint exponential bound on any set of distinct plaquettes. Center
each class before Jensen, charging a face only once, even when the classes
have different sizes. -/
theorem joint_moment (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ) (ht : 0 ≤ t) (hside : ∀ i, t ≤ N i)
    (P : Finset (Plaquette4D N)) :
    ymExpect4D G chi t N (fun U ↦ Real.exp (t / 48 * charge P U)) ≤
      Real.exp (siteCost / 6) ^ P.card := by
  classical
  let Q (i : FaceClass) := P.filter fun p ↦ plaqClass p = i
  let f := fun (p : Plaquette4D N) (U : Link4D N → G) ↦ t / 2 * deficit p U - 4 * siteCost
  let z := fun (i : FaceClass) (U : Link4D N → G) ↦ ∑ p ∈ Q i, f p U
  have hc (i : FaceClass) : Continuous (fun U ↦ Real.exp (z i U)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ (fun p _ ↦
      (continuous_const.mul (deficit_cont p)).sub continuous_const))
  have he (i : FaceClass) :
      ymExpect4D G chi t N (fun U ↦ Real.exp (z i U)) ≤ 1 := by
    have hi := (center_moment (t := t) (Q i) (t / 2) (4 * siteCost)).mpr
      (class_moment n hN n' hn' ht hside P i)
    simpa only [z, f, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, charge] using hi
  have hh (U : Link4D N → G) :
      Real.exp (t / 48 * charge P U - P.card * (siteCost / 6)) ≤
        1 / 24 * ∑ i, Real.exp (z i U) := by
    have hsum : t / 48 * charge P U - P.card * (siteCost / 6) =
        ∑ i, (1 / 24 : ℝ) * z i U := by
      rw [← Finset.mul_sum]
      unfold z Q
      rw [Finset.sum_fiberwise P plaqClass (fun p ↦ f p U)]
      unfold f charge
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, Finset.mul_sum]
    have hj := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : FaceClass ↦ (1 / 24 : ℝ)) (p := fun i ↦ z i U)
      (fun _ _ ↦ by norm_num)
      (by rw [Finset.sum_const, Finset.card_univ, card_plaqClass]; norm_num)
      (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul] using hj
  apply (center_moment P _ _).mp
  refine (ymExpect4D_mono G cchi t N
    (Real.continuous_exp.comp ((continuous_const.mul (charge_cont P)).sub continuous_const))
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hc i)) hh).trans ?_
  change ymExpect4D G chi t N (fun U ↦ 1 / 24 * ∑ i, Real.exp (z i U)) ≤ 1
  rw [ymExpect4D_const_mul, Peristrophe.ymExpect4D_sum cchi t Finset.univ
    (fun i U ↦ Real.exp (z i U)) (fun i _ ↦ hc i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ he i)
    (show (0 : ℝ) ≤ 1 / 24 by norm_num)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_plaqClass, nsmul_eq_mul]
  norm_num

/-! ## Costs of an arbitrary family at the next blocking -/

open KoteckyPreissSymanzikDress4D CovariantStapledBlockGauge4D CovariantSoftBlockStep4D
open CompactSimpleGaugeData4D SimpleLieMatrixReduction4D
open StapledLinkKernelPathDeficitTwoSided4D BadCellSetPeierlsBoundAtReferencePatch4D
open CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open UniformExponentialMomentForTheActualStapledWilsonLink4D
open LocalCellPolymerPartitionAndVolumeFreeNonChart4D UVMultiscalePolymerDescent4D

variable {M : Fin 4 → ℕ} [∀ i, NeZero (M i)]

/-- The three possible initial vertices of the four boundary links. -/
def starts (P : Finset (Plaquette4D M)) : Finset (Site4D M) :=
  P.image Prod.fst ∪ P.image (fun p ↦ shiftSite4D p.1 p.2.1.1) ∪
    P.image (fun p ↦ shiftSite4D p.1 p.2.1.2)

omit [∀ i, NeZero (M i)] in
theorem starts_card (P : Finset (Plaquette4D M)) : (starts P).card ≤ 3 * P.card := by
  unfold starts
  refine (Finset.card_union_le _ _).trans ?_
  rw [show 3 * P.card = P.card + P.card + P.card by omega]
  exact Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le

/-- Fine faces charged to a specified set of coarse sites. -/
def inside (N : Fin 4 → ℕ) (B : Finset (Site4D M)) : Finset (Plaquette4D N) :=
  B.biUnion fun x ↦ cellPlaqFinset (Nf := N) x

theorem inside_card (N : Fin 4 → ℕ) (B : Finset (Site4D M)) :
    (inside N B).card ≤ B.card * 96 := by
  unfold inside
  refine Finset.card_biUnion_le.trans ?_
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum
    (s := B) (fun x _ ↦ card_cellPlaqFinset_le_96 (Nf := N) x)

theorem inside_charge (h : ∀ i, N i = 2 * M i) (B : Finset (Site4D M))
    (U : Link4D N → G) :
    charge (inside N B) U = ∑ x ∈ B, charge (cellPlaqFinset x) U := by
  classical
  unfold inside charge
  apply Finset.sum_biUnion
  intro x _ y _ hxy
  exact Finset.disjoint_left.mpr fun q hq hq' ↦ hxy
    ((fineBlock4D_of_mem_cellPlaqFinset h hq).symm.trans
      (fineBlock4D_of_mem_cellPlaqFinset h hq'))

def wire (U : Link4D N → G) (ℓ : Link4D M) (v : G) : ℝ :=
  pairDeficit su2FundRep (longTwoStep U (dblSite4D ℓ.1) ℓ.2) v

section Wires
omit [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]

theorem wire_cont (U : Link4D N → G) (ℓ : Link4D M) : Continuous (wire U ℓ) :=
  continuous_const.sub (cchi.comp (continuous_const.mul continuous_id))

theorem wire_nonneg (U : Link4D N → G) (ℓ : Link4D M) (v : G) : 0 ≤ wire U ℓ v :=
  pairDeficit_nonneg _ _ _

end Wires

private def faceSum (f : Link4D M → ℝ) (p : Plaquette4D M) :=
  f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
    f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2)

private lemma incidence (f : Link4D M → ℝ) :
    ∑ p, faceSum f p = 6 * ∑ e, f e := by
  have hs (i k : Fin 4) : (∑ x : Site4D M, f (shiftSite4D x i, k)) = ∑ y, f (y, k) :=
    Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
      (SoftBlockOfRungsContractsThePinnedBlock4D.shiftSite4D_left_injective
        (N := M) i))) (fun y ↦ f (y, k))
  unfold faceSum
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    ClaySpecCellReflection4D.sum_planes, Fin.sum_univ_four]
  simp only [Finset.sum_add_distrib, hs]
  ring

omit [∀ i, NeZero (N i)] in
private lemma one_face (h : ∀ i, N i = 2 * M i) (U : Link4D N → G) (V : Link4D M → G)
    (p : Plaquette4D M) :
    deficit p V ≤ 64 * charge (cellPlaqFinset p.1) U + 24 * faceSum (fun ℓ ↦ wire U ℓ (V ℓ)) p := by
  let w := fun ℓ ↦ wire U ℓ (V ℓ)
  have hw (ℓ) : 0 ≤ w ℓ := wire_nonneg _ _ _
  have hq (q : Plaquette4D N) (hq : q ∈ cellPlaqFinset p.1) :
      (↑(2 : ℕ) : ℝ) - charPlaq G su2FundRep (plaquetteHolonomy4D U q) ≤
        charge (cellPlaqFinset p.1) U := by
    have hh := Finset.single_le_sum (f := fun s ↦ deficit s U)
      (fun s _ ↦ deficit_nonneg s U) hq
    norm_num only [Nat.cast_ofNat]
    exact hh
  have hs := coarsePlaquette_deficit_le_of_cell su2FundRep h
    (U := U) (V := V) (δ_w := faceSum w p) p hq
  have h1 := hw (p.1, p.2.1.1)
  have h2 := hw (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  have h3 := hw (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  have h4 := hw (p.1, p.2.1.2)
  norm_num only [Nat.cast_ofNat] at hs
  refine hs ?_ ?_ ?_ ?_ <;> unfold faceSum
  · change w (p.1, p.2.1.1) ≤ _
    linarith only [h2, h3, h4]
  · change w (shiftSite4D p.1 p.2.1.1, p.2.1.2) ≤ _
    linarith only [h1, h3, h4]
  · change w (shiftSite4D p.1 p.2.1.2, p.2.1.1) ≤ _
    linarith only [h1, h2, h4]
  · change w (p.1, p.2.1.2) ≤ _
    linarith only [h1, h2, h3]

private lemma restrict_sum {I : Type} [Fintype I] (s : Finset I) [DecidablePred (· ∈ s)]
    (f : I → ℝ) : (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_filter]
  simp

private lemma localized_sites (P : Finset (Plaquette4D M)) (f : Site4D M → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ p ∈ P, f p.1 ≤ 6 * ∑ x ∈ starts P, f x := by
  classical
  let g (x : Site4D M) := if x ∈ starts P then f x else 0
  have h : ∀ p ∈ P, f p.1 = g p.1 := by
    intro p hp
    have hu : p.1 ∈ starts P :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    exact (ite_eq_left hu).symm
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
    (fun p _ _ ↦ show 0 ≤ g p.1 from by unfold g; split <;> simp [hf])).trans_eq ?_
  rw [Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D,
    nsmul_eq_mul, show (∑ x, g x) = ∑ x ∈ starts P, f x from restrict_sum (starts P) f]
  norm_num

def outgoing (B : Finset (Site4D M)) : Finset (Link4D M) := B ×ˢ Finset.univ

omit [∀ i, NeZero (M i)] in
theorem outgoing_card (B : Finset (Site4D M)) : (outgoing B).card = B.card * 4 := by
  simp [outgoing]

private lemma localized_links (P : Finset (Plaquette4D M)) (f : Link4D M → ℝ)
    (hf : ∀ ℓ, 0 ≤ f ℓ) :
    ∑ p ∈ P, faceSum f p ≤ 6 * ∑ ℓ ∈ outgoing (starts P), f ℓ := by
  classical
  let L := outgoing (starts P)
  let g (ℓ : Link4D M) := if ℓ ∈ L then f ℓ else 0
  have hp (ℓ) : 0 ≤ g ℓ := by unfold g; split <;> simp [hf]
  have he (x : Site4D M) (hx : x ∈ starts P) (k) : g (x, k) = f (x, k) :=
    ite_eq_left (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
  have h : ∀ p ∈ P, faceSum f p = faceSum g p := by
    intro p hq
    have h₀ : p.1 ∈ starts P := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq))
    have h₁ : shiftSite4D p.1 p.2.1.1 ∈ starts P := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have h₂ : shiftSite4D p.1 p.2.1.2 ∈ starts P :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
    unfold faceSum
    rw [he _ h₀, he _ h₁, he _ h₂, he _ h₀]
  rw [Finset.sum_congr rfl h]
  have hn (p : Plaquette4D M) : 0 ≤ faceSum g p :=
    add_nonneg (add_nonneg (add_nonneg (hp _) (hp _)) (hp _)) (hp _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
    (fun p _ _ ↦ hn p)).trans_eq ?_
  rw [incidence, show (∑ ℓ, g ℓ) = ∑ ℓ ∈ L, f ℓ from restrict_sum L f]

/-- Overlaps cost only the four-dimensional incidence multiplicities.
No global good-field condition enters this estimate. -/
theorem charged_faces (h : ∀ i, N i = 2 * M i)
    (U : Link4D N → G) (V : Link4D M → G) (P : Finset (Plaquette4D M)) :
    charge P V ≤ 384 * charge (inside N (starts P)) U +
      144 * ∑ ℓ ∈ outgoing (starts P), wire U ℓ (V ℓ) := by
  have h₀ := Finset.sum_le_sum (s := P) fun p _ ↦ one_face h U V p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₀
  have h₁ := localized_sites P (fun x ↦ charge (cellPlaqFinset x) U)
    fun _ ↦ charge_nonneg _ _
  have h₂ := localized_links P (fun ℓ ↦ wire U ℓ (V ℓ)) fun _ ↦ wire_nonneg _ _ _
  rw [inside_charge h]
  exact h₀.trans (by linarith only [h₁, h₂])

/-- Subtract the deterministic fine-cell allowance from each outgoing error. -/
def excess (U : Link4D N → G) (ℓ : Link4D M) (v : G) : ℝ :=
  wire U ℓ v - 768 * charge (cellPlaqFinset ℓ.1) U

omit [∀ i, NeZero (N i)] in
theorem excess_cont (U : Link4D N → G) (ℓ : Link4D M) : Continuous (excess U ℓ) :=
  (wire_cont U ℓ).sub continuous_const

theorem family_charge (h : ∀ i, N i = 2 * M i)
    (U : Link4D N → G) (V : Link4D M → G) (P : Finset (Plaquette4D M)) :
    charge P V ≤ 442752 * charge (inside N (starts P)) U +
      144 * ∑ ℓ ∈ outgoing (starts P), excess U ℓ (V ℓ) := by
  have he : (∑ ℓ ∈ outgoing (starts P), charge (cellPlaqFinset ℓ.1) U) =
      4 * charge (inside N (starts P)) U := by
    rw [inside_charge h, outgoing, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  unfold excess
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he]
  linarith only [charged_faces h U V P]

/-! ## Conditional exponential moments at arbitrary sharpness -/

/-- Use a common constant for the free link cost and the bare cost. -/
def linkCost : ℝ := Classical.choose (corner_link_exp su2F)

def price : ℝ := max (Real.exp (siteCost / 6)) (1 + linkCost)

theorem linkCost_one : 1 ≤ linkCost := (Classical.choose_spec (corner_link_exp su2F)).1

theorem price_one : 1 ≤ price :=
  (Real.one_le_exp_iff.mpr (div_nonneg siteCost_pos.le (by norm_num : (0 : ℝ) ≤ 6))).trans
    (le_max_left _ _)

variable {a b : ℝ}

omit [∀ i, NeZero (N i)] in
private lemma at_quarter (h : ∀ i, N i = 2 * M i)
    (ha : 0 ≤ a) (U : Link4D N → G) (ℓ : Link4D M) :
    (∫ v, Real.exp (a / 4 * excess U ℓ v) * stapledLinkKer G chi a U ℓ v ∂μ₀) ≤ linkCost := by
  let d₀ := charge (cellPlaqFinset ℓ.1) U
  have hd (q) (hq : q ∈ cellPlaqFinset (Nf := N) ℓ.1) :
      (↑(2 : ℕ) : ℝ) - su2F.wilsonPlaq (plaquetteHolonomy4D U q) ≤ d₀ := by
    norm_num only [Nat.cast_ofNat]
    exact Finset.single_le_sum (f := fun p ↦ deficit p U) (fun p _ ↦ deficit_nonneg p U) hq
  have hi := (Classical.choose_spec (corner_link_exp su2F)).2 h ha
    (show 0 ≤ d₀ from charge_nonneg _ _) U ℓ hd
  have he (v : G) :
      Real.exp (a / 4 * excess U ℓ v) * stapledLinkKer G chi a U ℓ v =
        (stapledLinkKer G chi a U ℓ v * Real.exp (a / 4 * wire U ℓ v)) /
          Real.exp (192 * a * d₀) := by
    change Real.exp (a / 4 * (wire U ℓ v - 768 * d₀)) * _ = _
    rw [show a / 4 * (wire U ℓ v - 768 * d₀) = a / 4 * wire U ℓ v - 192 * a * d₀ by ring,
      Real.exp_sub]
    ring
  simp_rw [he]
  rw [integral_div, div_le_iff₀ (Real.exp_pos _)]
  exact hi

omit [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] in
private lemma wire_density_cont (a : ℝ) (U : Link4D N → G) (ℓ : Link4D M) :
    Continuous (stapledLinkKer G chi a U ℓ) :=
  (Real.continuous_exp.comp
    (FreeLinkComparisonForTheExactStapledWilsonNormalizer4D.action_continuous su2F a U ℓ)
    ).div_const _

omit [∀ i, NeZero (N i)] in
theorem wire_moment (h : ∀ i, N i = 2 * M i) (hb : 0 ≤ b) (hba : b ≤ a / 4)
    (U : Link4D N → G) (ℓ : Link4D M) :
    (∫ v, Real.exp (b * excess U ℓ v) * stapledLinkKer G chi a U ℓ v ∂μ₀) ≤ price := by
  let k := stapledLinkKer G chi a U ℓ
  let f (r : ℝ) (v : G) := Real.exp (r * excess U ℓ v) * k v
  have hc : Continuous k := wire_density_cont _ _ _
  have hi (r) : Integrable (f r) μ₀ :=
    ((Real.continuous_exp.comp (continuous_const.mul (excess_cont U ℓ))).mul hc
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := μ₀)
  have hm (v : G) : f b v ≤ k v + f (a / 4) v := by
    have hp : 0 ≤ k v := (stapledLinkKer_pos G cchi a U ℓ v).le
    unfold f
    rcases le_total 0 (excess U ℓ v) with hv | hv
    · exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hba hv)) hp).trans
        (le_add_of_nonneg_left hp)
    · exact (mul_le_of_le_one_left hp
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb hv))).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hp))
  refine (integral_mono (hi b) (hk.add (hi (a / 4))) hm).trans ?_
  change (∫ v, k v + f (a / 4) v ∂μ₀) ≤ price
  rw [integral_add hk (hi (a / 4)), show ∫ v, k v ∂μ₀ = 1 from
    integral_stapledLinkKer G cchi a U ℓ]
  exact (add_le_add_right (at_quarter h (by linarith : 0 ≤ a) U ℓ) 1).trans (le_max_right _ _)

omit [∀ i, NeZero (N i)] in
theorem wires_moment (h : ∀ i, N i = 2 * M i) (hb : 0 ≤ b) (hba : b ≤ a / 4)
    (U : Link4D N → G) (L : Finset (Link4D M)) :
    (∫ V, Real.exp (b * ∑ ℓ ∈ L, excess U ℓ (V ℓ)) * stapledBlockKer G chi a U V
      ∂linkHaar4D G M) ≤ price ^ L.card := by
  let φ := fun ℓ : Link4D M ↦ fun v ↦ Real.exp (b * excess U ℓ v)
  have hc (ℓ) (_ : ℓ ∈ L) : Continuous (φ ℓ) :=
    Real.continuous_exp.comp (continuous_const.mul (excess_cont U ℓ))
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_finset_link_prod_stapledBlockKer G cchi a U L φ hc]
  refine le_trans ?_ (Finset.prod_const (s := L) price).le
  refine Finset.prod_le_prod₀ ?_ (fun ℓ _ ↦ wire_moment h hb hba U ℓ)
  exact fun ℓ _ ↦ integral_nonneg fun v ↦
    mul_nonneg (Real.exp_pos _).le (stapledLinkKer_pos G cchi a U ℓ v).le

/-- Integration over one retained field, with no cut on its links. -/
def back (a : ℝ) (f : (Link4D M → G) → ℝ) (U : Link4D N → G) :=
  ∫ V, f V * stapledBlockKer G chi a U V ∂linkHaar4D G M

theorem back_cont (a : ℝ) {f : (Link4D M → G) → ℝ} (hf : Continuous f) :
    Continuous (back (N := N) a f) :=
  continuous_integral_compact (linkHaar4D G M) _
    ((hf.comp continuous_snd).mul (continuous_stapledBlockKer G cchi a))

/-- The conditional price of a whole collection depends on three cells
per selected face and four link integrations per cell. -/
theorem conditional_charge (h : ∀ i, N i = 2 * M i) (hb : 0 ≤ b) (ha : 576 * b ≤ a)
    (U : Link4D N → G) (P : Finset (Plaquette4D M)) :
    back a (fun V ↦ Real.exp (b * charge P V)) U ≤
      Real.exp (442752 * b * charge (inside N (starts P)) U) *
        price ^ (outgoing (starts P)).card := by
  let L := outgoing (starts P)
  let X := fun V : Link4D M → G ↦ ∑ ℓ ∈ L, excess U ℓ (V ℓ)
  let c := 442752 * b * charge (inside N (starts P)) U
  let K := stapledBlockKer G (Nc := M) chi a U
  have hx : Continuous X := continuous_finsetSum _ fun ℓ _ ↦
    (excess_cont U ℓ).comp (continuous_apply ℓ)
  have hk : Continuous K := (continuous_stapledBlockKer G cchi a).comp
    (continuous_const.prodMk continuous_id)
  have h₁ : Continuous fun V ↦ Real.exp (b * charge P V) * K V :=
    (Real.continuous_exp.comp (continuous_const.mul (charge_cont P))).mul hk
  have h₂ : Continuous fun V ↦ Real.exp c * (Real.exp (144 * b * X V) * K V) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul hx)).mul hk)
  have he (V : Link4D M → G) : Real.exp (b * charge P V) * K V ≤
      Real.exp c * (Real.exp (144 * b * X V) * K V) := by
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (stapledBlockKer_pos G cchi _ _ _).le
    unfold c X L
    linarith only [mul_le_mul_of_nonneg_left (family_charge h U V P) hb]
  unfold back
  refine (integral_mono (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) he).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (wires_moment h (by positivity : 0 ≤ 144 * b)
    (by linarith : 144 * b ≤ a / 4) U L) (Real.exp_pos _).le

/-! ## Iteration on the actual interacting density -/

def mass (W : (Link4D N → G) → ℝ) : ℝ := ∫ U, W U ∂linkHaar4D G N

/-- The same per-plaquette bound for every tested subset, relative to
the integral of the weight itself. -/
structure Controlled (W : (Link4D N → G) → ℝ) (b : ℝ) : Prop where
  cont : Continuous W
  pos : ∀ U, 0 < W U
  moment : ∀ P : Finset (Plaquette4D N),
    (∫ U, W U * Real.exp (b * charge P U) ∂linkHaar4D G N) ≤ price ^ P.card * mass W

theorem bare_control (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ) (ht : 0 ≤ t) (hside : ∀ i, t ≤ N i)
    {b : ℝ} (hb : b ≤ t / 48) :
    Controlled (N := N) (wilsonBoltzmann4D chi t) b := by
  refine ⟨continuous_wilsonBoltzmann4D G cchi t, fun _ ↦ Real.exp_pos _, fun P ↦ ?_⟩
  apply (div_le_iff₀ (wilsonPartition4D_pos G cchi t N)).mp
  change ymExpect4D G chi t N (fun U ↦ Real.exp (b * charge P U)) ≤ price ^ P.card
  have h₀ (r : ℝ) : Continuous fun U ↦ Real.exp (r * charge P U) :=
    Real.continuous_exp.comp (continuous_const.mul (charge_cont P))
  have hm := ymExpect4D_mono G cchi t N (h₀ b) (h₀ (t / 48)) fun U ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (charge_nonneg _ U))
  exact (hm.trans (joint_moment n hN n' hn' ht hside P)).trans
    (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) _)

theorem integrate_step {W : (Link4D N → G) → ℝ} (hw : Continuous W)
    (a : ℝ) {f : (Link4D M → G) → ℝ} (hf : Continuous f) :
    (∫ V, stepStapledWeight G chi a W V * f V ∂linkHaar4D G M) =
      ∫ U, W U * back a f U ∂linkHaar4D G N := by
  let K := stapledBlockKer G (Nf := N) (Nc := M) chi a
  have hi : Integrable (fun p : (Link4D M → G) × (Link4D N → G) ↦ K p.2 p.1 * W p.2 * f p.1)
      ((linkHaar4D G M).prod (linkHaar4D G N)) :=
    ((((continuous_stapledBlockKer G cchi a).comp (continuous_snd.prodMk continuous_fst)).mul
      (hw.comp continuous_snd)).mul
      (hf.comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold stepStapledWeight
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [back]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; ring)

variable {W : (Link4D N → G) → ℝ} {r : ℝ}

theorem Controlled.mass_nonneg (hw : Controlled W r) : 0 ≤ mass W :=
  integral_nonneg fun U ↦ (hw.pos U).le

theorem Controlled.decrease (hw : Controlled W r) (hb : b ≤ r) : Controlled W b := by
  refine ⟨hw.cont, hw.pos, fun P ↦ le_trans ?_ (hw.moment P)⟩
  have hi (q : ℝ) : Integrable (fun U ↦ W U * Real.exp (q * charge P U)) (linkHaar4D G N) :=
    (hw.cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (charge_cont P)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact integral_mono (hi b) (hi r) fun U ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (charge_nonneg P U))) (hw.pos U).le

theorem Controlled.step_high_moment (hw : Controlled W r) (h : ∀ i, N i = 2 * M i)
    (hb : 0 ≤ b) (ha : 576 * b ≤ a) (hf : 442752 * b ≤ r)
    (P : Finset (Plaquette4D M)) :
    (∫ V, stepStapledWeight G chi a W V * Real.exp (b * charge P V) ∂linkHaar4D G M) ≤
      price ^ (300 * P.card) * mass W := by
  let Q := inside N (starts P)
  let L := outgoing (starts P)
  have hc : Continuous fun V ↦ Real.exp (b * charge P V) :=
    Real.continuous_exp.comp (continuous_const.mul (charge_cont P))
  have hd : Continuous fun U ↦ Real.exp (442752 * b * charge Q U) :=
    Real.continuous_exp.comp (continuous_const.mul (charge_cont Q))
  rw [integrate_step hw.cont a hc]
  have hi : Integrable (fun U ↦ W U * back a (fun V ↦ Real.exp (b * charge P V)) U)
      (linkHaar4D G N) := (hw.cont.mul (back_cont a hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U ↦ W U * Real.exp (442752 * b * charge Q U) * price ^ L.card)
      (linkHaar4D G N) := ((hw.cont.mul hd).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi hj (fun U ↦ ?_)).trans ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (conditional_charge h hb ha U P) (hw.pos U).le
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right ((hw.decrease hf).moment Q)
    (pow_nonneg (zero_le_one.trans price_one) L.card)).trans ?_
  rw [mul_right_comm, ← pow_add]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ price_one ?_) hw.mass_nonneg
  have hq : Q.card ≤ (starts P).card * 96 := inside_card _ _
  have hl : L.card = (starts P).card * 4 := outgoing_card _
  have hp := starts_card P
  omega

private lemma dilute {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {w f : X → ℝ}
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hf : Continuous f)
    (h : (∫ x, w x * Real.exp (300 * f x) ∂μ) ≤ ∫ x, w x ∂μ) :
    (∫ x, w x * Real.exp (f x) ∂μ) ≤ ∫ x, w x ∂μ := by
  have hi := hw.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := μ)
  have hj : Integrable (fun x ↦ w x * Real.exp (300 * f x)) μ :=
    (hw.mul (Real.continuous_exp.comp
      (continuous_const.mul hf))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hk := (hw.mul (Real.continuous_exp.comp hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := μ)
  have he (x : X) : w x * Real.exp (f x) ≤
      (299 / 300) * w x + (1 / 300) * (w x * Real.exp (300 * f x)) := by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (300 * f x))
      (by norm_num : (0 : ℝ) ≤ 299 / 300) (by norm_num : (0 : ℝ) ≤ 1 / 300) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
      show (1 / 300 : ℝ) * (300 * f x) = f x by ring] at hc
    exact (mul_le_mul_of_nonneg_left hc (hp x)).trans_eq (by ring)
  have hm := integral_mono hk
    ((hi.const_mul (299 / 300 : ℝ)).add (hj.const_mul (1 / 300 : ℝ))) he
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at hm
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul] at hm
  linarith only [hm, h]

private lemma scale_integral (W : (Link4D N → G) → ℝ) (c b : ℝ)
    (P : Finset (Plaquette4D N)) :
    (∫ U, W U * Real.exp (b * charge P U) ∂linkHaar4D G N) ≤ Real.exp c * mass W ↔
      (∫ U, W U * Real.exp (b * charge P U - c) ∂linkHaar4D G N) ≤ mass W := by
  simp_rw [Real.exp_sub, ← mul_div_assoc, integral_div]
  rw [div_le_iff₀ (Real.exp_pos c), mul_comm (mass W)]

private lemma reduce_price (hc : Continuous W) (hp : ∀ U, 0 < W U)
    (P : Finset (Plaquette4D N)) (b : ℝ)
    (h : (∫ U, W U * Real.exp (300 * b * charge P U) ∂linkHaar4D G N) ≤
      price ^ (300 * P.card) * mass W) :
    (∫ U, W U * Real.exp (b * charge P U) ∂linkHaar4D G N) ≤ price ^ P.card * mass W := by
  let c := P.card * Real.log price
  have he : Real.exp c = price ^ P.card := by
    rw [show c = P.card * Real.log price from rfl, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le price_one)]
  have he' : Real.exp (300 * c) = price ^ (300 * P.card) := by
    rw [mul_comm (300 : ℕ), pow_mul, ← he]
    rw [← Real.exp_nat_mul]
    norm_num
  rw [← he, scale_integral]
  rw [← he', scale_integral] at h
  apply dilute (linkHaar4D G N) hc (fun x ↦ (hp x).le)
    (f := fun x ↦ b * charge P x - c)
    ((continuous_const.mul (charge_cont P)).sub continuous_const)
  simpa only [mul_sub, ← mul_assoc, mass] using h

/-- The per-plaquette price is unchanged. The exponent at the new level
is limited by both the incoming decay rate and the stiffness of the kernel. -/
theorem Controlled.step (hw : Controlled W r) (h : ∀ i, N i = 2 * M i)
    (hb : 0 ≤ b) (ha : 172800 * b ≤ a) (hf : 132825600 * b ≤ r) :
    Controlled (N := M) (stepStapledWeight G chi a W) b := by
  have hc := continuous_stepStapledWeight G (Nc := M) cchi a hw.cont
  have hp := stepStapledWeight_pos G (Nc := M) cchi a hw.cont hw.pos
  refine ⟨hc, hp, fun P ↦ reduce_price hc hp P b ?_⟩
  rw [show mass (stepStapledWeight G (Nc := M) chi a W) = mass W from
    integral_stepStapledWeight G cchi a hw.cont]
  exact hw.step_high_moment h (by positivity) (by linarith only [ha])
    (by linarith only [hf]) P

/-- All intermediate laws are the pushforwards of the preceding full
interaction. The stiffness may be chosen separately at each scale. -/
theorem iterate_control (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A B : ℕ → ℝ) :
    ∀ k : ℕ, (∀ i < k, 0 ≤ B i ∧ 172800 * B i ≤ A i ∧ 132825600 * B i ≤ B (i + 1)) →
      ∀ {w : (Link4D (scaleBox4D k N) → G) → ℝ}, Controlled w (B k) →
        Controlled (iterStapledWeight G chi A N k w) (B 0)
  | 0, _, _, hw => hw
  | k + 1, h, w, hw =>
    iterate_control N A B k (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
      (w := stepStapledWeight G (Nf := scaleBox4D (k + 1) N) (Nc := scaleBox4D k N)
        chi (A k) w)
      (hw.step (fun _ ↦ rfl) (h k k.lt_succ_self).1
        (h k k.lt_succ_self).2.1 (h k k.lt_succ_self).2.2)

theorem price_control (k : ℕ) (A : ℕ → ℝ)
    (hb : 0 ≤ b) (ha : ∀ i < k, 172800 * (132825600 ^ i * b) ≤ A i)
    {w : (Link4D (scaleBox4D k N) → G) → ℝ} (hw : Controlled w (132825600 ^ k * b)) :
    Controlled (iterStapledWeight G chi A N k w) b := by
  let B (i : ℕ) := 132825600 ^ i * b
  have hstep (i : ℕ) (hi : i < k) :
      0 ≤ B i ∧ 172800 * B i ≤ A i ∧ 132825600 * B i ≤ B (i + 1) := by
    unfold B
    refine ⟨by positivity, ha i hi, ?_⟩
    rw [pow_succ', mul_assoc]
  simpa only [B, pow_zero, one_mul] using iterate_control N A B k hstep hw

theorem iterated_mass (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (k : ℕ) (A : ℕ → ℝ) (t : ℝ) :
    mass (iterStapledBoltzmann4D G chi A t N k) =
      wilsonPartition4D G chi t (scaleBox4D k N) :=
  integral_iterStapledWeight G cchi A N k (continuous_wilsonBoltzmann4D G cchi t)

/-- The input is Wilson's periodic-box weight. Only the incoming sides
need to be divisible by four. -/
theorem wilson_control (k : ℕ) (A : ℕ → ℝ)
    (n : Fin 4 → ℕ) (hN : ∀ μ, scaleBox4D k N μ = 2 * n μ) [∀ μ, NeZero (n μ)]
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, n μ = 2 * n' μ)
    (ht : 0 ≤ t) (hside : ∀ i, t ≤ scaleBox4D k N i)
    (hb : 0 ≤ b) (hf : 132825600 ^ k * b ≤ t / 48)
    (ha : ∀ i < k, 172800 * (132825600 ^ i * b) ≤ A i) :
    Controlled (iterStapledBoltzmann4D G chi A t N k) b :=
  price_control k A hb ha (bare_control n hN n' hn' ht hside hf)

/-- Uniform exponential price after any number of actual integrations.
For sharpness at least the bare coupling one explicit admissible exponent
is β divided by 48 times 132825600 to the depth. -/
theorem retained_joint_moment (k : ℕ) (A : ℕ → ℝ)
    (ht : 0 ≤ t) (hside : ∀ i, t ≤ scaleBox4D (k + 2) N i)
    (hA : ∀ i < k + 2, t ≤ A i) (P : Finset (Plaquette4D N)) :
    iterCoarseExpect G chi A t N (k + 2)
        (fun V ↦ Real.exp (t / 48 / 132825600 ^ (k + 2) * charge P V)) ≤ price ^ P.card := by
  let b := t / 48 / 132825600 ^ (k + 2)
  have h₀ : 0 ≤ b := by unfold b; positivity
  have h₁ : (132825600 : ℝ) ^ (k + 2) * b = t / 48 := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
  have ha (i : ℕ) (hi : i < k + 2) : 172800 * (132825600 ^ i * b) ≤ A i := by
    refine le_trans ?_ (hA i hi)
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 132825600) hi) h₀
    rw [h₁, pow_succ', mul_assoc] at he
    linarith only [ht, he]
  have hc := wilson_control (N := N) (k + 2) A (scaleBox4D (k + 1) N) (fun _ ↦ rfl)
    (scaleBox4D k N) (fun _ ↦ rfl) ht hside h₀ h₁.le ha
  have hm := hc.moment P
  rw [iterated_mass] at hm
  exact (div_le_iff₀ (wilsonPartition4D_pos G cchi t _)).mpr hm

/-! ## Discarded mass in the presence of signed local sources -/

open ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open UVCurvedFibreAndCoarseCumulant4D LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-- Plaquettes based at the indicated sites. -/
def faces (B : Finset (Site4D N)) : Finset (Plaquette4D N) := B ×ˢ Finset.univ

omit [∀ i, NeZero (N i)] in
theorem faces_card (B : Finset (Site4D N)) : (faces B).card = B.card * 6 := by
  rw [faces, Finset.card_product, Finset.card_univ, card_orientedPlanes4D]

omit [∀ i, NeZero (N i)] in
theorem charge_mono {P Q : Finset (Plaquette4D N)} (hp : P ⊆ Q) (U : Link4D N → G) :
    charge P U ≤ charge Q U :=
  Finset.sum_le_sum_of_subset_of_nonneg hp (fun p _ _ ↦ deficit_nonneg p U)

def rough (δ : ℝ) (U : Link4D N → G) : Finset (Site4D N) :=
  Finset.univ.filter fun x ↦ δ ≤ charge (faces {x}) U

def dirty (δ : ℝ) (B : Finset (Site4D N)) : Set (Link4D N → G) :=
  {U | B ⊆ rough δ U}

theorem mem_rough {δ : ℝ} {x : Site4D N} {U : Link4D N → G} :
    x ∈ rough δ U ↔ δ ≤ charge (faces {x}) U := by simp [rough]

theorem clean_site {δ : ℝ} {p : Plaquette4D N} {U : Link4D N → G}
    (h : p.1 ∉ rough δ U) : deficit p U < δ := by
  have hm : p ∈ faces {p.1} :=
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩
  exact (Finset.single_le_sum (f := fun q ↦ deficit q U) (fun q _ ↦ deficit_nonneg q U) hm
    ).trans_lt (lt_of_not_ge (mt mem_rough.mpr h))

theorem dirty_charge {δ : ℝ} {B : Finset (Site4D N)} {U : Link4D N → G} (h : U ∈ dirty δ B) :
    B.card * δ ≤ charge (faces B) U := by
  have hs := Finset.sum_le_sum (s := B) (fun x hx ↦ mem_rough.mp (h hx))
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  simpa only [charge, faces, Finset.sum_product, Finset.sum_singleton] using hs

theorem dirty_closed (δ : ℝ) (B : Finset (Site4D N)) : IsClosed (dirty δ B) := by
  have he : dirty δ B = ⋂ x ∈ B, {U | δ ≤ charge (faces {x}) U} := by
    ext U
    simp only [dirty, Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff, mem_rough]
  rw [he]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (charge_cont _)

/-- Weight of an error with a local source. The integral is divided by
the partition function of the same field. -/
def discarded (W f : (Link4D N → G) → ℝ) (E : Set (Link4D N → G)) :=
  (∫ U, W U * E.indicator (fun V ↦ |f V|) U ∂linkHaar4D G N) / mass W

def toll (b δ : ℝ) := price ^ 6 * Real.exp (-(b * δ))

theorem price_pos : 0 < price := zero_lt_one.trans_le price_one

theorem toll_pos (b δ : ℝ) : 0 < toll b δ :=
  mul_pos (pow_pos price_pos _) (Real.exp_pos _)

theorem Controlled.mass_pos (hw : Controlled W r) : 0 < mass W := by
  have hi := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  rw [mass, integral_pos_iff_support_of_nonneg (fun U ↦ (hw.pos U).le) hi]
  have he : Function.support W = Set.univ :=
    Set.eq_univ_of_forall fun U ↦ (hw.pos U).ne'
  rw [he, measure_univ]
  exact zero_lt_one

variable {f : (Link4D N → G) → ℝ} {C s δ : ℝ} {S : Finset (Plaquette4D N)}

/-- The signed observable can include an exponential tilt on any fixed
set of faces, including those tested by the rough-field event. -/
structure Source (f : (Link4D N → G) → ℝ) (C s : ℝ) (S : Finset (Plaquette4D N)) : Prop where
  measurable : Measurable f
  nonneg : 0 ≤ C
  rate : 0 ≤ s
  bound : ∀ U, |f U| ≤ C * Real.exp (s * charge S U)

omit [∀ i, NeZero (N i)] in
theorem bounded_source (hf : Measurable f) (hC : 0 ≤ C) (h : ∀ U, |f U| ≤ C) :
    Source f C 0 ∅ :=
  ⟨hf, hC, le_rfl, fun U ↦ by simpa using h U⟩

theorem Source.integrable (hf : Source f C s S) (hw : Controlled W r)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E) :
    Integrable (fun U ↦ W U * E.indicator (fun V ↦ |f V|) U) (linkHaar4D G N) := by
  have hc : Continuous (fun U ↦ W U * (C * Real.exp (s * charge S U))) :=
    hw.cont.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (charge_cont S))))
  have hi := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  refine hi.mono' (hw.cont.measurable.mul (hf.measurable.abs.indicator hE)).aestronglyMeasurable
    (Eventually.of_forall fun U ↦ ?_)
  have hm : 0 ≤ E.indicator (fun V ↦ |f V|) U :=
    Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw.pos U).le hm)]
  exact mul_le_mul_of_nonneg_left
    ((Set.indicator_le_self' (fun V _ ↦ abs_nonneg (f V)) U).trans (hf.bound U)) (hw.pos U).le

theorem Controlled.discard_dirty (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (δ : ℝ) (B : Finset (Site4D N)) :
    discarded W f (dirty δ B) ≤ C * price ^ S.card * toll (r - s) δ ^ B.card := by
  let T := S ∪ faces B
  let c := C * Real.exp (-(↑B.card * ((r - s) * δ)))
  have hc : 0 ≤ c := mul_nonneg hf.nonneg (Real.exp_pos _).le
  have hm (U : Link4D N → G) :
      W U * (dirty δ B).indicator (fun V ↦ |f V|) U ≤
        c * (W U * Real.exp (r * charge T U)) := by
    rw [mul_left_comm c]
    refine mul_le_mul_of_nonneg_left ?_ (hw.pos U).le
    by_cases h : U ∈ dirty δ B
    · rw [Set.indicator_of_mem h]
      refine (hf.bound U).trans ?_
      unfold c
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf.nonneg
      have h₁ : charge S U ≤ charge T U := charge_mono Finset.subset_union_left U
      have h₂ : B.card * δ ≤ charge T U :=
        (dirty_charge h).trans (charge_mono Finset.subset_union_right U)
      linarith only [mul_le_mul_of_nonneg_left h₁ hf.rate,
        mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs)]
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg hc (Real.exp_pos _).le
  have hi : Integrable (fun U ↦ W U * Real.exp (r * charge T U)) (linkHaar4D G N) :=
    (hw.cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (charge_cont T)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono (hf.integrable hw (dirty_closed δ B).measurableSet) (hi.const_mul c) hm
  rw [integral_const_mul] at hle
  unfold discarded
  apply (div_le_iff₀ hw.mass_pos).mpr
  refine (hle.trans (mul_le_mul_of_nonneg_left (hw.moment T) hc)).trans ?_
  rw [← mul_assoc c]
  refine mul_le_mul_of_nonneg_right ?_ hw.mass_nonneg
  have ht : T.card ≤ S.card + B.card * 6 := by
    rw [← faces_card B]
    exact Finset.card_union_le _ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ price_one ht) hc).trans_eq ?_
  unfold c toll
  rw [pow_add, mul_comm B.card 6, pow_mul, mul_pow, ← Real.exp_nat_mul, mul_neg]
  ring

theorem discard_mono (hw : Controlled W r) (hf : Source f C s S)
    {E D : Set (Link4D N → G)} (he : MeasurableSet E) (hd : MeasurableSet D) (h : E ⊆ D) :
    discarded W f E ≤ discarded W f D := by
  unfold discarded
  refine div_le_div_of_nonneg_right (integral_mono (hf.integrable hw he)
    (hf.integrable hw hd) fun U ↦ ?_) hw.mass_nonneg
  refine mul_le_mul_of_nonneg_left ?_ (hw.pos U).le
  by_cases hu : U ∈ E
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (h hu)]
  · rw [Set.indicator_of_notMem hu]
    exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _

theorem discard_union (hw : Controlled W r) (hf : Source f C s S)
    {I : Type} (L : Finset I) (E : I → Set (Link4D N → G))
    (he : ∀ i ∈ L, MeasurableSet (E i)) :
    discarded W f (⋃ i ∈ L, E i) ≤ ∑ i ∈ L, discarded W f (E i) := by
  have hi (i) (h : i ∈ L) := hf.integrable hw (he i h)
  unfold discarded
  rw [← Finset.sum_div, ← integral_finsetSum L hi]
  refine div_le_div_of_nonneg_right ?_ hw.mass_nonneg
  refine integral_mono (hf.integrable hw (Finset.measurableSet_biUnion _ he))
    (integrable_finsetSum _ hi) (fun U ↦ ?_)
  have hp (i : I) (_ : i ∈ L) :
      0 ≤ W U * (E i).indicator (fun V ↦ |f V|) U :=
    mul_nonneg (hw.pos U).le (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
  by_cases hu : U ∈ ⋃ i ∈ L, E i
  · rw [Set.indicator_of_mem hu]
    obtain ⟨i, h⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hiL, hui⟩ := Set.mem_iUnion.mp h
    have hm := Finset.single_le_sum hp hiL
    rw [Set.indicator_of_mem hui] at hm
    exact hm
  · rw [Set.indicator_of_notMem hu, mul_zero]
    exact Finset.sum_nonneg hp

/-- All connected rough regions of a given size touching the seed. -/
def pockets (δ : ℝ) (seed : Finset (Site4D N)) (d k : ℕ) : Set (Link4D N → G) :=
  ⋃ B ∈ stepConnectedPocketsOfSize seed d k, dirty δ B

def tail (δ : ℝ) (seed : Finset (Site4D N)) (d m : ℕ) : Set (Link4D N → G) :=
  ⋃ k ∈ Finset.Icc m (Fintype.card (Site4D N)), pockets δ seed d k

theorem pockets_closed (δ : ℝ) (seed : Finset (Site4D N)) (d k : ℕ) :
    IsClosed (pockets δ seed d k) :=
  (stepConnectedPocketsOfSize seed d k).finite_toSet.isClosed_biUnion fun B _ ↦ dirty_closed δ B

theorem tail_closed (δ : ℝ) (seed : Finset (Site4D N)) (d m : ℕ) :
    IsClosed (tail δ seed d m) :=
  (Finset.Icc m (Fintype.card (Site4D N))).finite_toSet.isClosed_biUnion fun k _ ↦
    pockets_closed δ seed d k

def pocketRate (d : ℕ) (b δ : ℝ) := (((2 * d + 1) ^ 8 : ℕ) : ℝ) * toll b δ

theorem pocketRate_nonneg (d : ℕ) (b δ : ℝ) : 0 ≤ pocketRate d b δ :=
  mul_nonneg (Nat.cast_nonneg _) (toll_pos _ _).le

theorem Controlled.discard_pockets (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (δ : ℝ) (seed : Finset (Site4D N)) (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    discarded W f (pockets δ seed d k) ≤
      C * price ^ S.card * seed.card * pocketRate d (r - s) δ ^ k := by
  classical
  let L := stepConnectedPocketsOfSize seed d k
  have he (B) (hB : B ∈ L) :
      discarded W f (dirty δ B) ≤ C * price ^ S.card * toll (r - s) δ ^ k := by
    have hc : B.card = k := (Finset.mem_filter.mp hB).2.1
    simpa only [hc] using hw.discard_dirty hf hs δ B
  refine ((discard_union hw hf L (dirty δ) (fun B _ ↦ (dirty_closed δ B).measurableSet)).trans
    (Finset.sum_le_sum he)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (L.card : ℝ) ≤ seed.card * ((((2 * d + 1) ^ 8 : ℕ) : ℝ)) ^ k := by
    exact_mod_cast (card_stepConnectedPocketsOfSize_le seed d hk).2
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg
    (mul_nonneg hf.nonneg (pow_nonneg price_pos.le _))
    (pow_nonneg (toll_pos _ _).le _))).trans_eq ?_
  unfold pocketRate
  rw [mul_pow]
  ring

private lemma geometric_tail {q : ℝ} (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2)
    (k_min N_max : ℕ) :
    (∑ k ∈ Finset.Icc k_min N_max, q ^ k) ≤ 2 * q ^ k_min := by
  have hrange : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, q ^ (k_min + j)) + 2 * q ^ (k_min + m) ≤ 2 * q ^ k_min := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : q ^ (k_min + m + 1) ≤ q ^ (k_min + m) * (1 / 2) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left hq_half (pow_nonneg hq0 _)
        have hadd : k_min + (m + 1) = k_min + m + 1 := by omega
        rw [hadd]
        linarith
  have hsub : Finset.Icc k_min N_max ⊆
      (Finset.range (N_max + 1)).image (fun j ↦ k_min + j) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_image.mpr ⟨k - k_min, Finset.mem_range.mpr (by omega), by omega⟩
  have hle1 : (∑ k ∈ Finset.Icc k_min N_max, q ^ k) ≤
      ∑ k ∈ (Finset.range (N_max + 1)).image (fun j ↦ k_min + j), q ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq0 _
  rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)] at hle1
  have h2 := hrange (N_max + 1)
  have htail_nn : 0 ≤ 2 * q ^ (k_min + (N_max + 1)) := by positivity
  linarith

theorem Controlled.discard_tail (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (δ : ℝ) (seed : Finset (Site4D N)) (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hq : pocketRate d (r - s) δ ≤ 1 / 2) :
    discarded W f (tail δ seed d m) ≤
      C * price ^ S.card * seed.card * (2 * pocketRate d (r - s) δ ^ m) := by
  let I := Finset.Icc m (Fintype.card (Site4D N))
  refine ((discard_union hw hf I (pockets δ seed d)
    (fun k _ ↦ (pockets_closed δ seed d k).measurableSet)).trans
    (Finset.sum_le_sum (fun k hk ↦ hw.discard_pockets hf hs δ seed d
      (hm.trans (Finset.mem_Icc.mp hk).1)))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric_tail (pocketRate_nonneg _ _ _) hq m _)
    (mul_nonneg (mul_nonneg hf.nonneg (pow_nonneg price_pos.le _)) (Nat.cast_nonneg _))

/-! ## Crossing a collar and the cost of removing all crossings -/

private lemma cross_level (z : Site4D N) (u : ℕ) (γ : List (Site4D N)) (hne : γ ≠ [])
    (hw : IsStepWalk4D 7 γ)
    (h₁ : siteInfDist z (γ.head hne) ≤ u) (h₂ : u ≤ siteInfDist z (γ.getLast hne)) :
    ∃ x ∈ γ, u ≤ siteInfDist z x ∧ siteInfDist z x < u + 7 := by
  induction γ with
  | nil => contradiction
  | cons a γ ih =>
    cases γ with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at h₁ h₂
      exact ⟨a, List.mem_singleton_self _, h₂, by omega⟩
    | cons b γ =>
      have hw' : siteInfDist a b ≤ 7 ∧ IsStepWalk4D 7 (b :: γ) := hw
      have ha : siteInfDist z a ≤ u := h₁
      by_cases hb : siteInfDist z b ≤ u
      · obtain ⟨x, hx, he⟩ := ih (List.cons_ne_nil _ _) hw'.2 hb h₂
        exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
      by_cases he : siteInfDist z a = u
      · exact ⟨a, List.mem_cons_self, by omega⟩
      have ht := siteInfDist_triangle z a b
      exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩

/-- Each disjoint band of seven radii needs a different site of
the crossing, even for walks with repetitions. -/
theorem crossing_card (z : Site4D N) {R : ℕ} (hR : 7 ≤ R) {P : Finset (Site4D N)}
    (hc : IsStepConnected4D 7 P) {x y : Site4D N} (hx : x ∈ P) (hy : y ∈ P)
    (hx' : siteInfDist z x ≤ R + 4) (hy' : 2 * R - 3 ≤ siteInfDist z y) :
    (R - 7) / 7 + 1 ≤ P.card := by
  classical
  obtain ⟨γ, hne, hw, hsub, hhd, hlast⟩ := hc x hx y hy
  let k := (R - 7) / 7 + 1
  have hh (i : Fin k) : ∃ v : P, R + 4 + 7 * i.val ≤ siteInfDist z v.val ∧
      siteInfDist z v.val < R + 4 + 7 * i.val + 7 := by
    have hi : i.val < (R - 7) / 7 + 1 := i.isLt
    obtain ⟨v, hv, he⟩ := cross_level z (R + 4 + 7 * i.val) γ hne hw
      (by rw [hhd]; omega) (by rw [hlast]; omega)
    exact ⟨⟨v, hsub v hv⟩, he⟩
  choose v hv using hh
  have hI : Function.Injective v := by
    intro i j he
    have hi := hv i
    rw [he] at hi
    have hj := hv j
    apply Fin.ext
    omega
  simpa [k] using Fintype.card_le_of_injective v hI

/-- The exterior of the tail event admits a separating shell whose
three-site collar contains no rough site. Every based plaquette there
has deficit strictly less than the chosen threshold. -/
theorem separating_shell (z : Site4D N) {R : ℕ} (hR : 7 ≤ R) {U : Link4D N → G}
    (hu : U ∉ tail δ (siteInfBall N (R + 4) z) 7 ((R - 7) / 7 + 1)) :
    ∃ L : Finset (Site4D N),
      (∀ x ∈ L, R < siteInfDist z x ∧ siteInfDist z x ≤ 2 * R ∧
        ∀ p : Plaquette4D N, p.1 ∈ regCollarBlocks N 3 {x} → deficit p U < δ) ∧
      (∀ (γ : List (Site4D N)) (hne : γ ≠ []), IsStepWalk4D 1 γ →
        siteInfDist z (γ.head hne) ≤ R → 2 * R ≤ siteInfDist z (γ.getLast hne) →
        ∃ x ∈ γ, x ∈ L) := by
  classical
  have hn : ¬ HasSpanningBadPocket4D z R (rough δ U) := by
    rintro ⟨P, hp, hc, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
    have hk := crossing_card z hR hc hx hy hx' hy'
    have hs : (P ∩ siteInfBall N (R + 4) z).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩⟩⟩
    have hm : P ∈ stepConnectedPocketsOfSize (siteInfBall N (R + 4) z) 7 P.card :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hc, hs⟩
    apply hu
    exact Set.mem_iUnion.mpr ⟨P.card, Set.mem_iUnion.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk, P.card_le_univ⟩,
        Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hm, hp⟩⟩⟩⟩
  obtain ⟨h₁, h₂⟩ :=
    separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket z hR _ hn
  refine ⟨_, ?_, h₂⟩
  intro x hx
  obtain ⟨_, hclean, hr₁, hr₂⟩ := h₁ x hx
  exact ⟨hr₁, hr₂, fun p hp ↦ clean_site (hclean _ hp)⟩

def failure (δ : ℝ) (z : Site4D N) (R : ℕ) :=
  tail δ (siteInfBall N (R + 4) z) 7 ((R - 7) / 7 + 1)

def shellBound (b δ : ℝ) (R : ℕ) :=
  ((((2 * (R + 4) + 1) ^ 4 : ℕ) : ℝ)) *
    (2 * pocketRate 7 b δ ^ ((R - 7) / 7 + 1))

theorem Controlled.discard_crossings (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (δ : ℝ) (z : Site4D N) (R : ℕ) (hq : pocketRate 7 (r - s) δ ≤ 1 / 2) :
    discarded W f (failure δ z R) ≤ C * price ^ S.card * shellBound (r - s) δ R := by
  refine (hw.discard_tail hf hs δ (siteInfBall N (R + 4) z) 7
    (m := (R - 7) / 7 + 1) (by omega) hq).trans ?_
  unfold shellBound
  rw [← mul_assoc (C * price ^ S.card)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_siteInfBall_le _ _ _))
      (mul_nonneg hf.nonneg (pow_nonneg price_pos.le _)))
    (mul_nonneg (by norm_num) (pow_nonneg (pocketRate_nonneg _ _ _) _))

/-! ## Normalization at the actual surrounding field -/

open RegionConditionalExpectation4D

section Region

variable (P : Link4D N → Prop) [DecidablePred P]

abbrev Interior := Subtype P → G
abbrev Exterior := {e // ¬ P e} → G

def joinRegion : Interior P × Exterior P ≃ᵐ (Link4D N → G) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P).symm

theorem join_preserves :
    MeasurePreserving (joinRegion P)
      ((regionHaar G N P).prod (regionHaar G N (fun e ↦ ¬ P e))) (linkHaar4D G N) :=
  (measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G) P).symm

omit [∀ i, NeZero (N i)] in
theorem join_cont : Continuous (joinRegion P) := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : P e
  · have h : (fun p ↦ joinRegion P p e) = fun p ↦ p.1 ⟨e, he⟩ := by
      funext p
      simp [joinRegion, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
    rw [h]
    exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
  · have h : (fun p ↦ joinRegion P p e) = fun p ↦ p.2 ⟨e, he⟩ := by
      funext p
      simp [joinRegion, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
    rw [h]
    exact (continuous_apply (⟨e, he⟩ : {e // ¬ P e})).comp continuous_snd

def localIntegral (F : (Link4D N → G) → ℝ) (v : Exterior P) :=
  ∫ u, F (joinRegion P (u, v)) ∂regionHaar G N P

def outerHaar := regionHaar G N (fun e ↦ ¬ P e)

instance outerProbability : IsProbabilityMeasure (outerHaar P) := by
  unfold outerHaar
  infer_instance

theorem localIntegral_pos (hw : Controlled W r) (v : Exterior P) :
    0 < localIntegral P W v := by
  have hc : Continuous (fun u ↦ W (joinRegion P (u, v))) :=
    hw.cont.comp ((join_cont P).comp (continuous_id.prodMk continuous_const))
  have hi := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := regionHaar G N P)
  have he : Function.support (fun u ↦ W (joinRegion P (u, v))) = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ (hw.pos _).ne'
  rw [localIntegral, integral_pos_iff_support_of_nonneg (fun _ ↦ (hw.pos _).le) hi,
    he, measure_univ]
  exact zero_lt_one

theorem split_mass {F : (Link4D N → G) → ℝ} (hF : Integrable F (linkHaar4D G N)) :
    Integrable (localIntegral P F) (outerHaar P) ∧
      (∫ v, localIntegral P F v ∂outerHaar P) = mass F := by
  have hi := ((join_preserves P).integrable_comp hF.aestronglyMeasurable).mpr hF
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [mass, ← (join_preserves P).map_eq, (joinRegion P).measurableEmbedding.integral_map]
  exact (MeasureTheory.integral_prod_symm _ hi).symm

/-- Signed sources are charged through their absolute value inside
the restricted integral. -/
def localLoss (W f : (Link4D N → G) → ℝ) (E : Set (Link4D N → G)) :=
  localIntegral P (fun U ↦ W U * E.indicator (fun V ↦ |f V|) U)

def costlyExterior (W f : (Link4D N → G) → ℝ) (E : Set (Link4D N → G)) (τ : ℝ) :=
  {v | τ * localIntegral P W v < localLoss P W f E v}

theorem local_control {E : Set (Link4D N → G)} {τ : ℝ} {v : Exterior P}
    (hw : Controlled W r) (hv : v ∉ costlyExterior P W f E τ) :
    localLoss P W f E v / localIntegral P W v ≤ τ :=
  (div_le_iff₀ (localIntegral_pos P hw v)).mpr (le_of_not_gt hv)

theorem local_measurable {F : (Link4D N → G) → ℝ} (hF : Measurable F) :
    Measurable (localIntegral P F) :=
  ((hF.comp (joinRegion P).measurable).stronglyMeasurable.integral_prod_left'
    (μ := regionHaar G N P)).measurable

theorem exterior_measurable {E : Set (Link4D N → G)} (hw : Controlled W r)
    (hf : Source f C s S) (he : MeasurableSet E) (τ : ℝ) :
    MeasurableSet (costlyExterior P W f E τ) :=
  measurableSet_lt (measurable_const.mul (local_measurable P hw.cont.measurable))
    (local_measurable P (hw.cont.measurable.mul (hf.measurable.abs.indicator he)))

def outerCost (W : (Link4D N → G) → ℝ) (D : Set (Exterior P)) :=
  (∫ v, D.indicator (localIntegral P W) v ∂outerHaar P) / mass W

theorem outerCost_univ (hw : Controlled W r) : outerCost P W Set.univ = 1 := by
  have hi := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  rw [outerCost, Set.indicator_univ, (split_mass P hi).2, div_self hw.mass_pos.ne']

/-- The exceptional exteriors are measured in the induced marginal.
This controls the denominator even when it varies exponentially across
the surrounding fields. -/
theorem exterior_loss {E : Set (Link4D N → G)} (hw : Controlled W r)
    (hf : Source f C s S) (he : MeasurableSet E) (τ : ℝ) :
    τ * outerCost P W (costlyExterior P W f E τ) ≤ discarded W f E := by
  let D := costlyExterior P W f E τ
  have hj := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  have hi := (split_mass P hj).1.indicator (exterior_measurable P hw hf he τ)
  have h₀ (v : Exterior P) : 0 ≤ localLoss P W f E v :=
    integral_nonneg fun _ ↦ mul_nonneg (hw.pos _).le
      (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
  have hx (v : Exterior P) :
      τ * D.indicator (localIntegral P W) v ≤ localLoss P W f E v := by
    by_cases h : v ∈ D
    · rw [Set.indicator_of_mem h]
      exact le_of_lt h
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact h₀ v
  obtain ⟨h₁, h₂⟩ := split_mass P (hf.integrable hw he)
  have h := integral_mono (hi.const_mul τ) h₁ hx
  rw [integral_const_mul, h₂] at h
  unfold outerCost
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hw.mass_nonneg

theorem exterior_crossings (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (δ : ℝ) (z : Site4D N) (R : ℕ) (hq : pocketRate 7 (r - s) δ ≤ 1 / 2)
    {τ : ℝ} (ht : 0 < τ) :
    outerCost P W (costlyExterior P W f (failure δ z R) τ) ≤
      C * price ^ S.card * shellBound (r - s) δ R / τ := by
  rw [le_div_iff₀ ht, mul_comm]
  exact (exterior_loss P hw hf (tail_closed _ _ _ _).measurableSet τ).trans
    (hw.discard_crossings hf hs δ z R hq)

end Region

/-! ## Growing depths on the two-loop intervals -/

open GroundedYangMillsSimplyConnected4D ColdOrbitOfTheWilsonComparison4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)

/-- A single threshold for every level through the stated depth. -/
def threshold (j : ℕ) : ℝ := (Real.sqrt (Real.sqrt j))⁻¹

def depth (j : ℕ) : ℕ := Nat.log (132825600 ^ 4) j

def strength (α t : ℝ) (k : ℕ) := α * t / 48 / 132825600 ^ k

theorem threshold_zero : Tendsto threshold atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

theorem depth_top : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 (fun k ↦ ?_)
  filter_upwards [eventually_ge_atTop ((132825600 ^ 4 : ℕ) ^ k)] with j hj
  exact Nat.le_log_of_pow_le (by norm_num : 1 < (132825600 ^ 4 : ℕ)) hj

theorem depth_bound {j k : ℕ} (hj : 0 < j) (hk : k ≤ depth j) :
    (132825600 : ℝ) ^ k ≤ Real.sqrt (Real.sqrt j) := by
  have hh := (Nat.le_log_iff_pow_le (by norm_num : 1 < (132825600 ^ 4 : ℕ)) hj.ne').mp hk
  rw [← pow_mul, mul_comm 4, pow_mul] at hh
  have h₄ : ((132825600 : ℝ) ^ k) ^ 4 ≤ j := by exact_mod_cast hh
  refine (Real.le_sqrt_of_sq_le ?_)
  refine Real.le_sqrt_of_sq_le ?_
  rwa [← pow_mul]

private lemma speed_pos : 0 < speed :=
  mul_pos (faithfulOneLoopSlope_pos su2F) (Real.log_pos (by norm_num))

variable {α : ℝ} {j k : ℕ}

theorem depth_rate (hj : 0 < j) (ht : t ∈ band j) (hk : k ≤ depth j) (ha : 0 < α) :
    α * speed / 96 * Real.sqrt j ≤ strength α t k / 2 * threshold j := by
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj
  have hz := Real.sqrt_pos.2 hp
  have hr := Real.sqrt_pos.2 hz
  have he := mul_le_mul_of_nonneg_right (depth_bound hj hk) hr.le
  rw [Real.mul_self_sqrt hz.le] at he
  have he' := mul_le_mul_of_nonneg_left he hz.le
  rw [Real.mul_self_sqrt hp.le] at he'
  have hm := mul_le_mul_of_nonneg_left he' speed_pos.le
  unfold strength threshold
  field_simp
  linarith only [hm, band_floor ht]

theorem rate_vanishes (ha : 0 < α) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j,
      pocketRate 7 (strength α t k / 2) (threshold j) ≤ q := by
  have hlim : Tendsto (fun j : ℕ ↦ α * speed / 96 * Real.sqrt j) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (div_pos (mul_pos ha speed_pos) (by norm_num))
  let c : ℝ := (((2 * 7 + 1) ^ 8 : ℕ) : ℝ) * price ^ 6
  have hz : Tendsto (fun j : ℕ ↦ c * Real.exp (-(α * speed / 96 * Real.sqrt j))) atTop (𝓝 0) :=
    by simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim)).const_mul c
  filter_upwards [hz.eventually (gt_mem_nhds hq), eventually_gt_atTop 0] with j hj hj'
  intro t ht k hk
  unfold pocketRate toll
  rw [← mul_assoc]
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg price_pos.le _)
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (depth_rate hj' ht hk ha))) hc) (le_of_lt hj)

theorem box_identity (N : Fin 4 → ℕ) (hk : k ≤ j) :
    scaleBox4D k (scaleBox4D (j - k) N) = scaleBox4D j N := by
  funext i
  rw [scaleBox4D_apply, scaleBox4D_apply, scaleBox4D_apply,
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

theorem box_size (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) :
    Fintype.card (Site4D (scaleBox4D j N)) = 16 ^ j * Fintype.card (Site4D N) := by
  rw [card_site4D, card_site4D, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [scaleBox4D_apply]
  rw [show (16 : ℕ) ^ j = (2 ^ j) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; rfl]
  ring

theorem interval_inputs (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ)
    (hj : 120 ≤ j) (ht : t ∈ band j) (hk : k ≤ j)
    (ha : 0 < α) (ha₁ : α ≤ 1) (hA : ∀ i < k, α * t ≤ A i) :
    0 ≤ strength α t k ∧
    (∀ i < k, 172800 * (132825600 ^ i * strength α t k) ≤ A i) ∧
    Controlled (N := scaleBox4D k (scaleBox4D (j - k) N)) (wilsonBoltzmann4D chi t)
      (132825600 ^ k * strength α t k) := by
  obtain ⟨hp, hu⟩ := band_bound hj ht
  have h₀ : 0 ≤ strength α t k := by unfold strength; positivity
  have h₁ : (132825600 : ℝ) ^ k * strength α t k = α * t / 48 := by
    unfold strength
    rw [mul_div_cancel₀ _ (by positivity)]
  have hf : 132825600 ^ k * strength α t k ≤ t / 48 := by
    rw [h₁]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hp.le ha₁) (by norm_num)
  have hstep (i : ℕ) (hi : i < k) : 172800 * (132825600 ^ i * strength α t k) ≤ A i := by
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 132825600) hi) h₀
    rw [h₁, pow_succ', mul_assoc] at he
    linarith only [he, hA i hi, mul_pos ha hp]
  have he (i : Fin 4) :
      scaleBox4D k (scaleBox4D (j - k) N) i = 2 * scaleBox4D (j - 1) N i := by
    rw [box_identity N hk]
    exact congrArg (fun m ↦ scaleBox4D m N i) (show j = j - 1 + 1 by omega)
  have he' (i : Fin 4) : scaleBox4D (j - 1) N i = 2 * scaleBox4D (j - 2) N i :=
    congrArg (fun m ↦ scaleBox4D m N i) (show j - 1 = j - 2 + 1 by omega)
  have ht' (i : Fin 4) : t ≤ scaleBox4D k (scaleBox4D (j - k) N) i := by
    rw [box_identity N hk, scaleBox4D_apply]
    have hh : (j : ℝ) ≤ ((2 ^ j * N i : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := j)).le.trans
        (Nat.le_mul_of_pos_right _ (NeZero.pos (N i)))
    exact (show t ≤ (j : ℝ) by linarith).trans hh
  exact ⟨h₀, hstep, bare_control (scaleBox4D (j - 1) N) he (scaleBox4D (j - 2) N) he'
    hp.le ht' hf⟩

theorem interval_control (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ)
    (hj : 120 ≤ j) (ht : t ∈ band j) (hk : k ≤ j)
    (ha : 0 < α) (ha₁ : α ≤ 1) (hA : ∀ i < k, α * t ≤ A i) :
    Controlled (iterStapledBoltzmann4D G chi A t (scaleBox4D (j - k) N) k) (strength α t k) := by
  obtain ⟨h₀, hstep, hf⟩ := interval_inputs N A hj ht hk ha ha₁ hA
  exact price_control k A h₀ hstep hf

/-- One discarded event for the entire torus. -/
def exceptional (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) :=
  tail (threshold j) (Finset.univ : Finset (Site4D N)) 7 j

theorem exceptional_closed (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) :
    IsClosed (exceptional N j) := tail_closed _ _ _ _

theorem all_shells (hj : 1 ≤ j) {U : Link4D N → G} (hu : U ∉ exceptional N j)
    (z : Site4D N) (R : ℕ) (hr : 7 * j ≤ R) :
    ∃ L : Finset (Site4D N),
      (∀ x ∈ L, R < siteInfDist z x ∧ siteInfDist z x ≤ 2 * R ∧
        ∀ p : Plaquette4D N, p.1 ∈ regCollarBlocks N 3 {x} → deficit p U < threshold j) ∧
      (∀ (γ : List (Site4D N)) (hne : γ ≠ []), IsStepWalk4D 1 γ →
        siteInfDist z (γ.head hne) ≤ R → 2 * R ≤ siteInfDist z (γ.getLast hne) →
        ∃ x ∈ γ, x ∈ L) := by
  classical
  apply separating_shell z (by omega)
  intro h
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
  obtain ⟨hnI, hp⟩ := Set.mem_iUnion.mp hn
  obtain ⟨B, hb⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hB, hdirty⟩ := Set.mem_iUnion.mp hb
  obtain ⟨_, he, hc, x, hx⟩ := Finset.mem_filter.mp hB
  have hB' : B ∈ stepConnectedPocketsOfSize Finset.univ 7 n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hc, x,
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_univ _⟩⟩
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hnI
  exact hu (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hn₂⟩,
      Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB', hdirty⟩⟩⟩⟩)

/-- From a retained field back to the original box by exact doubling. -/
abbrev level (N : Fin 4 → ℕ) (j k : ℕ) := scaleBox4D (j - k) N

abbrev law (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  iterStapledBoltzmann4D G chi A t (level N j k) k

theorem change_box (e : N = M) (t : ℝ) :
    wilsonPartition4D G chi t N = wilsonPartition4D G chi t M := by
  subst M
  rfl

theorem law_mass (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (hk : k ≤ j) :
    mass (law N A t j k) = wilsonPartition4D G chi t (scaleBox4D j N) := by
  rw [law, iterated_mass]
  exact change_box (box_identity N hk) t

/-- The discarded mass includes a source with exponential growth on any
selected faces. The cost is uniform in the placement of the source and
in the doubling depth within the window. -/
theorem global_cost (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j,
    ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ),
    (∀ i < k, α * t ≤ A i) →
    ∀ (f : (Link4D (level N j k) → G) → ℝ) (C s : ℝ) (S : Finset (Plaquette4D (level N j k))),
    Source f C s S → s ≤ strength α t k / 2 →
      discarded (law N A t j k) f (exceptional _ j) ≤
        C * price ^ S.card * (2 * Fintype.card (Site4D N)) * q ^ j := by
  filter_upwards [rate_vanishes ha (show 0 < q / 16 by positivity),
    eventually_ge_atTop 120] with j he hj
  intro t ht k hk N _ A hA f C s S hf hs
  have hk' : k ≤ j := hk.trans (Nat.log_le_self _ _)
  have hw := interval_control N A hj ht hk' ha ha₁ hA
  let r := strength α t k
  have hp := hf.rate
  have hs' : s ≤ r / 2 := hs
  have hs₁ : s ≤ r := by linarith
  have hθ : 0 ≤ threshold j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb : pocketRate 7 (r - s) (threshold j) ≤ q / 16 := by
    refine le_trans ?_ (he t ht k hk)
    unfold pocketRate toll
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by change r / 2 ≤ r - s; linarith) hθ)))
      (pow_nonneg price_pos.le _)) (Nat.cast_nonneg _)
  have hlo := hw.discard_tail hf hs₁ (threshold j) Finset.univ 7
    (m := j) (by omega) (hb.trans (by linarith))
  refine hlo.trans ?_
  rw [Finset.card_univ, box_size, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hu := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.sub_le j k)
  have hv := pow_le_pow_left₀ (pocketRate_nonneg _ _ _) hb j
  have h₀ : 0 ≤ C * price ^ S.card := mul_nonneg hf.nonneg (pow_nonneg price_pos.le _)
  calc
    _ ≤ C * price ^ S.card * (16 ^ j * Fintype.card (Site4D N)) * (2 * (q / 16) ^ j) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)) h₀)
        (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_nonneg (by norm_num) (pow_nonneg (pocketRate_nonneg _ _ _) _))
        (mul_nonneg h₀ (by positivity))
    _ = _ := by
      rw [div_pow]
      field_simp

/-! ## The two signed periodic volumes -/

open NormalizationOfTwoPositiveDensitiesOnACommonSet4D
open ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

/-- Relative change of the normalization from removing E. -/
def removed (W : (Link4D N → G) → ℝ) (E : Set (Link4D N → G)) :=
  discarded W (fun _ ↦ 1) E

def keep (E : Set (Link4D N → G)) (W : (Link4D N → G) → ℝ) :=
  Eᶜ.indicator W

variable {E : Set (Link4D N → G)}

theorem removed_nonneg (hw : Controlled W r) (E : Set (Link4D N → G)) :
    0 ≤ removed W E :=
  div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (hw.pos _).le
    (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)) hw.mass_nonneg

theorem keep_mass (hw : Controlled W r) (he : MeasurableSet E) :
    mass (keep E W) = (1 - removed W E) * mass W := by
  have hi := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  have h (U) : W U * E.indicator (fun _ ↦ |(1 : ℝ)|) U = E.indicator W U := by
    by_cases hu : U ∈ E <;> simp [hu]
  unfold removed discarded
  rw [sub_mul, div_mul_cancel₀ _ hw.mass_pos.ne', one_mul]
  simp_rw [h]
  unfold keep mass
  rw [integral_indicator he, integral_indicator he.compl, eq_sub_iff_add_eq, add_comm]
  exact integral_add_compl he hi

theorem keep_log (hw : Controlled W r) (he : MeasurableSet E)
    (hb : removed W E ≤ 1 / 2) :
    0 < mass (keep E W) ∧
      0 ≤ Real.log (mass W) - Real.log (mass (keep E W)) ∧
      Real.log (mass W) - Real.log (mass (keep E W)) ≤ 2 * removed W E := by
  have h₀ := removed_nonneg hw E
  have hp : 0 < 1 - removed W E := by linarith
  rw [keep_mass hw he, Real.log_mul hp.ne' hw.mass_pos.ne']
  refine ⟨mul_pos hp hw.mass_pos, ?_, ?_⟩
  · linarith only [Real.log_nonpos hp.le (sub_le_self (1 : ℝ) h₀)]
  · linarith only [neg_two_mul_le_log_one_sub h₀ hb]

theorem under_integrable (hw : Controlled W r)
    (hf : Measurable f) (h : ∀ U, |f U| ≤ C * W U) :
    Integrable f (linkHaar4D G N) := by
  have hi := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  exact (hi.const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun U ↦ by simpa only [Real.norm_eq_abs] using h U)

theorem under_step (hw : Controlled W r) (hC : 0 ≤ C)
    (h : ∀ U, |f U| ≤ C * W U) (E : Set (Link4D N → G)) (a : ℝ) (V : Link4D M → G) :
    |stepStapledWeight G chi a (keep E f) V| ≤ C * stepStapledWeight G chi a W V := by
  have hi := ((continuous_stapledBlockKer_left G cchi a V).mul hw.cont
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := linkHaar4D G N)
  unfold stepStapledWeight
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi.const_mul C) (Eventually.of_forall ?_))
  intro U
  have hp := (stapledBlockKer_pos G cchi a U V).le
  have hk : |keep E f U| ≤ C * W U := by
    by_cases he : U ∈ E
    · simpa [keep, he] using mul_nonneg hC (hw.pos U).le
    · simpa [keep, he] using h U
  change |stapledBlockKer G chi a U V * keep E f U| ≤ C * (stapledBlockKer G chi a U V * W U)
  rw [abs_mul, abs_of_nonneg hp, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hk hp

theorem under_keep (hw : Controlled W r) (hf : Measurable f)
    (h : ∀ U, |f U| ≤ C * W U) (he : MeasurableSet E) :
    |mass f - mass (keep E f)| ≤ C * (removed W E * mass W) := by
  have hi := under_integrable hw hf h
  have hu (U) : W U * E.indicator (fun _ ↦ |(1 : ℝ)|) U = E.indicator W U := by
    by_cases hh : U ∈ E <;> simp [hh]
  unfold removed discarded
  rw [div_mul_cancel₀ _ hw.mass_pos.ne']
  simp_rw [hu]
  unfold keep mass
  rw [integral_indicator he.compl, integral_indicator he, ← integral_const_mul,
    sub_eq_iff_eq_add.mpr (integral_add_compl he hi).symm]
  exact abs_integral_le_integral_abs.trans (integral_mono hi.integrableOn.abs
    ((hw.cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)).const_mul C).integrableOn h)

theorem signed_difference (hw : Controlled W r) (hf : Measurable f)
    (h : ∀ U, |f U| ≤ C) (he : MeasurableSet E) :
    |(∫ U, W U * f U ∂linkHaar4D G N) -
      ∫ U, keep E W U * f U ∂linkHaar4D G N| ≤ C * (removed W E * mass W) := by
  have hm (U) : |W U * f U| ≤ C * W U := by
    rw [abs_mul, abs_of_pos (hw.pos U), mul_comm C]
    exact mul_le_mul_of_nonneg_left (h U) (hw.pos U).le
  have hu : keep E (W * f) = fun U ↦ keep E W U * f U := by
    funext U
    by_cases hh : U ∈ E <;> simp [keep, hh]
  have hd := under_keep hw (hw.cont.measurable.mul hf) hm he
  rw [hu] at hd
  exact hd

def average (W f : (Link4D N → G) → ℝ) :=
  (∫ U, W U * f U ∂linkHaar4D G N) / mass W

theorem signed_keep (hw : Controlled W r) (hf : Measurable f)
    (h : ∀ U, |f U| ≤ C) (he : MeasurableSet E)
    (hb : removed W E ≤ 1 / 2) :
    |average W f - average (keep E W) f| ≤ 2 * C * removed W E := by
  have h₀ := removed_nonneg hw E
  have hp := (keep_log hw he hb).1
  have hi : Integrable (keep E W) (linkHaar4D G N) :=
    (hw.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := linkHaar4D G N)).indicator he.compl
  have hm : |average (keep E W) f| ≤ C := by
    unfold average
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mass, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi.const_mul C) (Eventually.of_forall ?_))
    intro U
    have hk : 0 ≤ keep E W U := Set.indicator_nonneg (fun V _ ↦ (hw.pos V).le) _
    dsimp only
    rw [abs_mul, abs_of_nonneg hk, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h U) hk
  have heq : |average W f - (1 - removed W E) * average (keep E W) f| ≤ C * removed W E := by
    have hd := signed_difference hw hf h he
    have he₀ : (1 - removed W E) * average (keep E W) f =
        (∫ U, keep E W U * f U ∂linkHaar4D G N) / mass W := by
      have hn : 0 < 1 - removed W E := by linarith
      rw [average, keep_mass hw he]
      field_simp
    rw [he₀, average, ← sub_div, abs_div, abs_of_pos hw.mass_pos, div_le_iff₀ hw.mass_pos,
      mul_assoc]
    exact hd
  have hs : |removed W E * average (keep E W) f| ≤ removed W E * C := by
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left hm h₀
  rw [abs_le] at heq hs ⊢
  constructor <;> linarith only [heq, hs]

def cutLaw (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  keep (exceptional (level N j k) j) (law N A t j k)

def error (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (q : ℝ) (j : ℕ) :=
  2 * (Fintype.card (Site4D N) : ℝ) * q ^ j

theorem error_summable (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) : Summable (error N q) :=
  (summable_geometric_of_lt_one hq.le hq₁).mul_left _

theorem interval_removed (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j,
      ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
        Controlled (law N A t j k) (strength α t k) ∧
        removed (law N A t j k) (exceptional _ j) ≤ error N q j ∧ error N q j ≤ 1 / 2 := by
  filter_upwards [global_cost ha ha₁ hq hq₁.le, eventually_ge_atTop 120,
    (error_summable N hq hq₁).tendsto_atTop_zero.eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with j he hj hp
  intro t ht k hk A hA
  refine ⟨interval_control N A hj ht (hk.trans (Nat.log_le_self _ _)) ha ha₁ hA, ?_, hp⟩
  have hb := (band_bound hj ht).1
  have hs : 0 ≤ strength α t k / 2 := by unfold strength; positivity
  have hm := he t ht k hk N A hA (fun _ ↦ 1) 1 0 ∅
    (bounded_source measurable_const zero_le_one (fun _ ↦ by simp)) hs
  simpa only [error, removed, Finset.card_empty, pow_zero, one_mul] using hm

/-- A source on the original Wilson field is inserted before any of the
integrations. Cut only the final retained field and renormalize there. -/
theorem interval_sources (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j,
      ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      ∀ (f : (Link4D (scaleBox4D k (level N j k)) → G) → ℝ), Continuous f →
      ∀ C : ℝ, 0 ≤ C → (∀ U, |f U| ≤ C) →
      |ymExpect4D G chi t (scaleBox4D k (level N j k)) f -
        average (cutLaw N A t j k) (iterCondExpect G chi A t (level N j k) k f)| ≤
          2 * C * error N q j := by
  filter_upwards [interval_removed N ha ha₁ hq hq₁] with j hj
  intro t ht k hk A hA f hf C hc hb
  obtain ⟨hw, he, hu⟩ := hj t ht k hk A hA
  have hm (V) : |iterCondExpect G chi A t (level N j k) k f V| ≤ C :=
    abs_le.mpr (iterCondExpect_bounds G cchi A t (level N j k) k hf
      (fun U ↦ (abs_le.mp (hb U)).1) (fun U ↦ (abs_le.mp (hb U)).2) V)
  rw [ymExpect4D_eq_iterStapled_expect G cchi A t (level N j k) k hf]
  exact (signed_keep hw (continuous_iterCondExpect G cchi A t (level N j k) k hf).measurable
    hm (exceptional_closed _ j).measurableSet (he.trans hu)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

/-! ## A simultaneous restriction at every visited scale -/

open SmoothingAndConservationOfIntegrableWilsonSources4D

/-- After every integration, remove the new exceptional configurations as
well. The source is included at the beginning and never replaced. -/
def allCuts (j : ℕ) (A : ℕ → ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    ∀ k : ℕ, ((Link4D (scaleBox4D k N) → G) → ℝ) → (Link4D N → G) → ℝ
  | 0, F => keep (exceptional N j) F
  | k + 1, F => allCuts j A N k
      (stepStapledWeight G (Nf := scaleBox4D (k + 1) N) (Nc := scaleBox4D k N)
        chi (A k) (keep (exceptional _ j) F))

private lemma one_removal (hw : Controlled W r)
    (hb : 0 ≤ b) (hbr : b ≤ r) (hj : 1 ≤ j)
    {q : ℝ} (hq₁ : q ≤ 1 / 2) (hp : pocketRate 7 b (threshold j) ≤ q) :
    removed W (exceptional N j) ≤ error N q j := by
  have hf : Source (fun _ : Link4D N → G ↦ 1) 1 0 ∅ :=
    bounded_source measurable_const zero_le_one (fun _ ↦ by simp)
  have hi := (hw.decrease hbr).discard_tail hf hb (threshold j) Finset.univ 7 hj
    (by rw [sub_zero]; exact hp.trans hq₁)
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_univ, sub_zero] at hi
  refine hi.trans ?_
  unfold error
  rw [← mul_assoc, mul_comm (Fintype.card (Site4D N) : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pocketRate_nonneg _ _ _) hp j)
    (by positivity)

private lemma step_volume (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (k : ℕ) {q : ℝ}
    (hq : 0 < q) (j : ℕ) : error (scaleBox4D k N) q j ≤ error (scaleBox4D (k + 1) N) q j := by
  unfold error
  rw [box_size, box_size]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le j)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by norm_num : 0 < (16 : ℕ)) (Nat.le_succ k)))

theorem simultaneous_mass (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ)
    (hj : 1 ≤ j) (hb : 0 ≤ b) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hp : pocketRate 7 b (threshold j) ≤ q) (hC : 0 ≤ C) :
    ∀ k : ℕ, (∀ i < k, 172800 * (132825600 ^ i * b) ≤ A i) →
    ∀ {w f : (Link4D (scaleBox4D k N) → G) → ℝ},
      Controlled w (132825600 ^ k * b) → Measurable f → (∀ U, |f U| ≤ C * w U) →
      |mass f - mass (allCuts j A N k f)| ≤
        C * ((k : ℝ) + 1) * error (scaleBox4D k N) q j * mass w := by
  intro k
  induction k with
  | zero =>
    intro _ w f hw hf hm
    simp only [pow_zero, one_mul, scaleBox4D_zero] at hw
    have hh := under_keep hw hf hm (exceptional_closed N j).measurableSet
    have he := one_removal hw hb le_rfl hj hq₁ hp
    simp only [allCuts, scaleBox4D_zero, Nat.cast_zero, zero_add, mul_one]
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he hw.mass_nonneg) hC)
  | succ k ih =>
    intro ha w f hw hf hm
    let E := exceptional (scaleBox4D (k + 1) N) j
    let T := stepStapledWeight G (Nf := scaleBox4D (k + 1) N)
      (Nc := scaleBox4D k N) chi (A k)
    have he : MeasurableSet E := (exceptional_closed _ _).measurableSet
    have hi : Integrable (keep E f) (linkHaar4D G (scaleBox4D (k + 1) N)) :=
      (under_integrable hw hf hm).indicator he.compl
    have hw' : Controlled (T w) (132825600 ^ k * b) :=
      hw.step (fun _ ↦ rfl) (by positivity) (ha k k.lt_succ_self) (by rw [pow_succ', mul_assoc])
    have hc : Continuous (T (keep E f)) := smooth_step cchi (A k) hi
    have hu := ih (fun i hi' ↦ ha i (Nat.lt_succ_of_lt hi')) hw' hc.measurable
      (under_step hw hC hm E (A k))
    have ht : mass (T (keep E f)) = mass (keep E f) := step_mass_of_integrable cchi (A k) hi
    have ht' : mass (T w) = mass w := integral_stepStapledWeight G cchi (A k) hw.cont
    rw [ht, ht'] at hu
    have hb' : b ≤ (132825600 : ℝ) ^ (k + 1) * b :=
      le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num))
    have he' := one_removal hw hb hb' hj hq₁ hp
    have hv := step_volume N k hq j
    have h₁ := (under_keep hw hf hm he).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he' hw.mass_nonneg) hC)
    have h₂ := hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity)) hw.mass_nonneg)
    rw [allCuts, Nat.cast_succ]
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private lemma volume_absorption (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (hk : k ≤ j)
    {q : ℝ} (hq : 0 < q) :
    ((k : ℝ) + 1) * error (scaleBox4D k (level N j k)) (q / 32) j ≤ error N q j := by
  have he : Fintype.card (Site4D (scaleBox4D k (level N j k))) =
      16 ^ j * Fintype.card (Site4D N) := by
    unfold level
    rw [box_size, box_size, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  have hc : (k : ℝ) + 1 ≤ 2 ^ j := by
    exact_mod_cast Nat.succ_le_of_lt (hk.trans_lt (Nat.lt_two_pow_self (n := j)))
  unfold error
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [show (32 : ℝ) = 2 * 16 by norm_num, div_pow, mul_pow]
  field_simp

/-- All cuts simultaneously on one trajectory. This estimate is for the
unnormalized signed integral, at the scale of its true Wilson partition
function, and permits measurable insertions at the fine end. -/
theorem interval_all_cuts (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j,
    ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ),
    (∀ i < k, α * t ≤ A i) →
    ∀ (f : (Link4D (scaleBox4D k (level N j k)) → G) → ℝ), Measurable f →
    ∀ C : ℝ, 0 ≤ C → (∀ U, |f U| ≤ C * wilsonBoltzmann4D chi t U) →
      |mass f - mass (allCuts j A (level N j k) k f)| ≤
        C * error N q j * wilsonPartition4D G chi t (scaleBox4D j N) := by
  filter_upwards [rate_vanishes ha (show 0 < q / 32 by positivity), eventually_ge_atTop 120]
    with j he hj
  intro t ht k hk N _ A hA f hf C hC hm
  have hk' : k ≤ j := hk.trans (Nat.log_le_self _ _)
  obtain ⟨h₀, hstep, hw⟩ := interval_inputs N A hj ht hk' ha ha₁ hA
  have hstep' (i : ℕ) (hi : i < k) :
      172800 * (132825600 ^ i * (strength α t k / 2)) ≤ A i := by
    refine le_trans ?_ (hstep i hi)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (half_le_self h₀) (by positivity)) (by norm_num)
  have hu := simultaneous_mass (level N j k) A (by omega : 1 ≤ j)
    (show 0 ≤ strength α t k / 2 by positivity) (by positivity : 0 < q / 32)
    (by linarith) (he t ht k hk) hC k hstep'
    (hw.decrease (mul_le_mul_of_nonneg_left (half_le_self h₀) (by positivity))) hf hm
  have hh : mass (N := scaleBox4D k (level N j k)) (wilsonBoltzmann4D chi t) =
      wilsonPartition4D G chi t (scaleBox4D j N) := change_box (box_identity N hk') t
  rw [hh, mul_assoc C] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume_absorption N hk' hq) hC)
    (wilsonPartition4D_pos G cchi t _).le)

def totalCut (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  mass (allCuts j A (level N j k) k (wilsonBoltzmann4D chi t))

def restrictedMean (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ)
    (f : (Link4D (scaleBox4D k (level N j k)) → G) → ℝ) :=
  mass (allCuts j A (level N j k) k (fun U ↦ wilsonBoltzmann4D chi t U * f U)) /
    totalCut N A t j k

private lemma near_mass {x y d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hu : d ≤ 1 / 2)
    (h : |x - y| ≤ d * x) :
    0 < y ∧ x / 2 ≤ y ∧ |Real.log x - Real.log y| ≤ 2 * d := by
  have hh := (abs_le.mp h).2
  have hl : x / 2 ≤ y := by linarith only [hh, mul_le_mul_of_nonneg_right hu hx.le]
  have hy : 0 < y := by linarith
  refine ⟨hy, hl, ?_⟩
  have h₁ : 1 - d ≤ y / x := (le_div_iff₀ hx).mpr (by linarith only [hh])
  have h₂ : y / x ≤ 1 + d := (div_le_iff₀ hx).mpr (by linarith only [(abs_le.mp h).1])
  have h₃ := (neg_two_mul_le_log_one_sub hd hu).trans
    (Real.log_le_log (by linarith : 0 < 1 - d) h₁)
  have h₄ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h₃ h₄
  rw [abs_le]
  constructor <;> linarith only [hd, h₂, h₃, h₄]

theorem interval_totals (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j, ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      let Z := wilsonPartition4D G chi t (scaleBox4D j N)
      let T := totalCut N A t j k
      |Z - T| ≤ error N q j * Z ∧ 0 < T ∧ Z / 2 ≤ T ∧
        |Real.log Z - Real.log T| ≤ 2 * error N q j := by
  filter_upwards [interval_all_cuts ha ha₁ hq hq₁,
    (error_summable N hq hq₁).tendsto_atTop_zero.eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with j he hj
  intro t ht k hk A hA
  have hb : Measurable (wilsonBoltzmann4D (N := scaleBox4D k (level N j k)) chi t) :=
    (continuous_wilsonBoltzmann4D G cchi t).measurable
  have hu := he t ht k hk N A hA _ hb 1 zero_le_one (fun U ↦ by
    rw [one_mul, abs_of_pos (show 0 < wilsonBoltzmann4D chi t U from Real.exp_pos _)])
  have hm : mass (N := scaleBox4D k (level N j k)) (wilsonBoltzmann4D chi t) =
      wilsonPartition4D G chi t (scaleBox4D j N) :=
    change_box (box_identity N (hk.trans (Nat.log_le_self _ _))) t
  rw [hm, one_mul] at hu
  exact ⟨hu, near_mass (wilsonPartition4D_pos G cchi t _) (by unfold error; positivity) hj hu⟩

private lemma change_means {x y v w C d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x / 2 ≤ y) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (h : |x - y| ≤ d * x) (hv : |v| ≤ C * x) (hw : |v - w| ≤ C * d * x) :
    |v / x - w / y| ≤ 4 * C * d := by
  have he : v / x - w / y = ((v - w) - (v / x) * (x - y)) / y := by
    field_simp
    ring
  have hu : |v / x| ≤ C := by rwa [abs_div, abs_of_pos hx, div_le_iff₀ hx]
  rw [he, abs_div, abs_of_pos hy, div_le_iff₀ hy]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hx₁ := mul_le_mul hu h (abs_nonneg _) hc
  linarith only [hx₁, hw, mul_le_mul_of_nonneg_left hxy (mul_nonneg hc hd)]

/-- The bounded measurable insertion can depend on the fine lattice and
on all its links. The statement includes the change of denominator. -/
theorem all_cut_sources (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j, ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      ∀ (f : (Link4D (scaleBox4D k (level N j k)) → G) → ℝ), Measurable f →
      ∀ C : ℝ, 0 ≤ C → (∀ U, |f U| ≤ C) →
        |ymExpect4D G chi t (scaleBox4D k (level N j k)) f -
          restrictedMean N A t j k f| ≤ 4 * C * error N q j := by
  filter_upwards [interval_totals N ha ha₁ hq hq₁, interval_all_cuts ha ha₁ hq hq₁]
    with j he hm
  intro t ht k hk A hA f hf C hc hb
  obtain ⟨he₀, hp, hu, _⟩ := he t ht k hk A hA
  let w := wilsonBoltzmann4D (N := scaleBox4D k (level N j k)) chi t
  have hw : Continuous w := continuous_wilsonBoltzmann4D G cchi t
  have h (U) : |w U * f U| ≤ C * w U := by
    have hz : 0 < w U := Real.exp_pos _
    rw [abs_mul, abs_of_pos hz, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb U) hz.le
  have hv := hm t ht k hk N A hA _ (hw.measurable.mul hf) C hc h
  have hz : mass w = wilsonPartition4D G chi t (scaleBox4D j N) :=
    change_box (box_identity N (hk.trans (Nat.log_le_self _ _))) t
  have hz' : wilsonPartition4D G chi t (scaleBox4D k (level N j k)) =
      wilsonPartition4D G chi t (scaleBox4D j N) := hz
  unfold ymExpect4D restrictedMean
  rw [hz']
  refine change_means (wilsonPartition4D_pos G cchi t _) hp hu hc (by unfold error; positivity)
    he₀ ?_ hv
  rw [← hz, mass, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    ((hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul C)
    (Eventually.of_forall h))

def cutComparison (L : ℕ) [NeZero L] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  2 * Real.log (totalCut (boxHalf4D L) A t j k) - Real.log (totalCut (boxFull4D L) A t j k)

def comparisonError (L : ℕ) [NeZero L] (q : ℝ) (j : ℕ) :=
  4 * error (boxHalf4D L) q j + 2 * error (boxFull4D L) q j

theorem comparison_error_summable (L : ℕ) [NeZero L] {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Summable (comparisonError L q) :=
  ((error_summable (boxHalf4D L) hq hq₁).mul_left 4).add
    ((error_summable (boxFull4D L) hq hq₁).mul_left 2)

/-- Both volumes with all restrictions imposed, uniformly on each
two-loop interval and at all depths through the growing window. -/
theorem both_volumes (L : ℕ) [NeZero L]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j, ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      0 < totalCut (boxHalf4D L) A t j k ∧ 0 < totalCut (boxFull4D L) A t j k ∧
      |swapDefect4D G chi t (2 ^ j * L) - cutComparison L A t j k| ≤ comparisonError L q j := by
  filter_upwards [interval_totals (boxHalf4D L) ha ha₁ hq hq₁,
    interval_totals (boxFull4D L) ha ha₁ hq hq₁, eventually_ge_atTop 120] with j hh hf hj
  intro t ht k hk A hA
  obtain ⟨_, hp, _, h₁⟩ := hh t ht k hk A hA
  obtain ⟨_, hq', _, h₂⟩ := hf t ht k hk A hA
  refine ⟨hp, hq', ?_⟩
  rw [swapDefect4D_eq_logs chi (band_bound hj ht).1.le, cutComparison, comparisonError,
    ← change_box (scaleBox4D_boxHalf4D j L) t, ← change_box (scaleBox4D_boxFull4D j L) t]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-! ## Pulling every restriction back to the fine measure -/

/-- Conditional probability of passing the whole sequence of cuts given
the initial fine field. For a fixed list of stiffnesses this function is
independent of the Wilson coupling. -/
def survival (j : ℕ) (A : ℕ → ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    ∀ k : ℕ, (Link4D (scaleBox4D k N) → G) → ℝ
  | 0 => keep (exceptional N j) (fun _ ↦ 1)
  | k + 1 => keep (exceptional (scaleBox4D (k + 1) N) j)
      (back (A k) (survival j A N k))

theorem back_unit (a : ℝ) {g : (Link4D M → G) → ℝ}
    (hg : Measurable g) (hu : ∀ V, g V ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (back (N := N) a g) ∧
    ∀ U : Link4D N → G, back a g U ∈ Set.Icc (0 : ℝ) 1 := by
  have hk := continuous_stapledBlockKer G (Nf := N) (Nc := M) cchi a
  refine ⟨(((hg.comp measurable_snd).mul hk.measurable).stronglyMeasurable.integral_prod_right'
    (ν := linkHaar4D G M)).measurable, fun U ↦ ?_⟩
  have hp (V : Link4D M → G) := (stapledBlockKer_pos G cchi a U V).le
  have hi : Integrable (stapledBlockKer G chi a U) (linkHaar4D G M) :=
    (hk.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h (V) := mul_nonneg (hu V).1 (hp V)
  exact ⟨integral_nonneg h, (integral_mono_of_nonneg (Eventually.of_forall h) hi
    (Eventually.of_forall fun V ↦ mul_le_of_le_one_left (hp V) (hu V).2)).trans_eq
    (integral_stapledBlockKer G cchi a U)⟩

omit [∀ i, NeZero (N i)] in
private lemma keep_unit (E : Set (Link4D N → G)) (h : ∀ U, f U ∈ Set.Icc (0 : ℝ) 1)
    (U) : keep E f U ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hu : U ∈ E
  · simp [keep, hu]
  · simpa [keep, hu] using h U

theorem survival_unit (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ) :
    Measurable (survival j A N k) ∧ ∀ U, survival j A N k U ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero =>
    rw [survival]
    refine ⟨measurable_const.indicator (exceptional_closed N j).measurableSet.compl, fun U ↦ ?_⟩
    exact keep_unit _ (fun _ ↦ ⟨zero_le_one, le_rfl⟩) _
  | succ k ih =>
    obtain ⟨hm,hb⟩ := back_unit (N := scaleBox4D (k + 1) N) (A k) ih.1 ih.2
    rw [survival]
    refine ⟨hm.indicator (exceptional_closed _ j).measurableSet.compl, fun U ↦ ?_⟩
    exact keep_unit _ hb U

theorem transpose_measurable (hw : Integrable W (linkHaar4D G N))
    (a : ℝ) {g : (Link4D M → G) → ℝ} (hg : Measurable g) (hu : ∀ V, |g V| ≤ 1) :
    (∫ V, stepStapledWeight G chi a W V * g V ∂linkHaar4D G M) =
      ∫ U, W U * back a g U ∂linkHaar4D G N := by
  have hk := continuous_stapledBlockKer G (Nf := N) (Nc := M) cchi a
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hw' := hw.comp_snd (linkHaar4D G M)
  have hi : Integrable (fun p : (Link4D M → G) × (Link4D N → G) ↦
      stapledBlockKer G chi a p.2 p.1 * W p.2 * g p.1)
      ((linkHaar4D G M).prod (linkHaar4D G N)) := by
    refine (hw'.norm.const_mul C).mono'
      (((hk.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable.mul
        hw'.aestronglyMeasurable).mul (hg.comp measurable_fst).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (g _)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hu _)).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (p.2,p.1) (Set.mem_univ _)) (norm_nonneg _)
  unfold stepStapledWeight
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only [back]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun V ↦ by dsimp only; ring)

omit [∀ i, NeZero (N i)] in
private lemma move_keep (E : Set (Link4D N → G)) (f g : (Link4D N → G) → ℝ) (U) :
    keep E f U * g U = f U * keep E g U := by
  by_cases hu : U ∈ E <;> simp [keep, hu]

theorem transpose_all_cuts (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ)
    {F : (Link4D (scaleBox4D k N) → G) → ℝ}
    (hF : Integrable F (linkHaar4D G (scaleBox4D k N))) :
    mass (allCuts j A N k F) =
      ∫ U, F U * survival j A N k U ∂linkHaar4D G (scaleBox4D k N) := by
  induction k with
  | zero =>
    rw [allCuts, survival]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    exact (mul_one _).symm.trans (move_keep (exceptional N j) F (fun _ ↦ 1) U)
  | succ k ih =>
    let E := exceptional (scaleBox4D (k + 1) N) j
    have hi : Integrable (keep E F) (linkHaar4D G (scaleBox4D (k + 1) N)) :=
      hF.indicator (exceptional_closed _ _).measurableSet.compl
    have hc := smooth_step (M := scaleBox4D k N) cchi (A k) hi
    obtain ⟨hm,hb⟩ := survival_unit N A j k
    have hu (V) : |survival j A N k V| ≤ 1 := by
      rw [abs_of_nonneg (hb V).1]
      exact (hb V).2
    rw [allCuts, ih (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      transpose_measurable hi (A k) hm hu, survival]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    exact move_keep E F _ U

/-! ## Differentiation of the two restricted totals -/

open TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

def cutMoment (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ)
    (t : ℝ) (p : ℕ) :=
  mass (allCuts j A (level N j k) k (fun U ↦ wilsonBoltzmann4D chi t U * plaqSum chi U ^ p))

theorem cut_moment_eq (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ)
    (t : ℝ) (p : ℕ) :
    cutMoment N A j k t p =
      ∫ U, (plaqSum chi U ^ p * survival j A (level N j k) k U) *
        Real.exp (0 + t * plaqSum chi U) ∂linkHaar4D G (scaleBox4D k (level N j k)) := by
  have hc : Continuous (fun U : Link4D (scaleBox4D k (level N j k)) → G ↦
      wilsonBoltzmann4D chi t U * plaqSum chi U ^ p) :=
    (continuous_wilsonBoltzmann4D G (N := scaleBox4D k (level N j k)) cchi t).mul
      ((continuous_plaqSum cchi).pow p)
  unfold cutMoment
  rw [transpose_all_cuts (level N j k) A j k
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, zero_add]
  ring

theorem charge_size (U : Link4D N → G) :
    |plaqSum chi U| ≤ 12 * (Fintype.card (Site4D N) : ℝ) := by
  have h (g : G) : |chi g| ≤ 2 := by simpa using abs_charPlaq_le_dim G su2FundRep g
  refine (abs_plaqSum_le h U).trans_eq ?_
  rw [card_site4D, Nat.cast_prod]
  ring

theorem cut_moment_deriv (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ)
    (t : ℝ) (p : ℕ) :
    HasDerivAt (fun x ↦ cutMoment N A j k x p) (cutMoment N A j k t (p + 1)) t := by
  let m := scaleBox4D k (level N j k)
  let S := survival j A (level N j k) k
  obtain ⟨hm, hb⟩ := survival_unit (level N j k) A j k
  have hc : Measurable (plaqSum chi : (Link4D m → G) → ℝ) := (continuous_plaqSum cchi).measurable
  have hu (U : Link4D m → G) : |plaqSum chi U ^ p * S U| ≤
      (12 * (Fintype.card (Site4D m) : ℝ)) ^ p := by
    rw [abs_mul, abs_pow, abs_of_nonneg (hb U).1]
    exact (mul_le_of_le_one_right (by positivity) (hb U).2).trans
      (pow_le_pow_left₀ (abs_nonneg _) (charge_size _) _)
  have hd := hasDerivAt_integral_tilt (μ := linkHaar4D G m)
    (ψ := fun U ↦ plaqSum chi U ^ p * S U) (measurable_const (a := (0 : ℝ)))
    hc ((hc.pow_const p).mul hm) (fun _ ↦ le_of_eq (abs_zero)) charge_size hu t
  have he (U : Link4D m → G) :
      plaqSum chi U ^ p * S U * plaqSum chi U = plaqSum chi U ^ (p + 1) * S U := by ring
  simp_rw [cut_moment_eq]
  simp_rw [he] at hd
  exact hd

theorem cut_zero (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ) (t : ℝ) :
    cutMoment N A j k t 0 = totalCut N A t j k := by
  simp [cutMoment, totalCut]

theorem total_cut_deriv (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ totalCut N A x j k) (cutMoment N A j k t 1) t := by
  simpa only [cut_zero] using cut_moment_deriv N A j k t 0

def cutMean (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  restrictedMean N A t j k (plaqSum chi)

def cutVariance (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  restrictedMean N A t j k (fun U ↦ plaqSum chi U ^ 2) - cutMean N A t j k ^ 2

variable {A : ℕ → ℝ}

theorem cut_mean_eq (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :
    cutMean N A t j k = cutMoment N A j k t 1 / totalCut N A t j k := by
  simp only [cutMean, restrictedMean, cutMoment, pow_one]

theorem cut_log_deriv (hp : 0 < totalCut N A t j k) :
    HasDerivAt (fun x ↦ Real.log (totalCut N A x j k)) (cutMean N A t j k) t := by
  rw [cut_mean_eq]
  exact (total_cut_deriv N A j k t).log hp.ne'

theorem cut_mean_deriv (hp : 0 < totalCut N A t j k) :
    HasDerivAt (fun x ↦ cutMean N A x j k) (cutVariance N A t j k) t := by
  have h : cutVariance N A t j k =
      (cutMoment N A j k t 2 * totalCut N A t j k - cutMoment N A j k t 1 *
        cutMoment N A j k t 1) / totalCut N A t j k ^ 2 := by
    rw [cutVariance, cut_mean_eq]
    change cutMoment N A j k t 2 / totalCut N A t j k - _ = _
    field_simp
  rw [h]
  simp_rw [cut_mean_eq]
  exact (cut_moment_deriv N A j k t 1).div (total_cut_deriv N A j k t) hp.ne'

def cutSlope (L : ℕ) [NeZero L] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  2 * cutMean (boxHalf4D L) A t j k - cutMean (boxFull4D L) A t j k

def cutCurvature (L : ℕ) [NeZero L] (A : ℕ → ℝ) (t : ℝ) (j k : ℕ) :=
  2 * cutVariance (boxHalf4D L) A t j k - cutVariance (boxFull4D L) A t j k

/-- Both derivatives for the restricted comparison, at fixed stiffnesses. -/
theorem comparison_derivatives {L : ℕ} [NeZero L]
    (hh : 0 < totalCut (boxHalf4D L) A t j k) (hf : 0 < totalCut (boxFull4D L) A t j k) :
    HasDerivAt (fun x ↦ cutComparison L A x j k) (cutSlope L A t j k) t ∧
    HasDerivAt (fun x ↦ cutSlope L A x j k) (cutCurvature L A t j k) t :=
  ⟨((cut_log_deriv hh).const_mul 2).sub (cut_log_deriv hf),
    ((cut_mean_deriv hh).const_mul 2).sub (cut_mean_deriv hf)⟩

/-! ## Summable errors for the two signed derivatives -/

private lemma two_changes {m u n v B e : ℝ} (hb : 1 ≤ B) (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hm : |m| ≤ B) (hu : |m - u| ≤ 4 * B * e) (hv : |n - v| ≤ 4 * B ^ 2 * e) :
    |m - u| ≤ 28 * B ^ 2 * e ∧ |(n - m ^ 2) - (v - u ^ 2)| ≤ 28 * B ^ 2 * e := by
  have hb₀ : 0 ≤ B := zero_le_one.trans hb
  have hs : |m + u| ≤ 6 * B := by
    rw [show m + u = 2 * m - (m - u) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hm, hu, mul_le_of_le_one_right hb₀ he₁]
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hb, hb₀]) he), ?_⟩
  rw [show n - m ^ 2 - (v - u ^ 2) = n - v - (m - u) * (m + u) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hv (mul_le_mul hu hs (abs_nonneg _) (by positivity))).trans_eq (by ring)

def responseError (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (q : ℝ) (j : ℕ) :=
  28 * (12 * (Fintype.card (Site4D N) : ℝ)) ^ 2 * error N q j

theorem response_error_summable (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) : Summable (responseError N q) :=
  (error_summable N hq hq₁).mul_left _

private lemma response_factor (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (q : ℝ)
    (hk : k ≤ j) :
    28 * (12 * (Fintype.card (Site4D (scaleBox4D k (level N j k))) : ℝ)) ^ 2 *
      error N (q / 256) j = responseError N q j := by
  have he : Fintype.card (Site4D (scaleBox4D k (level N j k))) =
      16 ^ j * Fintype.card (Site4D N) := by
    unfold level
    rw [box_size, box_size, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  unfold responseError error
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow,
    show (256 : ℝ) ^ j = (16 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  field_simp

private lemma change_response (h : N = M) (t : ℝ) :
    ymExpect4D G chi t N (plaqSum chi) = ymExpect4D G chi t M (plaqSum chi) ∧
      actionVariance chi t N = actionVariance chi t M := by
  subst M
  exact ⟨rfl, rfl⟩

theorem interval_responses (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j, ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      |ymExpect4D G chi t (scaleBox4D j N) (plaqSum chi) - cutMean N A t j k| ≤
        responseError N q j ∧
      |actionVariance chi t (scaleBox4D j N) - cutVariance N A t j k| ≤ responseError N q j := by
  have hh : 0 < q / 256 := by positivity
  have hu : q / 256 < 1 := by linarith
  filter_upwards [all_cut_sources N ha ha₁ hh hu,
    (error_summable N hh hu).tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)]
    with j hs he
  intro t ht k hk A hA
  let m := scaleBox4D k (level N j k)
  let B := 12 * (Fintype.card (Site4D m) : ℝ)
  have hc : Continuous (plaqSum chi : (Link4D m → G) → ℝ) := continuous_plaqSum cchi
  have hb : 1 ≤ B := by
    have hn : (1 : ℝ) ≤ (Fintype.card (Site4D m) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card (Site4D m) from Fintype.card_pos)
    unfold B
    linarith
  have h₁ := hs t ht k hk A hA _ hc.measurable B (zero_le_one.trans hb) charge_size
  have h₂ := hs t ht k hk A hA (fun U ↦ plaqSum chi U ^ 2) (hc.pow 2).measurable
    (B ^ 2) (sq_nonneg _) (fun U ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (charge_size U) 2)
  have hm := WilsonTimeSymmetries4D.abs_ymExpect4D_le G cchi t m hc charge_size
  have h := two_changes hb (by unfold error; positivity) he hm h₁ h₂
  have hk' := hk.trans (Nat.log_le_self _ _)
  obtain ⟨hl, hv⟩ := change_response (box_identity N hk') t
  rw [← hl, ← hv, ← response_factor N q hk']
  exact h

def signedError (L : ℕ) [NeZero L] (q : ℝ) (j : ℕ) :=
  2 * responseError (boxHalf4D L) q j + responseError (boxFull4D L) q j

theorem signed_error_summable (L : ℕ) [NeZero L] {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Summable (signedError L q) :=
  ((response_error_summable (boxHalf4D L) hq hq₁).mul_left 2).add
    (response_error_summable (boxFull4D L) hq hq₁)

private lemma signed_pair {x y u v a b : ℝ} (h₁ : |x - u| ≤ a) (h₂ : |y - v| ≤ b) :
    |2 * x - y - (2 * u - v)| ≤ 2 * a + b := by
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-- The full Wilson slope and curvature differ from the derivatives
of the same doubly signed, multiply restricted comparison by summable
errors, uniformly for every admissible choice of the retained depth. -/
theorem signed_responses (L : ℕ) [NeZero L]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j, ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      HasDerivAt (fun x ↦ cutComparison L A x j k) (cutSlope L A t j k) t ∧
      HasDerivAt (fun x ↦ cutSlope L A x j k) (cutCurvature L A t j k) t ∧
      |swapDefect4D G chi t (2 ^ j * L) - cutComparison L A t j k| ≤ comparisonError L q j ∧
      |defectSlope chi t (2 ^ j * L) - cutSlope L A t j k| ≤ signedError L q j ∧
      |defectCurvature chi t (2 ^ j * L) - cutCurvature L A t j k| ≤ signedError L q j := by
  filter_upwards [both_volumes L ha ha₁ hq hq₁, interval_responses (boxHalf4D L) ha ha₁ hq hq₁,
    interval_responses (boxFull4D L) ha ha₁ hq hq₁] with j ht₀ hh hf
  intro t ht k hk A hA
  obtain ⟨hp, hp', he⟩ := ht₀ t ht k hk A hA
  obtain ⟨hd, hd'⟩ := comparison_derivatives hp hp'
  refine ⟨hd, hd', he, ?_⟩
  have hpos : 0 < 2 ^ j * L := NeZero.pos _
  obtain ⟨h₁,h₂⟩ := hh t ht k hk A hA
  obtain ⟨f₁,f₂⟩ := hf t ht k hk A hA
  obtain ⟨e₁,e₂⟩ := change_response (scaleBox4D_boxHalf4D j L) t
  obtain ⟨d₁,d₂⟩ := change_response (scaleBox4D_boxFull4D j L) t
  rw [defectSlope, meanActionHalf_of_pos _ _ hpos, meanActionFull_of_pos _ _ hpos,
    defectCurvature, actionVarianceHalf_of_pos _ _ hpos, actionVarianceFull_of_pos _ _ hpos,
    ← e₁, ← d₁, ← e₂, ← d₂]
  exact ⟨signed_pair h₁ f₁, signed_pair h₂ f₂⟩

/-! ## Signed exponentially weighted sources through all cuts -/

private lemma charge_absorption {x d u : ℝ} (hd : 0 < d) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp x * (1 - u) ≤ d * Real.exp (2 * x) + d⁻¹ * (1 - u) := by
  have h : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  rcases le_total (Real.exp x) d⁻¹ with h₁|h₁
  · exact (mul_le_mul_of_nonneg_right h₁ h).trans (le_add_of_nonneg_left (by positivity))
  have he := (inv_le_iff_one_le_mul₀' hd).mp h₁
  refine le_trans (mul_le_of_le_one_right (Real.exp_pos x).le (sub_le_self _ hu.1)) ?_
  rw [two_mul, Real.exp_add, ← mul_assoc]
  exact (le_mul_of_one_le_left (Real.exp_pos x).le he).trans (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr hd.le) h))

theorem Source.weighted (hf : Source f C s S) (hw : Controlled W r) :
    Integrable (fun U ↦ W U * f U) (linkHaar4D G N) := by
  have hi : Integrable (fun U ↦ W U * |f U|) (linkHaar4D G N) := by
    simpa only [Set.indicator_univ] using hf.integrable hw MeasurableSet.univ
  refine hi.mono' (hw.cont.measurable.mul hf.measurable).aestronglyMeasurable
    (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw.pos U)]

theorem Controlled.source_mass (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r) :
    |mass (fun U ↦ W U * f U)| ≤ C * price ^ S.card * mass W := by
  have hi : Integrable (fun U ↦ W U * Real.exp (s * charge S U)) (linkHaar4D G N) :=
    (hw.cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (charge_cont S)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [mul_assoc]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left ((hw.decrease hs).moment S) hf.nonneg))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi.const_mul C)
    (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos (hw.pos U), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf.bound U) (hw.pos U).le

private lemma weighted_loss {u : (Link4D N → G) → ℝ} (hw : Controlled W r)
    (hf : Source f C s S) (hs : 2 * s ≤ r) (hu : Measurable u)
    (hb : ∀ U, u U ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < δ)
    (hm : |mass W - mass (fun U ↦ W U * u U)| ≤ δ ^ 2 * mass W) :
    |mass (fun U ↦ W U * f U) - mass (fun U ↦ W U * f U * u U)| ≤
      C * price ^ S.card * (2 * δ) * mass W := by
  have hi := hf.weighted hw
  have hw' := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G N)
  have hj {v : (Link4D N → G) → ℝ} (h : Integrable v (linkHaar4D G N)) :
      Integrable (fun U ↦ v U * u U) (linkHaar4D G N) := by
    refine h.norm.mono' (h.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (u _), abs_of_nonneg (hb U).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb U).2
  have hsub : Integrable (fun U ↦ W U - W U * u U) (linkHaar4D G N) := hw'.sub (hj hw')
  have h₀ := hw.decrease hs
  let T (U : Link4D N → G) := W U * Real.exp (2 * s * charge S U)
  have ht : Integrable T (linkHaar4D G N) :=
    (hw.cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (charge_cont S)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hc := hf.nonneg
  have hh : |mass (fun U ↦ W U * f U) - mass (fun U ↦ W U * f U * u U)| ≤
      C * (δ * mass T + δ⁻¹ * (mass W - mass (fun U ↦ W U * u U))) := by
    unfold mass
    rw [← integral_sub hi (hj hi), ← integral_sub hw' (hj hw'), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (ht.const_mul δ)
        (hsub.const_mul δ⁻¹), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (((ht.const_mul δ).add (hsub.const_mul δ⁻¹)).const_mul C)
      (Eventually.of_forall fun U ↦ ?_))
    dsimp only [T]
    rw [show W U * f U - W U * f U * u U = W U * f U * (1 - u U) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb U).2),
      abs_mul, abs_of_pos (hw.pos U)]
    calc
      _ ≤ W U * (C * Real.exp (s * charge S U)) * (1 - u U) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.bound U) (hw.pos U).le)
          (sub_nonneg.mpr (hb U).2)
      _ = C * W U * (Real.exp (s * charge S U) * (1 - u U)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (charge_absorption hd (hb U))
        (mul_nonneg hc (hw.pos U).le)).trans_eq (by rw [← mul_assoc 2]; ring)
  have hm' : mass W - mass (fun U ↦ W U * u U) ≤ δ ^ 2 * (price ^ S.card * mass W) := by
    refine (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
    exact le_mul_of_one_le_left hw.mass_nonneg (one_le_pow₀ price_one)
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h₀.moment S) hd.le)
    (mul_le_mul_of_nonneg_left hm' (inv_nonneg.mpr hd.le))) hc).trans_eq ?_)
  field_simp
  ring

theorem all_cuts_weighted (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (A : ℕ → ℝ) (j k : ℕ)
    {W f : (Link4D (scaleBox4D k N) → G) → ℝ}
    {S : Finset (Plaquette4D (scaleBox4D k N))}
    (hw : Controlled W r) (hf : Source f C s S) (hs : 2 * s ≤ r) (hd : 0 < δ)
    (hm : |mass W - mass (allCuts j A N k W)| ≤ δ ^ 2 * mass W) :
    |mass (fun U ↦ W U * f U) - mass (allCuts j A N k (fun U ↦ W U * f U))| ≤
      C * price ^ S.card * (2 * δ) * mass W := by
  have hi := hw.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := linkHaar4D G (scaleBox4D k N))
  rw [transpose_all_cuts N A j k hi] at hm
  rw [transpose_all_cuts N A j k (hf.weighted hw)]
  obtain ⟨hu, hb⟩ := survival_unit N A j k
  exact weighted_loss hw hf hs hu hb hd hm

private lemma squared_error (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (q : ℝ) (j : ℕ) :
    error N (q ^ 2) j ≤ error N q j ^ 2 := by
  have hn : (1 : ℝ) ≤ (Fintype.card (Site4D N) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Site4D N) from Fintype.card_pos)
  unfold error
  rw [← pow_mul, mul_comm 2 j, pow_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- An insertion can grow exponentially with the energy on its own
support. All restrictions, their normalization and the exceptional
mass are taken in the same interacting integral. -/
theorem weighted_interval (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (ha : 0 < α) (ha₁ : α ≤ 1) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ k ≤ depth j, ∀ A : ℕ → ℝ, (∀ i < k, α * t ≤ A i) →
      ∀ (f : (Link4D (scaleBox4D k (level N j k)) → G) → ℝ) (C s : ℝ)
        (S : Finset (Plaquette4D (scaleBox4D k (level N j k)))),
      Source f C s S → 2 * s ≤ α * t / 48 →
        |ymExpect4D G chi t (scaleBox4D k (level N j k)) f - restrictedMean N A t j k f| ≤
          8 * C * price ^ S.card * error N q j := by
  have h₂ := pow_lt_one₀ hq.le hq₁ (by decide : (2 : ℕ) ≠ 0)
  filter_upwards [interval_totals N ha ha₁ hq hq₁,
    interval_totals N ha ha₁ (pow_pos hq 2) h₂, eventually_ge_atTop 120] with j hi hi' hj
  intro t ht k hk A hA f C s S hf hs
  have hk' := hk.trans (Nat.log_le_self _ _)
  let w := wilsonBoltzmann4D (N := scaleBox4D k (level N j k)) chi t
  have hw : Controlled w (α * t / 48) := by
    have hu := (interval_inputs N A hj ht hk' ha ha₁ hA).2.2
    unfold strength at hu
    rw [mul_div_cancel₀ _ (by positivity)] at hu
    exact hu
  have hZ : mass w = wilsonPartition4D G chi t (scaleBox4D j N) :=
    change_box (box_identity N hk') t
  obtain ⟨he, hp, hu, _⟩ := hi t ht k hk A hA
  have hb := (hi' t ht k hk A hA).1
  rw [← hZ] at he hu hb
  have hd : 0 < error N q j := by unfold error; positivity
  have hm := all_cuts_weighted (level N j k) A j k hw hf hs hd
    (hb.trans (mul_le_mul_of_nonneg_right (squared_error N q j) hw.mass_nonneg))
  have hc : 0 ≤ C * price ^ S.card := mul_nonneg hf.nonneg (pow_nonneg price_pos.le _)
  have hv := hw.source_mass hf (by linarith only [hs, hf.rate])
  have hl := change_means hw.mass_pos hp hu hc (by positivity : 0 ≤ 2 * error N q j)
    (he.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hw.mass_nonneg)) hv hm
  exact hl.trans_eq (by ring)

end
end Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
