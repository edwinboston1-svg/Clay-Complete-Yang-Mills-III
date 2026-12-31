/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
import Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

/-!
# The Wilson odd-time diagonal and all three spatial offsets

Site reflection sends the anchor of each of these two cell observables
to time -p-1. This gives a diagonal at the actual odd separation 2p+1.
Use the same finite Wilson measure at every site.
-/

namespace Aperanton.ReflectionPositivityAtEveryOddWilsonTimeAndSpatialOffset4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D SignedPerm4
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4)
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D (mark_cont)
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.WilsonStressBoxAndRetention4D (av box box_mono earlyOf displacedOf shift)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

variable {N n : ℕ} [NeZero N]
local notation "S" => Site4D (cube4 N)
local notation "Ω" => (Link4D (cube4 N) → G₂)

omit [NeZero N] in
theorem reflected (o : Channel) (y : S) (U : Ω) :
    mark o y (reflLinkConfig0 U) = -mark o (cellReflAxis 0 y) U := by
  have ha : actConfIso G₂ (reflAxis 0) U = reflLinkConfig0 U :=
    actConf_reflAxis0 (reflAxisCompat 0 (cube4 N)) U
  cases o with
  | pseudo =>
    have h := plaqDualPseudoscalarField_reflAxis_neg 0 χ (charPlaq_conj G₂ su2FundRep)
      (charPlaq_inv G₂ su2FundRep) (cellReflAxis 0 y) U
    rw [cellReflAxis_involutive,ha] at h
    exact h
  | stress =>
    have h := plaqStressTensorField_actConfIso (reflAxis 0) χ (charPlaq_conj G₂ su2FundRep)
      (charPlaq_inv G₂ su2FundRep) 0 1 (cellReflAxis 0 y) U
    rw [actCellIso_reflAxis,cellReflAxis_involutive,ha,axisSign_reflAxis,axisSign_reflAxis,
      ite_eq_left rfl,ite_eq_right (by decide : (1:Fin 4) ≠ 0),mul_one,neg_one_mul] at h
    exact h

omit [NeZero N] in
theorem mark_shift (o : Channel) (z v : S) (U : Ω) :
    mark o (z+v) (shiftConfig v U) = mark o z U := by
  cases o with
  | pseudo => exact plaqDualPseudoscalarField_shift χ z v U
  | stress => exact plaqStressTensorField_shift χ 0 1 z v U

theorem translate (o : Channel) (β : ℝ) (z y : S) (x : SiteZ4) :
    signal o β z x = signal o β y x := by
  let v := z-y
  have e₀ : y+v = z := by unfold v; abel
  have e₁ : atSite z x = atSite y x + v := by
    rw [← e₀]
    funext μ
    simp only [atSite,Pi.add_apply]
    abel
  unfold signal
  rw [← ymExpect4D_shiftConfig χ β v]
  apply congrArg Neg.neg
  apply congrArg (β^2 * ·)
  apply congrArg (ymExpect4D G₂ χ β (cube4 N))
  funext U
  rw [e₁,mark_shift o _ v U,← e₀,mark_shift]

theorem as_pair (o : Channel) (β : ℝ) (z y : S) (x : SiteZ4) :
    signal o β z x = β^2 * reflPairing χ β (cube4 N) (mark o y)
      (mark o (atSite (cellReflAxis 0 y) x)) := by
  rw [translate o β z (cellReflAxis 0 y)]
  unfold signal reflPairing
  simp_rw [reflected,neg_mul]
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg,mul_neg]

def interiorTime (n p : ℕ) : Prop := 1 ≤ p ∧ p+1 < n

omit [NeZero N] in
theorem upper (o : Channel) {p : ℕ} (he : N = 2 * n) (hp : interiorTime n p)
    {y : S} (hy : y 0 = (p : ZMod (cube4 N 0))) : ReadsUpperHalf n (mark o y) := by
  intro U V h
  have h' (e : Link4D (cube4 N)) (hy' : SiteNear4D (cube4 N) 1 y e.1) : U e = V e := by
    apply h
    obtain ⟨k,hk,hk'⟩ := hy'
    have hl := abs_le.mp (hk 0)
    obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ (p:ℤ)+k 0 by unfold interiorTime at hp; omega)
    have hq' : q < n := by unfold interiorTime at hp; omega
    have hz : (e.1 0).val = q := by
      have hz' : e.1 0 = (q : ZMod (cube4 N 0)) := by
        have hh : e.1 0 = y 0 + (k 0 : ZMod (cube4 N 0)) := hk' 0
        rw [hh,hy]
        simpa using congrArg (fun u : ℤ ↦ (u : ZMod (cube4 N 0))) hq
      exact (congrArg (fun u : ZMod (cube4 N 0) ↦ u.val) hz').trans
        (ZMod.val_natCast_of_lt (by change q < N; omega))
    unfold isNegHalfLink
    split <;> omega
  cases o with
  | pseudo => exact plaqDualPseudoscalarField_local χ y U V h'
  | stress => exact plaqStressTensorField_local χ 0 1 y U V h'

def odd (o : Channel) (β : ℝ) (z : S) (p : ℕ) :=
  signal o β z (ax (↑(2*p+1:ℕ)))

theorem diagonal (o : Channel) (β : ℝ) (z y : S) {p : ℕ} (hy : y 0 = (p : ZMod (cube4 N 0))) :
    odd o β z p = β^2 * reflPairing χ β (cube4 N) (mark o y) (mark o y) := by
  rw [odd,as_pair o β z y]
  have h : atSite (cellReflAxis 0 y) (ax (↑(2*p+1:ℕ))) = y := by
    funext μ
    by_cases hμ : μ = 0
    · subst μ
      simp only [atSite,cellReflAxis,Function.update_self,ax_zero]
      rw [hy]
      push_cast
      ring
    · simp [atSite,cellReflAxis,ax,hμ]
  rw [h]

theorem odd_nonneg (o : Channel) (β : ℝ) (z : S) (he : N = 2 * n) {p : ℕ} (hp : interiorTime n p) :
    0 ≤ odd o β z p := by
  let y := idxSite (cube4 N) (ax (p:ℤ))
  have hy : y 0 = (p:ZMod (cube4 N 0)) := by simp [y,idxSite,ax]
  rw [diagonal o β z y hy]
  exact mul_nonneg (sq_nonneg _) (reflPairing_self_nonneg
    (show cube4 N 0 = 2*n from he) (by unfold interiorTime at hp; omega)
    (continuous_charPlaq G₂ su2FundRep) (charPlaq_conj G₂ su2FundRep)
    (charPlaq_inv G₂ su2FundRep) β (mark_cont _ _) (upper o he hp hy))

/-- No restriction on the three spatial offsets, including wrap around the torus. -/
theorem spatial (o : Channel) (β : ℝ) (z : S) (he : N = 2 * n)
    {p q : ℕ} (hp : interiorTime n p) (hq : interiorTime n q) (x : SiteZ4)
    (hx : x 0 = ↑(p + q + 1 : ℕ)) :
    signal o β z x ^ 2 ≤ odd o β z p * odd o β z q := by
  let y := idxSite (cube4 N) (ax (p:ℤ))
  let v := atSite (cellReflAxis 0 y) x
  have hy : y 0 = (p:ZMod (cube4 N 0)) := by simp [y,idxSite,ax]
  have hv : v 0 = (q:ZMod (cube4 N 0)) := by
    simp only [v,atSite,cellReflAxis,Function.update_self,hx]
    rw [hy]
    push_cast
    ring
  have h := reflPairing_sq_le (show cube4 N 0 = 2*n from he) (by unfold interiorTime at hp; omega)
    (continuous_charPlaq G₂ su2FundRep) (charPlaq_conj G₂ su2FundRep)
    (charPlaq_inv G₂ su2FundRep) β (mark_cont o y) (mark_cont o v)
    (upper o he hp hy) (upper o he hq hv)
  rw [as_pair o β z y x,diagonal o β z y hy,diagonal o β z v hv,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (β^2))).trans_eq ?_
  ring

theorem midpoint (o : Channel) (β : ℝ) (z : S) (he : N = 2 * n)
    {p q r : ℕ} (hp : interiorTime n p) (hq : interiorTime n q) (h : p + q = 2 * r) :
    odd o β z r ^ 2 ≤ odd o β z p * odd o β z q :=
  spatial o β z he hp hq _ (by rw [ax_zero,h])

theorem displaced_abs (o : Channel) (β : ℝ) (z : S) (he : N = 2 * n)
    {p : ℕ} (hp : interiorTime n p) (x : SiteZ4) (hx : x 0 = ↑(2 * p + 1 : ℕ)) :
    |signal o β z x| ≤ odd o β z p := by
  rw [← sq_le_sq₀ (abs_nonneg _) (odd_nonneg o β z he hp),sq_abs,sq (odd o β z p)]
  exact spatial o β z he hp hp x (by rw [hx,two_mul])

theorem box_const (b : ℕ) (c : ℝ) : box b (fun _ _ _ ↦ c) = c := by
  have h : ∀ q : ℝ, av b (fun _ ↦ q) = q := by
    intro q
    rw [av,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity)
  unfold box
  simp only [h]

theorem stress_box (β : ℝ) (z : S) (he : N = 2 * n)
    {w : ℕ} (hw : 0 < w) (hn : 128 * w < n) :
    let F := signal .stress β z
    |displacedOf F w| ≤ earlyOf F w := by
  intro F
  rw [displacedOf,earlyOf,abs_div,abs_of_pos (by positivity : (0:ℝ) < w)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi ↦ ?_)) (by positivity)
  have hi' := Finset.mem_range.mp hi
  let t := 254*w+2*i+1
  let c := F (ax (t:ℤ))
  have h (a b d : ℕ) : |F (shift t (8*w) a b d)| ≤ c := by
    have hq := displaced_abs .stress β z he (p := 127*w+i)
      (by unfold interiorTime; omega) (shift t (8*w) a b d) (by
        change (t:ℤ) = _
        unfold t
        omega)
    rw [odd,show 2*(127*w+i)+1 = t by unfold t; omega] at hq
    exact hq
  rw [abs_le]
  constructor
  · rw [show -F (ax (↑(254*w+2*i+1:ℕ))) = box (8*w) (fun _ _ _ ↦ -c) from
      (box_const _ _).symm]
    exact box_mono fun a _ b _ d _ ↦ (abs_le.mp (h a b d)).1
  · rw [show F (ax (↑(254*w+2*i+1:ℕ))) = box (8*w) (fun _ _ _ ↦ c) from
      (box_const _ _).symm]
    exact box_mono fun a _ b _ d _ ↦ (abs_le.mp (h a b d)).2

end
end Aperanton.ReflectionPositivityAtEveryOddWilsonTimeAndSpatialOffset4D
