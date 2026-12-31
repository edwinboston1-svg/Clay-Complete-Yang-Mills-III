/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D

/-!
# One fixed prediction for all exterior pinning records

On the raw link space define a joint belt prediction using the ordinary
Wilson filling, independent of the observed links, pivot and trial. Prove
that substitution of this one observable preserves the actual mass and
all three fluxes at every admissible pin. Applying it to the full tilted
mass preserves the tilted divisor. No product law of different boxes is used.
-/

namespace Aperanton.OneFixedJointWallPredictionAtEveryWilsonRecord4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.Peristrophe
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC response)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

variable {M n : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N
local notation "π₀" => linkHaar4D G₂ N


def clearBelt (x : Fin n → Λ) (r : ℕ) (h : L → Option G₂) := ∀ l : L, near x (r+2) l.1 → h l = none

def onBelt (x : Fin n → Λ) (r : ℕ) (f : Ω → ℝ) := ∀ U V : Ω,
  (∀ l : L, ¬near x r l.1 → near x (r+2) l.1 → U l = V l) → f U = f V

def fill (x : Fin n → Λ) (r : ℕ) (β : ℝ) (y u : Ω) : ℝ :=
  wilsonBoltzmann4D χ β (join x r y u 1) / wilsonBoltzmann4D χ β (join x r y 1 1)

def innerMass (x : Fin n → Λ) (r : ℕ) (β : ℝ) (f : Ω → ℝ) (y : Ω) := ∫ u, fill x r β y u * f u ∂π₀

def predict (x : Fin n → Λ) (r : ℕ) (β : ℝ) (f : Ω → ℝ) (y : Ω) :=
  innerMass x r β f y / innerMass x r β (fun _ ↦ 1) y

theorem fill_cont (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    : Continuous (fun p : Ω × Ω ↦ fill x r β p.1 p.2) := by
  have cw := continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β («N» := N)
  exact (cw.comp (join_cont x r continuous_fst continuous_snd continuous_const)).div
    (cw.comp (join_cont x r continuous_fst continuous_const continuous_const))
    (fun _ ↦ (wilsonBoltzmann4D_pos χ β _).ne')

theorem inner_cont (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    {f : Ω → ℝ} (hf : Continuous f) : Continuous (innerMass x r β f) :=
  continuous_integral_compact π₀ _ ((fill_cont x r β).mul (hf.comp continuous_snd))

theorem inner_pos (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    {f : Ω → ℝ} (hf : Continuous f) (hp : ∀ U, 0 < f U) (y) :
    0 < innerMass x r β f y := by
  refine positive_mean (((fill_cont x r β).comp
    ((continuous_const (y := y)).prodMk continuous_id)).mul hf) ?_
  exact fun u ↦ mul_pos (div_pos (wilsonBoltzmann4D_pos χ β _)
    (wilsonBoltzmann4D_pos χ β _)) (hp u)

theorem predict_cont (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    {f : Ω → ℝ} (hf : Continuous f) : Continuous (predict x r β f) :=
  (inner_cont x r β hf).div (inner_cont x r β continuous_const)
    (fun y ↦ (inner_pos x r β continuous_const (fun _ ↦ one_pos) y).ne')

theorem predict_pos (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    {f : Ω → ℝ} (hf : Continuous f) (hp : ∀ U, 0 < f U) (y) :
    0 < predict x r β f y :=
  div_pos (inner_pos x r β hf hp y) (inner_pos x r β continuous_const (fun _ ↦ one_pos) y)

theorem predict_belt (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (f : Ω → ℝ) : onBelt x r (predict x r β f) := by
  classical
  intro U V hv
  have eq (u : Ω) : join x r U u 1 = join x r V u 1 := by
    funext l
    unfold join
    split_ifs with h h'
    · rfl
    · exact hv l h h'
    rfl
  simp only [predict, innerMass, fill, eq]

omit [NeZero M] in
theorem belt_misses (x : Fin n → Λ) (r : ℕ)
    {f : Ω → ℝ} (h : onBelt x r f) (e : L)
    (he : ¬near x (r+2) e.1) : Misses e f := by
  intro U g
  refine h _ _ fun l _ hl ↦ ?_
  have hne : l ≠ e := fun h' ↦ he (h' ▸ hl)
  simp [linkRightMul, hne]

omit [NeZero M] in
theorem pin_join (x : Fin n → Λ) (r : ℕ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y u v : Ω) :
    pin h e z (join x r y u v) = join x r y u (pin h e z v) := by
  classical
  funext l
  by_cases hl : near x (r+2) l.1
  · have hne : l ≠ e := fun h' ↦ he (h' ▸ hl)
    simp [pin, join, hne, hc l hl, hl]
  have hs : ¬near x r l.1 := by
    rintro ⟨j,hj⟩
    exact hl ⟨j, by omega⟩
  simp only [pin, join, ite_eq_right hs, ite_eq_right hl]

omit [NeZero M] in
theorem join_one (x : Fin n → Λ) (r : ℕ)
    (e : L) (he : ¬near x (r+2) e.1) (y u : Ω) :
    pin (fun _ ↦ none) e 1 (join x r y u 1) = join x r y u 1 := by
  rw [pin_join x r _ (fun _ _ ↦ rfl) e he]
  have heq : pin (fun _ ↦ none) e 1 (1 : Ω) = 1 := by
    funext l
    by_cases hl : l = e <;> simp [pin, hl]
  rw [heq]

theorem fixed_factor (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y u v : Ω) :
    W β h e z (join x r y u v) =
      fill x r β y u * outside x r β h e z y v := by
  have hv : pin (fun _ ↦ none) e z (pin h e z v) = pin h e z v := by
    funext l
    by_cases hl : l = e <;> simp [pin, hl]
  have hw := factor_weight x r β (fun _ ↦ none) e he z y u (pin h e z v)
  unfold inside outside W at hw
  unfold outside W
  simp only [pin_join x r _ (show clearBelt x r (fun _ ↦ none) from fun _ _ ↦ rfl) e he z,
    join_one x r e he, hv] at hw
  rw [pin_join x r h hc e he, pin_join x r h hc e he]
  exact hw

theorem belt_split (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y : Ω) {f : Ω → ℝ} (hi : Internal x r f) :
    belt x r β h e z f y =
      innerMass x r β f y * ∫ v, outside x r β h e z y v ∂π₀ := by
  classical
  have freeze (u v : Ω) : f (pin h e z (join x r y u v)) = f u := by
    rw [pin_join x r h hc e he]
    exact hi _ _ fun l hl ↦ by simp [join, hl]
  unfold belt innerMass
  simp_rw [fixed_factor x r β h hc e he, freeze, mul_right_comm (fill x r β y _) _ (f _),
    integral_const_mul, integral_mul_const]

theorem belt_ratio (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y : Ω) {f : Ω → ℝ} (hi : Internal x r f) :
    belt x r β h e z (fun _ ↦ 1) y * predict x r β f y = belt x r β h e z f y := by
  rw [belt_split x r β h hc e he z y (fun _ _ _ ↦ rfl),
    belt_split x r β h hc e he z y hi, predict, mul_right_comm,
    mul_div_cancel₀ _ (inner_pos x r β continuous_const (fun _ ↦ one_pos) _).ne']

omit [NeZero M] in
theorem belt_read (x : Fin n → Λ) (r : ℕ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y u v : Ω) {f : Ω → ℝ} (hi : onBelt x r f) :
    f (pin h e z (join x r y u v)) = f y := by
  classical
  rw [pin_join x r h hc e he]
  exact hi _ _ fun l hn hl ↦ by simp [join, hn, hl]

theorem belt_multiply (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y : Ω) (g : Ω → ℝ) {f : Ω → ℝ}
    (hi : onBelt x r f) :
    belt x r β h e z (fun U ↦ g U * f U) y = belt x r β h e z g y * f y := by
  unfold belt
  simp_rw [belt_read x r h hc e he z y _ _ hi, ← mul_assoc, integral_mul_const]

theorem flux_at_wall (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) {f : Ω → ℝ} (hi : Internal x r f) (i : Fin 3) (y : Ω) :
    belt x r β h e z (fun U ↦ su2WilsonScore β e i U * predict x r β f U) y =
      belt x r β h e z (fun U ↦ su2WilsonScore β e i U * f U) y := by
  have hh := belt_flux x r β h e z he (f := fun _ ↦ 1) (fun _ _ _ ↦ rfl) i y
  simp only [mul_one] at hh
  rw [belt_multiply x r β h hc e he z y (su2WilsonScore β e i) (predict_belt x r β f),
    hh, mul_right_comm, belt_ratio x r β h hc e he z y hi, belt_flux x r β h e z he hi i]

theorem lift_belt (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (e : L) (z : G₂) {f g : Ω → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (hh : ∀ y, belt x r β h e z f y = belt x r β h e z g y) :
    mass β h e f z = mass β h e g z :=
  (belt_mass x r β h e z cf).symm.trans
    ((integral_congr_ae (ae_of_all _ hh)).trans (belt_mass x r β h e z cg))

theorem mass_at_wall (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) {f : Ω → ℝ} (hi : Internal x r f) (y : Ω) :
    belt x r β h e z (predict x r β f) y = belt x r β h e z f y := by
  have hh := belt_multiply x r β h hc e he z y (fun _ ↦ 1) (predict_belt x r β f)
  simp only [one_mul] at hh
  exact hh.trans (belt_ratio x r β h hc e he z y hi)

theorem score_continuous (β : ℝ) (e : L) (i : Fin 3) :
    Continuous (su2WilsonScore («N» := N) β e i) :=
  continuous_pair (g := su2WilsonActionLieDerivAt β e i)
    (a := fun _ : Ω ↦ (0 : ℝ)) (b := fun U : Ω ↦ U)
    (continuous_su2WilsonActionLieDerivAt β e i) continuous_const continuous_id

set_option maxHeartbeats 700000 in
-- Substitute the belt identities in four full field integrals.
/-- Both mass and differential flux see only this fixed function, with no
outer-to-inner transfer of a redraw. -/
theorem substitution (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) {f : Ω → ℝ} (hi : Internal x r f)
    (hf : Continuous f) :
    mass β h e (predict x r β f) z = mass β h e f z ∧
    flux β h e (predict x r β f) z = flux β h e f z := by
  have cp := predict_cont x r β hf
  refine ⟨lift_belt x r β h e z cp hf (mass_at_wall x r β h hc e he z hi), ?_⟩
  funext i
  have cs := score_continuous β e i
  exact lift_belt x r β h e z
    (f := fun U ↦ su2WilsonScore β e i U * predict x r β f U)
    (g := fun U ↦ su2WilsonScore β e i U * f U)
    (cs.mul cp) (cs.mul hf) (flux_at_wall x r β h hc e he z hi i)

theorem parent_substitution (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (hfree : h e = none)
    {f : Ω → ℝ} (hi : Internal x r f) (hf : Continuous f) :
    parent β h (predict x r β f) = parent β h f := by
  rw [parent_mass β h e hfree (predict_cont x r β hf), parent_mass β h e hfree hf]
  exact integral_congr_ae (ae_of_all _ fun z ↦ (substitution x r β h hc e he z hi hf).1)

theorem both (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (R : ℕ) (hr : R / 2 + 2 ≤ r) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (h : L → Option G₂) (hc : clearBelt x r h) (e : L)
    (he : ¬near x (r+2) e.1) (hfree : h e = none) :
    let X := site β R c b ε x
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    let P := predict x r β
    parent β h (P X) = parent β h X ∧ parent β h (P T) = parent β h T ∧
    ∀ z, mass β h e (P X) z = mass β h e X z ∧ flux β h e (P X) z = flux β h e X z ∧
         mass β h e (P T) z = mass β h e T z ∧ flux β h e (P T) z = flux β h e T z := by
  intro X T P
  obtain ⟨hx,ht⟩ := core_internal x r β R hr c b ε
  have cx := site_cont β R c b ε x
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  refine ⟨parent_substitution x r β h hc e he hfree hx cx,
    parent_substitution x r β h hc e he hfree ht ct, fun z ↦ ?_⟩
  obtain ⟨a,b'⟩ := substitution x r β h hc e he z hx cx
  exact ⟨a,b',substitution x r β h hc e he z ht ct⟩

end
end Aperanton.OneFixedJointWallPredictionAtEveryWilsonRecord4D
