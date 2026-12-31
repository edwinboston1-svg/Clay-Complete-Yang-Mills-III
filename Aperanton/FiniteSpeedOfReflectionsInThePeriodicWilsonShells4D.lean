/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneJointCapForAllLaterWilsonBallAndAnnulusPredictions4D
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

/-!
# Alternating pairs of Wilson shells

Colour consecutive pairs of layers by parity. One step resamples all the
links of one colour with the periodic Wilson conditional distribution.
The orthogonal reflection in this projection has unit squared norm.
On a field carried by a ball the reflection reaches at most five layers
farther out. Until it reaches the outside it preserves every pairing
against the exterior. No bound on the plaquette action is required.
-/
namespace Aperanton.WilsonShellHeat
noncomputable section
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.WilsonTimeSymmetries4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D Aperanton.RegionConditionalExpectation4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (plaqInside_ball_of_reads)
open Real (exp exp_pos exp_le_exp)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "Λ" => Link4D (cube4 M)
local notation "S" => Site4D (cube4 M)
variable {s : G → ℝ} {β : ℝ} {f g w : (Link4D (cube4 M) → G) → ℝ} {z : Site4D (cube4 M)} {r R : ℕ}

def br (s : G → ℝ) (β : ℝ) (f g : Ω → ℝ) : ℝ :=
  ymExpect4D G s β (cube4 M) (fun U ↦ f U * g U)

omit [T2Space G] [SecondCountableTopology G] in
theorem sym (s : G → ℝ) (β : ℝ) (f g : Ω → ℝ) : br s β f g = br s β g f := by
  unfold br
  simp only [mul_comm]

theorem sub_left (hs : Continuous s) (β : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) :
    br s β (fun U ↦ f U - g U) w = br s β f w - br s β g w := by
  unfold br
  simp only [sub_mul]
  exact ymExpect4D_sub G hs β _ (hf.mul hw) (hg.mul hw)

theorem affine_left (hs : Continuous s) (β : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) (a b : ℝ) :
    br s β (fun U ↦ a * f U + b * g U) w = a * br s β f w + b * br s β g w := by
  unfold br
  simp only [add_mul, mul_assoc]
  rw [ymExpect4D_add G hs β _ (F := fun U ↦ a * (f U * w U))
    (F' := fun U ↦ b * (g U * w U)) (continuous_const.mul (hf.mul hw))
    (continuous_const.mul (hg.mul hw)), ymExpect4D_const_mul, ymExpect4D_const_mul]

def outside (P : Λ → Prop) (f : Ω → ℝ) : Prop :=
  ∀ U V : Ω, (∀ e, ¬ P e → U e = V e) → f U = f V

def inside (z : S) (r : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ U V : Ω, (∀ e, ballLinkPred M r z e → U e = V e) → f U = f V

section Region
variable {P : Link4D (cube4 M) → Prop} [DecidablePred P]

theorem identifies (hs : Continuous s) (β : ℝ) (P : Λ → Prop)
    (hf : Continuous f) (hg : Continuous g) (h1 : outside P f) (h2 : outside P g)
    (ht : ∀ h : Ω → ℝ, Continuous h → outside P h → br s β h f = br s β h g) :
    f = g := by
  let d := fun U ↦ f U - g U
  have hd : Continuous d := hf.sub hg
  have he : outside P d := by
    intro U V h
    unfold d
    rw [h1 U V h, h2 U V h]
  have hz : br s β d d = 0 := by
    calc
      br s β d d = br s β d f - br s β d g := by
        rw [sym s β d f, sym s β d g]
        exact sub_left hs β hf hg hd
      _ = 0 := sub_eq_zero.mpr (ht d hd he)
  funext U
  exact sub_eq_zero.mp (eq_zero_of_ymExpect4D_sq_eq_zero G hs β _ hd hz U)

theorem ext_proj (s : G → ℝ) (β : ℝ) (P : Λ → Prop) [DecidablePred P] (f : Ω → ℝ) :
    outside P (regionCondExpect G s β P f) :=
  fun _ _ h ↦ regionCondExpect_congr_exterior G s β P f h

theorem pull (hs : Continuous s) (β : ℝ) (hw : Continuous w) (hf : Continuous f)
    (he : outside P w) : br s β w (regionCondExpect G s β P f) = br s β w f :=
  (ymExpect4D_mul_regionCondExpect_eq G hs β P hw hf he).symm

theorem adj (hs : Continuous s) (β : ℝ) (P : Λ → Prop) [DecidablePred P]
    (hf : Continuous f) (hg : Continuous g) :
    br s β (regionCondExpect G s β P f) g = br s β f (regionCondExpect G s β P g) := by
  rw [← pull hs β (continuous_regionCondExpect G hs β P hf).2 hg (ext_proj s β P f),
    sym, pull hs β (continuous_regionCondExpect G hs β P hg).2 hf (ext_proj s β P g), sym]

/-- A smaller region suffices if its result is already exterior to the larger one. -/
theorem shrink (hs : Continuous s) (β : ℝ) {A : Λ → Prop} [DecidablePred A]
    (hle : ∀ e, A e → P e) (hf : Continuous f)
    (he : outside P (regionCondExpect G s β A f)) :
    regionCondExpect G s β P f = regionCondExpect G s β A f := by
  apply identifies hs β P (continuous_regionCondExpect G hs β P hf).2
    (continuous_regionCondExpect G hs β A hf).2 (ext_proj s β P f) he
  intro h hc hx
  have hy : outside A h := fun U V hh ↦ hx U V fun e hn ↦ hh e fun ha ↦ hn (hle e ha)
  rw [pull hs β hc hf hx, pull hs β hc hf hy]

end Region

def band (z : S) (i : Bool) (e : Λ) : Prop :=
  decide (torusInfDist M z e.1 % 4 < 2) = i

instance bandDec (z : S) (i : Bool) : DecidablePred (band z i) :=
  fun _ ↦ by unfold band; infer_instance

def project (s : G → ℝ) (β : ℝ) (z : S) (i : Bool) (f : Ω → ℝ) :=
  regionCondExpect G s β (band z i) f

theorem project_cont (hs : Continuous s) (β : ℝ) (z : S) (i : Bool)
    (hf : Continuous f) : Continuous (project s β z i f) :=
  (continuous_regionCondExpect G hs β (band z i) hf).2

def reflectAt (s : G → ℝ) (β : ℝ) (z : S) (i : Bool) (f : Ω → ℝ) (U : Ω) : ℝ :=
  2 * project s β z i f U - f U

theorem ref_cont (hs : Continuous s) (β : ℝ) (z : S) (i : Bool) (hf : Continuous f) :
    Continuous (reflectAt s β z i f) :=
  (continuous_const.mul (project_cont hs β z i hf)).sub hf

theorem ref_br (hs : Continuous s) (β : ℝ) (z : S) (i : Bool)
    (hf : Continuous f) (hg : Continuous g) :
    br s β (reflectAt s β z i f) g = 2 * br s β (project s β z i f) g - br s β f g := by
  unfold reflectAt
  rw [sub_left hs β (f := fun U ↦ 2 * project s β z i f U)
    (continuous_const.mul (project_cont hs β z i hf)) hf hg]
  unfold br
  simp only [mul_assoc]
  rw [ymExpect4D_const_mul]

theorem ref_adj (hs : Continuous s) (β : ℝ) (z : S) (i : Bool)
    (hf : Continuous f) (hg : Continuous g) :
    br s β (reflectAt s β z i f) g = br s β f (reflectAt s β z i g) := by
  rw [ref_br hs β z i hf hg, sym s β f (reflectAt _ _ _ _ _), ref_br hs β z i hg hf,
    sym s β g f, sym s β (project _ _ _ _ g) f]
  unfold project
  rw [adj hs β _ hf hg]

theorem ref_twice (hs : Continuous s) (β : ℝ) (z : S) (i : Bool) (hf : Continuous f) :
    reflectAt s β z i (reflectAt s β z i f) = f := by
  have h : project s β z i (reflectAt s β z i f) = project s β z i f := by
    apply identifies hs β (band z i) (project_cont hs β z i (ref_cont hs β z i hf))
      (project_cont hs β z i hf) (ext_proj _ _ _ _) (ext_proj _ _ _ _)
    intro w hw he
    unfold project
    rw [pull hs β hw (ref_cont hs β z i hf) he, pull hs β hw hf he,
      sym s β w, ref_br hs β z i hf hw, sym s β (project _ _ _ _ _) w, sym s β f w]
    unfold project
    rw [pull hs β hw hf he]
    ring
  funext U
  change 2 * project s β z i (reflectAt s β z i f) U - reflectAt s β z i f U = f U
  rw [h]
  unfold reflectAt
  ring

theorem ref_energy (hs : Continuous s) (β : ℝ) (z : S) (i : Bool) (hf : Continuous f) :
    br s β (reflectAt s β z i f) (reflectAt s β z i f) = br s β f f := by
  rw [ref_adj hs β z i hf (ref_cont hs β z i hf), ref_twice hs β z i hf]

theorem cut (r : ℕ) (i : Bool) :
    ∃ c : ℕ, r ≤ c ∧ c ≤ r + 3 ∧
      ∀ d : ℕ, d ≤ c + 2 → decide (d % 4 < 2) = i → d ≤ c := by
  cases i
  · refine ⟨4 * (r / 4) + 3, by omega, by omega, ?_⟩
    intro d hd h
    simp only [decide_eq_false_iff_not] at h
    omega
  · refine ⟨4 * ((r + 2) / 4) + 1, by omega, by omega, ?_⟩
    intro d hd h
    simp only [decide_eq_true_eq] at h
    omega

/-- The whole colour may be integrated by integrating its initial segment. -/
theorem project_local (hs : Continuous s) (β : ℝ) (i : Bool) (hf : Continuous f)
    (hl : inside z r f) :
    inside z (r + 5) (project s β z i f) ∧
    ∀ (w : Ω → ℝ), Continuous w → outside (ballLinkPred M (r + 3) z) w →
      br s β (project s β z i f) w = br s β f w := by
  obtain ⟨c, h1, h2, h3⟩ := cut r i
  let A := fun e ↦ band z i e ∧ ballLinkPred M c z e
  let : DecidablePred A := fun e ↦ by unfold A; infer_instance
  have hp : ∀ p, plaqReads A p → plaqInside (ballLinkPred M (c + 2) z) p := by
    intro p h
    apply plaqInside_ball_of_reads
    rcases h with h|h|h|h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr (Or.inl h.2))
    · exact Or.inr (Or.inr (Or.inr h.2))
  have hh : inside z (c + 2) f := fun U V h ↦ hl U V fun e he ↦
    h e (ballLinkPred_mono (by omega : r ≤ c + 2) z he)
  have he : outside (band z i) (regionCondExpect G s β A f) := by
    intro U V h
    exact regionCondExpect_congr_closure G s β A hp hh fun e hb hn ↦
      h e fun hi ↦ hn ⟨hi, h3 _ hb hi⟩
  have eq : project s β z i f = regionCondExpect G s β A f :=
    shrink hs β (A := A) (P := band z i) (fun _ h ↦ h.1) hf he
  rw [eq]
  constructor
  · intro U V h
    exact regionCondExpect_congr_closure G s β A hp hh fun e hb _ ↦
      h e (ballLinkPred_mono (by omega : c + 2 ≤ r + 5) z hb)
  · intro w hw hx
    have ho : outside A w := fun U V h ↦ hx U V fun e hn ↦ h e fun ha ↦
      hn (ballLinkPred_mono h2 z ha.2)
    rw [sym, pull hs β hw hf ho, sym]

def wave (s : G → ℝ) (β : ℝ) (z : S) (f : Ω → ℝ) : ℕ → Bool → Ω → ℝ
  | 0, _ => f
  | j + 1, i => reflectAt s β z i (wave s β z f j (!i))

theorem wave_cont (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (j : ℕ) (i : Bool) : Continuous (wave s β z f j i) := by
  induction j generalizing i with
  | zero => exact hf
  | succ j ih => exact ref_cont hs β z i (ih (!i))

theorem wave_energy (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (j : ℕ) (i : Bool) :
    br s β (wave s β z f j i) (wave s β z f j i) = br s β f f := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [wave, ref_energy hs β z i (wave_cont hs β z hf j (!i)), ih]

theorem wave_local (hs : Continuous s) (β : ℝ) (hf : Continuous f)
    (hl : inside z r f) (j : ℕ) (i : Bool) : inside z (r + 5 * j) (wave s β z f j i) := by
  induction j generalizing i with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, wave] using hl
  | succ j ih =>
    have h := (project_local hs β i (wave_cont hs β z hf j (!i)) (ih (!i))).1
    intro U V ha
    rw [wave]
    unfold reflectAt
    rw [h U V (fun e he ↦ ha e (ballLinkPred_mono (by omega) z he)),
      ih (!i) U V (fun e he ↦ ha e (ballLinkPred_mono (by omega) z he))]

/-- Exact propagation up to the boundary for both initial colours. -/
theorem wave_pair (hs : Continuous s) (β : ℝ) (hf : Continuous f) (hl : inside z r f)
    (hw : Continuous w) (he : outside (ballLinkPred M R z) w)
    (j : ℕ) (i : Bool) (h : r + 5 * j ≤ R) :
    br s β (wave s β z f j i) w = br s β f w := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have hc := wave_cont hs β z hf j (!i)
    have hx := (project_local hs β i hc (wave_local hs β hf hl j (!i))).2 w hw
      (fun U V hh ↦ he U V fun e hn ↦ hh e fun ha ↦
        hn (ballLinkPred_mono (by omega : r + 5 * j + 3 ≤ R) z ha))
    rw [wave, ref_br hs β z i hc hw, hx, ih (!i) (by omega)]
    ring

/-- The time evolution uses genuine normalized Wilson projections. -/
def step (s : G → ℝ) (β : ℝ) (z : S) (f : Ω → ℝ) (U : Ω) : ℝ :=
  (1 / 2 : ℝ) * project s β z true f U + (1 / 2 : ℝ) * project s β z false f U

def heat (s : G → ℝ) (β : ℝ) (z : S) : ℕ → (Ω → ℝ) → Ω → ℝ
  | 0, f => f
  | t + 1, f => step s β z (heat s β z t f)

theorem step_cont (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f) :
    Continuous (step s β z f) :=
  (continuous_const.mul (project_cont hs β z true hf)).add
    (continuous_const.mul (project_cont hs β z false hf))

theorem heat_cont (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (t : ℕ) : Continuous (heat s β z t f) := by
  induction t with
  | zero => exact hf
  | succ t ih => exact step_cont hs β z ih

theorem heat_bound (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    {A : ℝ} (ha : ∀ U, |f U| ≤ A) (t : ℕ) : ∀ U, |heat s β z t f U| ≤ A := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    intro U
    have h (i : Bool) : |project s β z i (heat s β z t f) U| ≤ A :=
      abs_regionCondExpect_le G hs β (band z i) (heat_cont hs β z hf t) ih U
    rw [heat, step]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (h true)).1,
      (abs_le.mp (h true)).2, (abs_le.mp (h false)).1, (abs_le.mp (h false)).2])

theorem step_adj (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (hg : Continuous g) : br s β (step s β z f) g = br s β f (step s β z g) := by
  unfold step
  rw [affine_left hs β (project_cont hs β z true hf) (project_cont hs β z false hf) hg,
    sym s β f, affine_left hs β (project_cont hs β z true hg) (project_cont hs β z false hg) hf,
    sym s β (project _ _ _ true g), sym s β (project _ _ _ false g)]
  unfold project
  rw [adj hs β _ hf hg, adj hs β _ hf hg]

omit [T2Space G] [SecondCountableTopology G] in
theorem step_heat (s : G → ℝ) (β : ℝ) (z : S) (t : ℕ) (f : Ω → ℝ) :
    step s β z (heat s β z t f) = heat s β z t (step s β z f) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [heat, heat, ih]

theorem heat_adj (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (hg : Continuous g) (t : ℕ) :
    br s β (heat s β z t f) g = br s β f (heat s β z t g) := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih =>
    rw [heat, step_adj hs β z (heat_cont hs β z hf t) hg, ih (step_cont hs β z hg),
      heat, step_heat]

theorem step_pair (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (hg : Continuous g) (i : Bool) :
    br s β f (step s β z g) =
      (2 * br s β f g + br s β (reflectAt s β z i f) g +
        br s β (reflectAt s β z (!i) f) g) / 4 := by
  rw [← step_adj hs β z hf hg, ref_br hs β z i hf hg, ref_br hs β z (!i) hf hg]
  unfold step
  rw [affine_left hs β (project_cont hs β z true hf) (project_cont hs β z false hf) hg]
  cases i <;> simp only [Bool.not_true, Bool.not_false] <;> ring

end
end Aperanton.WilsonShellHeat
