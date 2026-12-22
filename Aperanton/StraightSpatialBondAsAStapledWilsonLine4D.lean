import Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D
import Aperanton.LayerReflectionConfig4D
import Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D

/-!
# The Wilson density on a single spatial bond through time

Fix every temporal link and all spatial bonds except one. Each slice
contributes four oriented staples. The two temporal links at the ends
of the bond provide the frame for the next slice. Removing the fixed
factors leaves a product of positive one-dimensional kernels, with
the original two boundary fields held fixed.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D (Frame act)
open Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D (Incident)
open Aperanton.LayerReflectionConfig4D (shiftSite3D_ne)
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D
  (backShiftSite3D linkIncidentPlaquettes3D linkIncidentPlaquettes3D_card_and_holonomy_congr)

namespace Aperanton.StraightSpatialBondAsAStapledWilsonLine4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} {N : ℕ}
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "Ω" => History S N

theorem shift_back (x : Site3D S) (i : Fin 3) :
    shiftSite3D (backShiftSite3D x i) i = x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [shiftSite3D, backShiftSite3D]
  · simp [shiftSite3D, backShiftSite3D, h]

theorem four_faces (hS : ∀ i, 2 ≤ S i) (e : Z) :
    (linkIncidentPlaquettes3D e).card = 4 := by
  rcases e with ⟨x,d⟩
  have hn (i : Fin 3) : x ≠ backShiftSite3D x i := by
    intro h
    exact shiftSite3D_ne i (hS i) x ((congrArg (fun z ↦ shiftSite3D z i) h).trans
      (shift_back x i))
  fin_cases d <;> simp [linkIncidentPlaquettes3D, hn, Finset.card_insert_of_notMem]

theorem four_incident (e : Z) {p : Plaquette3D S} (hp : p ∈ linkIncidentPlaquettes3D e) :
    Incident p e := by
  rcases e with ⟨x,d⟩
  fin_cases d <;> simp only [linkIncidentPlaquettes3D, mem_insert, mem_singleton] at hp <;>
    rcases hp with rfl|rfl|rfl|rfl <;> simp [Incident, shift_back]

theorem cyclic (x y : G) : chi (x * y) = chi (y * x) := by
  have h := charPlaq_conj G R x (y * x)
  rw [show x * (y * x) * x⁻¹ = x * y by group] at h
  exact h

def Off (e : Z) (u v : X) := ∀ i, i ≠ e → u i = v i

theorem field_of_incident (hS : ∀ i, 2 ≤ S i) {e : Z} {p : Plaquette3D S}
    (hp : Incident p e) (u : X) :
    ∃ g : G, ∀ v, Off e u v → chi (plaquetteHolonomy3D v p) = chi (g * (v e)⁻¹) := by
  rcases p with ⟨x,⟨⟨a,b⟩,hab⟩⟩
  have hn : a ≠ b := ne_of_lt hab
  let A : Z := (x,a)
  let B : Z := (shiftSite3D x a,b)
  let C : Z := (shiftSite3D x b,a)
  let D : Z := (x,b)
  have h₁ : A ≠ B := fun h ↦ hn (congrArg Prod.snd h)
  have h₂ : C ≠ A := fun h ↦ shiftSite3D_ne b (hS b) x (congrArg Prod.fst h)
  have h₃ : A ≠ D := fun h ↦ hn (congrArg Prod.snd h)
  have h₄ : C ≠ B := fun h ↦ hn (congrArg Prod.snd h)
  have h₅ : B ≠ D := fun h ↦ shiftSite3D_ne a (hS a) x (congrArg Prod.fst h)
  have h₆ : C ≠ D := fun h ↦ hn (congrArg Prod.snd h)
  change e = A ∨ e = B ∨ e = C ∨ e = D at hp
  change ∃ g : G, ∀ v, Off e u v →
    chi (v A * v B * (v C)⁻¹ * (v D)⁻¹) = chi (g * (v e)⁻¹)
  have hi (x : G) : chi x⁻¹ = chi x := charPlaq_inv G R x
  rcases hp with rfl|rfl|rfl|rfl
  · refine ⟨u D * u C * (u B)⁻¹, fun v hv ↦ ?_⟩
    rw [hv D h₃.symm, hv C h₂, hv B h₁.symm, ← hi]
    congr 1
    group
  · refine ⟨(u A)⁻¹ * u D * u C, fun v hv ↦ ?_⟩
    rw [hv A h₁, hv D h₅.symm, hv C h₄, ← hi,
      show (v A * v B * (v C)⁻¹ * (v D)⁻¹)⁻¹ =
        v D * v C * (v B)⁻¹ * (v A)⁻¹ by group, cyclic]
    congr 1
    group
  · refine ⟨(u D)⁻¹ * u A * u B, fun v hv ↦ ?_⟩
    rw [hv D h₆.symm, hv A h₂.symm, hv B h₄.symm, cyclic]
    congr 1
    group
  · exact ⟨u A * u B * (u C)⁻¹, fun v hv ↦ by rw [hv A h₃, hv B h₅, hv C h₆]⟩

abbrev Neighbours := Fin 4 → G

def site (t : ℝ) (s : Neighbours) (y : G) := Real.exp (t * ∑ i, chi (s i * y⁻¹))

def link (t : ℝ) (d : Frame) (x y : G) := Real.exp (t * chi (act d x * y⁻¹))

theorem site_cont (t : ℝ) (s : Neighbours) : Continuous (site t s) := by
  unfold site
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_))
  exact (continuous_charPlaq G R).comp (continuous_const.mul continuous_id.inv)

theorem wilson_shift (t : ℝ) (x : G) :
    wilson t x = Real.exp (3 * t) * Real.exp (t * chi x) := by
  unfold wilson shiftedChar
  rw [← Real.exp_add]
  norm_num [chi]
  ring

variable [∀ i, NeZero (S i)]

theorem staples_for_slice (hS : ∀ i, 2 ≤ S i) (e : Z) (t : ℝ) (u : X) :
    ∃ (s : Neighbours) (c : ℝ), 0 < c ∧ ∀ v, Off e u v →
      (∏ p, wilson t (plaquetteHolonomy3D v p)) = c * site t s (v e) := by
  let P := linkIncidentPlaquettes3D e
  let ι : Fin 4 ≃ ↥P :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥P = 4 by
      rw [Fintype.card_coe]; exact four_faces hS e)).symm
  have h (i : Fin 4) := field_of_incident hS (four_incident e (ι i).property) u
  choose s hs using h
  let f (v : X) (p : Plaquette3D S) := wilson t (plaquetteHolonomy3D v p)
  refine ⟨s, (∏ p ∈ univ \ P, f u p) * ∏ _ : Fin 4, Real.exp (3 * t),
    mul_pos (prod_pos fun _ _ ↦ Real.exp_pos _) (prod_pos fun _ _ ↦ Real.exp_pos _), ?_⟩
  intro v hv
  have he : (∏ p ∈ univ \ P, f v p) = ∏ p ∈ univ \ P, f u p := by
    refine prod_congr rfl fun p hp ↦ ?_
    unfold f
    rw [(linkIncidentPlaquettes3D_card_and_holonomy_congr e).2 u v hv p (mem_sdiff.mp hp).2]
  have hp : (∏ p ∈ P, f v p) = ∏ i : Fin 4, f v (ι i).val := by
    rw [← prod_attach, Fintype.prod_equiv ι (fun i ↦ f v (ι i).val)
      (fun p ↦ f v p.val) (fun _ ↦ rfl)]
    rfl
  change (∏ p, f v p) = _
  rw [← prod_sdiff (subset_univ P), he, hp, mul_assoc]
  unfold site
  rw [Finset.mul_sum, Real.exp_sum, ← prod_mul_distrib]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ ↦ by
    unfold f
    rw [wilson_shift, hs i v hv])

theorem link_factor (e : Z) (t : ℝ) (u v : X) (g : Site3D S → G) :
    ∃ c : ℝ, 0 < c ∧ ∀ y z, Off e u y → Off e v z →
      (∏ i, wilson t (gauge3D g y i * (z i)⁻¹)) =
        c * link t (g e.1, g (shiftSite3D e.1 e.2)) (y e) (z e) := by
  let f (a b : X) (i : Z) := wilson t (gauge3D g a i * (b i)⁻¹)
  refine ⟨(∏ i ∈ univ.erase e, f u v i) * Real.exp (3 * t),
    mul_pos (prod_pos fun _ _ ↦ Real.exp_pos _) (Real.exp_pos _), ?_⟩
  intro y z hy hz
  have he : (∏ i ∈ univ.erase e, f y z i) = ∏ i ∈ univ.erase e, f u v i := by
    refine prod_congr rfl fun i hi ↦ ?_
    unfold f gauge3D
    rw [hy i (mem_erase.mp hi).1, hz i (mem_erase.mp hi).1]
  change (∏ i, f y z i) = _
  rw [← prod_erase_mul _ (f y z) (mem_univ e), he, mul_assoc]
  exact congrArg (_ * ·) (wilson_shift _ _)

local notation "D" => Field S

def full (t : ℝ) (p q : D) :=
  (∏ f, wilson t (plaquetteHolonomy3D p.1 f)) *
    ∏ i, wilson t (gauge3D p.2 p.1 i * (q.1 i)⁻¹)

theorem gauge_half (t : ℝ) (p : D) :
    half (wilson t) (gauge3D p.2 p.1) = half (wilson t) p.1 := by
  unfold half wilson shiftedChar
  simp only [plaquetteHolonomy3D_gauge3D, charPlaq_conj]

theorem move_half (t : ℝ) (p q : D) :
    edge (wilson t) p q * half (wilson t) p.1 = full t p q * half (wilson t) q.1 := by
  have he : half (wilson t) p.1 ^ 2 = ∏ f, wilson t (plaquetteHolonomy3D p.1 f) :=
    Real.sq_sqrt (prod_pos fun _ _ ↦ Real.exp_pos _).le
  unfold edge factor full
  rw [gauge_half, ← he]
  ring

theorem move_all (t : ℝ) (a : Ω) (n : ℕ) :
    (∏ i ∈ range n, edge (wilson t) (coord i a) (coord (i + 1) a)) *
      half (wilson t) (coord 0 a).1 =
    (∏ i ∈ range n, full t (coord i a) (coord (i + 1) a)) *
      half (wilson t) (coord n a).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, mul_right_comm, ih,
      mul_right_comm _ (half _ _), mul_assoc, move_half, ← mul_assoc]

def straight (e : Z) : Route S := fun _ ↦ (false,e)

def spin (e : Z) (a : Ω) (i : ℕ) := (coord i a).1 e

def Same (e : Z) (a b : Ω) : Prop :=
  coord 0 a = coord 0 b ∧ coord N a = coord N b ∧
    ∀ i, (coord i a).2 = (coord i b).2 ∧ Off e (coord i a).1 (coord i b).1

omit [∀ i, NeZero (S i)] in
theorem Same.refl (e : Z) (a : Ω) : Same e a a :=
  ⟨rfl,rfl,fun _ ↦ ⟨rfl,fun _ _ ↦ rfl⟩⟩

omit [∀ i, NeZero (S i)] in
theorem Same.patch_right {e : Z} {a b : Ω} (h : Same e a b)
    {s : Finset ℕ} (hs : s ⊆ Ioo 0 N) (c : Ω) :
    Same e a (patch (straight e) s b c) := by
  refine ⟨h.1.trans (no_change _ _ (Nat.zero_le N)
    (fun h ↦ (mem_Ioo.mp (hs h)).1.false) b c).symm,
    h.2.1.trans (no_change _ _ le_rfl (fun h ↦ (mem_Ioo.mp (hs h)).2.false) b c).symm, ?_⟩
  intro i
  refine ⟨(h.2.2 i).1.trans ?_, fun d hd ↦ ((h.2.2 i).2 d hd).trans ?_⟩
  · by_cases hi : (tick N i).val ∈ s <;> simp [coord, patch, hi, straight, replaceField]
  · by_cases hi : (tick N i).val ∈ s <;>
      simp [coord, patch, hi, straight, replaceField, Function.update_of_ne hd]

omit [∀ i, NeZero (S i)] in
theorem spin_patch (e : Z) (s : Finset ℕ) (a b : Ω) {i : ℕ} (hi : i ≤ N) :
    spin e (patch (straight e) s a b) i = if i ∈ s then spin e b i else spin e a i := by
  have he : (tick N i).val = i := min_eq_left hi
  by_cases hs : i ∈ s <;> simp [spin, coord, patch, he, hs, straight, replaceField]

structure Environment where
  d : ℕ → Frame
  s : ℕ → Neighbours

def atom (t : ℝ) (H : Environment) (i : ℕ) (y z : G) :=
  site t (H.s i) y * link t (H.d i) y z

def stretch (t : ℝ) (H : Environment) (l n : ℕ) (x : ℕ → G) :=
  ∏ i ∈ range n, atom t H (l + i) (x (l + i)) (x (l + i + 1))

theorem stretch_pos (t : ℝ) (H : Environment) (l n : ℕ) (x : ℕ → G) :
    0 < stretch t H l n x :=
  prod_pos fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem full_representation (hS : ∀ i, 2 ≤ S i) (e : Z) (t : ℝ) (a : Ω) :
    ∃ (H : Environment) (c : ℕ → ℝ), (∀ i, 0 < c i) ∧
      ∀ b, Same e a b → ∀ i, full t (coord i b) (coord (i + 1) b) =
        c i * atom t H i (spin e b i) (spin e b (i + 1)) := by
  choose s α hp hs using fun i ↦ staples_for_slice hS e t (coord i a).1
  choose β hq hβ using fun i ↦
    link_factor e t (coord i a).1 (coord (i + 1) a).1 (coord i a).2
  let d (i : ℕ) : Frame := ((coord i a).2 e.1, (coord i a).2 (shiftSite3D e.1 e.2))
  refine ⟨⟨d,s⟩, fun i ↦ α i * β i, fun i ↦ mul_pos (hp i) (hq i), ?_⟩
  intro b hb i
  unfold full
  rw [← (hb.2.2 i).1, hs i _ (hb.2.2 i).2,
    hβ i _ _ (hb.2.2 i).2 (hb.2.2 (i + 1)).2, mul_mul_mul_comm]
  rfl

theorem body_representation (hS : ∀ i, 2 ≤ S i) (e : Z) (t : ℝ) (a : Ω) :
    ∃ (H : Environment) (C : ℝ), 0 < C ∧
      ∀ b, Same e a b → body (wilson t) N b = C * stretch t H 0 N (spin e b) := by
  obtain ⟨H,c,hc,he⟩ := full_representation hS e t a
  have hp (y : X) : 0 < half (wilson t) y :=
    Real.sqrt_pos.2 (prod_pos fun _ _ ↦ Real.exp_pos _)
  let h (i : ℕ) := half (wilson t) (coord i a).1
  refine ⟨H, (∏ i ∈ range N, c i) * h N / h 0,
    div_pos (mul_pos (prod_pos fun i _ ↦ hc i) (hp _)) (hp _), ?_⟩
  intro b hb
  have ha := move_all t b N
  rw [← hb.1, ← hb.2.1] at ha
  simp only [he b hb, prod_mul_distrib] at ha
  change body (wilson t) N b * h 0 = _ at ha
  apply mul_right_cancel₀ (show h 0 ≠ 0 from (hp _).ne')
  rw [ha, mul_right_comm _ (stretch _ _ _ _ _), div_mul_cancel₀ _ (hp _).ne',
    mul_right_comm _ (h N)]
  simp only [stretch, zero_add, h]

/-- With arbitrary exterior fields the Wilson strip on one spatial bond is
a positive multiple of the inhomogeneous line density. -/
theorem cylinder_representation (hS : ∀ i, 2 ≤ S i) (e : Z) {t : ℝ} {k : ℕ}
    {c : Modes S k} (ht : 0 ≤ t)
    (hc : gramEig G S R t k c = gramTopEig G S R t k) (x : Config S) (a : Ω) :
    ∃ (H : Environment) (C : ℝ), 0 < C ∧
      ∀ b, Same e a b → cylinder ht hc x N b = C * stretch t H 0 N (spin e b) := by
  obtain ⟨H,C,hC,h⟩ := body_representation hS e t a
  refine ⟨H, ends ht hc x N (coord 0 a).1 (coord N a).1 * C,
    mul_pos (ends_pos ht hc x N _ _) hC, ?_⟩
  intro b hb
  unfold Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D.cylinder
  rw [← hb.1, ← hb.2.1, h b hb, mul_assoc]

end Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
