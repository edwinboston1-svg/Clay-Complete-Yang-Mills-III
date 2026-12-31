/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PairedSubtractionAcrossBothTriplesOfThePlanarWilsonRectangle4D

/-!
# All six reflected slabs of the unshifted polynomial slice

The denominator can use each two-face spin assignment once. Each separating
split yields a correlation sum. We count the number of splits witnessing
a *single* assignment and impose the two-mark estimate on that same value
when a common cut exists.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.AllSlabs
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ_val_of_not_mem
  walkJ_val_of_mem mem_sqLinks sqLinks sqLinks_injective)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (sqChar continuous_sqChar card_plaquettes_side_four)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_zero)
open private sp_ct assignmentWeight_nn vacuum_pos cInt spatial_gauge oneSpin
  block_slice_ct physical_col averaged_read scalar_eigen reflect_spin block_symm
  physical_invariant read_inner on_invariant_source from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private Pos Pos.integral Pos.mul Pos.self face_pos Cut Cut.mk Cut.onWest
  Cut.turn Cut.turn_twice Cut.bridge Cut.turned_west Cut.inside_formula
  Cut.time Cut.axial Cut.products_pos Cut.glue Cut.glued_integral from
  Aperanton.TheReflectedWilsonMeanAndTheJointPriceOfBothTransferRectangles4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "ℤ₄" => ZMod (2*2)
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "V" => Site3D Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
local notation "R" => ZMod (2*2)
/-! ### Aggregate reflection on the two halves -/

def west (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) : Prop :=
  Cut.onWest (Cut.mk i c) p

def oppositeFace (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) :=
  Cut.turn (Cut.mk i c) p

theorem opposite_twice (i : Fin 3) (c : ℤ₄) : Function.Involutive (oppositeFace i c) :=
  Cut.turn_twice (Cut.mk i c)

private def layerTest {I : Type} [Fintype I] (p : I → Plaquette3D Λ) (b : ℝ) (X : Ω) :=
  ∑ a, (sqChar (p a) X - b)

private lemma layer_ct {I : Type} [Fintype I] (p : I → Plaquette3D Λ) (b : ℝ) :
    Continuous (layerTest p b) :=
  continuous_finsetSum _ fun _ _ ↦ (continuous_sqChar _).sub continuous_const

private lemma layer_gauge {I : Type} [Fintype I] (p : I → Plaquette3D Λ) (b : ℝ)
    (g : Site3D Λ → SU2Group) (X : Ω) :
    layerTest p b (gauge3D g X) = layerTest p b X := by
  simp only [layerTest,sqChar,plaquetteHolonomy3D_gauge3D,charPlaq_conj SU2Group su2FundRep]

set_option maxHeartbeats 1700000 in
-- Apply the reflection change of variables to a signed sum with arbitrary finite index.
/-- A signed aggregate, with matching labels reflected across both seams.
Individual off-diagonal entries can have either sign. -/
theorem slab_test {I : Type} [Fintype I] (i : Fin 3) (c : ℤ₄) (p : I → Plaquette3D Λ)
    (hp : ∀ a, west i c (p a)) (b : ℝ) :
    0 ≤ ∫ X, spatial X * ((∑ a, (sqChar (p a) X - b)) *
      ∑ a, (sqChar (oppositeFace i c (p a)) X - b)) ∂μ₃ := by
  let r : Cut := Cut.mk i c
  let q := fun a ↦ Cut.turn r (p a)
  let F := fun X ↦ spatial X * (layerTest p b X * layerTest q b X)
  have hc : Continuous F := sp_ct.1.mul ((layer_ct p b).mul (layer_ct q b))
  have hg (g : Site3D Λ → SU2Group) (X : Ω) : F (gauge3D g X) = F X := by
    simp only [F,layer_gauge,spatial_gauge]
  have hi (a : I) : Cut.onWest r (p a) ∧ ¬ Cut.bridge r (p a) ∧
      ¬ Cut.onWest r (q a) ∧ ¬ Cut.bridge r (q a) := by
    have h₁ : Cut.onWest r (p a) := hp a
    have h₂ : Cut.onWest r (Cut.turn r (q a)) :=
      by rw [show Cut.turn r (q a) = p a from Cut.turn_twice r _]; exact h₁
    have h₃ := (Cut.turned_west r _).mp h₂
    refine ⟨h₁,?_,h₃⟩
    rcases h₁ with h | h
    · intro hb
      have ht := hb.2
      rw [h] at ht
      exact (by decide : ¬ ((3:ℤ₄) = 0 ∨ (3:ℤ₄) = 2)) ht
    · exact fun hb ↦ h.1 hb.1
  have hl (X Y : Ω) : layerTest p b (Cut.glue r X Y) = layerTest p b X := by
    unfold layerTest
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Cut.inside_formula r _ (hi a).2.1,ite_eq_left (hi a).1]
  have hr (X Y : Ω) : layerTest q b (Cut.glue r X Y) = layerTest p b Y := by
    unfold layerTest
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Cut.inside_formula r _ (hi a).2.2.2,ite_eq_right (hi a).2.2.1,
      show Cut.turn r (q a) = p a from Cut.turn_twice r _]
  have hS : Pos fun X Y ↦ spatial (Cut.glue r X Y) := by
    have h := Cut.products_pos r (fun _ _ ↦ 1) (by intros; rfl)
      (fun _ _ e ↦ by simpa only [one_mul] using face_pos e)
    simpa only [Finset.prod_const_one,one_mul] using h
  change 0 ≤ ∫ X, F X ∂μ₃
  rw [Cut.glued_integral r hc hg]
  simp only [F,hl,hr]
  exact Pos.integral (Pos.mul hS (Pos.self (layer_ct p b)))

def slabMean (p q : Plaquette3D Λ) : ℝ :=
  ∫ X, spatial X * (sqChar p X * sqChar q X) ∂μ₃

private lemma slab_entry (p q : Plaquette3D Λ) :
    0.47053 ^ 2 * sliceTotal + (∫ X, spatial X *
      ((sqChar p X - 0.47053) * (sqChar q X - 0.47053)) ∂μ₃) ≤ slabMean p q := by
  have h (u : Plaquette3D Λ) := (mul_le_mul_of_nonneg_right
    isolated_floor common_probability.1.le).trans (square_lower u)
  have he (X : Ω) : spatial X * ((sqChar p X - 0.47053) * (sqChar q X - 0.47053)) =
      spatial X * (sqChar p X * sqChar q X) - 0.47053 * (spatial X * sqChar p X) -
      0.47053 * (spatial X * sqChar q X) + 0.47053 ^ 2 * spatial X := by ring
  have ha : Integrable (fun X ↦ spatial X * (sqChar p X * sqChar q X)) μ₃ :=
    cInt μ₃ (sp_ct.1.mul ((continuous_sqChar p).mul (continuous_sqChar q)))
  have hb (u : Plaquette3D Λ) :
      Integrable (fun X ↦ 0.47053 * (spatial X * sqChar u X)) μ₃ :=
    (cInt μ₃ (sp_ct.1.mul (continuous_sqChar u))).const_mul _
  simp_rw [he]
  rw [integral_add
    (f := fun X ↦ spatial X * (sqChar p X * sqChar q X) -
      0.47053 * (spatial X * sqChar p X) - 0.47053 * (spatial X * sqChar q X))
    (g := fun X ↦ 0.47053 ^ 2 * spatial X)
    ((ha.sub (hb p)).sub (hb q)) ((cInt μ₃ sp_ct.1).const_mul _),
    integral_sub (f := fun X ↦ spatial X * (sqChar p X * sqChar q X) -
      0.47053 * (spatial X * sqChar p X)) (ha.sub (hb p)) (hb q), integral_sub ha (hb p)]
  simp only [integral_const_mul,slabMean]
  change _ + (_ - _ - _ + 0.47053 ^ 2 * sliceTotal) ≤ _
  unfold sliceTotal
  linarith only [h p,h q]

set_option maxHeartbeats 1400000 in
-- Collect the two ordered half sums after subtracting their common expectation.
theorem slab_sum {I : Type} [Fintype I] (i : Fin 3) (c : ℤ₄) (p : I → Plaquette3D Λ)
    (hp : ∀ a, west i c (p a)) :
    (∑ _a : I, ∑ _b : I, (0.47053:ℝ) ^ 2 * sliceTotal) ≤
      ∑ a, ∑ b, slabMean (p a) (oppositeFace i c (p b)) := by
  let q := fun a ↦ oppositeFace i c (p a)
  let G := fun a b X ↦ spatial X * ((sqChar (p a) X - 0.47053) * (sqChar (q b) X - 0.47053))
  have hG (a b) : Continuous (G a b) := sp_ct.1.mul
    (((continuous_sqChar _).sub continuous_const).mul ((continuous_sqChar _).sub continuous_const))
  have h : 0 ≤ ∑ a, ∑ b, ∫ X, G a b X ∂μ₃ := by
    simp_rw [← integral_finsetSum _ (fun b _ ↦ cInt μ₃ (hG _ b))]
    rw [← integral_finsetSum _ (fun a _ ↦ cInt μ₃ (continuous_finsetSum _ fun b _ ↦ hG a b))]
    refine (slab_test i c p hp 0.47053).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
    simp only [G,q,Finset.mul_sum]
  refine (le_add_of_nonneg_right h).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ ↦ slab_entry (p a) (q b)

theorem west_iff (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) :
    west i c p ↔ (p.1 i - c = 3 ∨
      (p.2.1.1 ≠ i ∧ p.2.1.2 ≠ i) ∧ p.1 i - c = 0) := by
  simp only [west,Cut.onWest,Cut.axial,Cut.time,not_or]

theorem opposite_west (i : Fin 3) (c : ℤ₄) (p : Plaquette3D Λ) (hp : west i c p) :
    west i (c+2) (oppositeFace i c p) := by
  let r : Cut := Cut.mk i c
  let q := Cut.turn r p
  have hh : Cut.onWest r (Cut.turn r q) := by
    rw [show Cut.turn r q = p from Cut.turn_twice r _]
    exact hp
  have hx := (Cut.turned_west r q).mp hh
  have ht : ∀ t : ℤ₄, t ≠ 3 → ¬ (t = 0 ∨ t = 2) → t-2 = 3 := by decide
  have hf : ∀ t : ℤ₄, t ≠ 3 → t ≠ 0 → t-2 = 3 ∨ t-2 = 0 := by decide
  have h₃ : Cut.time r q.1 ≠ 3 := fun h ↦ hx.1 (Or.inl h)
  change west i (c+2) q
  rw [west_iff,← sub_sub]
  by_cases ha : Cut.axial r q
  · exact Or.inl (ht _ h₃ (fun h ↦ hx.2 ⟨ha,h⟩))
  · rcases hf _ h₃ (fun h ↦ hx.1 (Or.inr ⟨ha,h⟩)) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨not_or.mp ha,h⟩

/-! ## Project the two disjoint face supports before the common field integral -/

def paste (D : Bits) (X Y : Ω) : Ω := fun e ↦ if D e then Y e else X e

def outside (D : Bits) (m : Pattern) : Prop := ∀ e, D e = true → m e = 0

/-- A held link has zero index in a free assignment. -/
def inside (D : Bits) (m : Pattern) : Prop := ∀ e, D e = false → m e = 0

def joinIndex (D : Bits) (r n : Pattern) : Pattern :=
  fun e ↦ if D e then n e else r e

theorem joined_weight {D : Bits} {r n : Pattern} (hr : outside D r) (hn : inside D n) :
    assignmentWeight (joinIndex D r n) = assignmentWeight r * assignmentWeight n := by
  unfold assignmentWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : D e
  · simp only [joinIndex,h, Bool.false_eq_true, ↓reduceIte,hn e h,scalar_eigen,mul_one]
  · simp only [joinIndex,h, ↓reduceIte,hr e h,scalar_eigen,one_mul]

theorem joined_kernel {D : Bits} {r n : Pattern} (hr : outside D r) (hn : inside D n)
    (W Y X : Ω) :
    blockKernel (joinIndex D r n) (paste D W Y) X =
      blockKernel r W X * blockKernel n Y X := by
  unfold blockKernel
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : D e
  · simp [joinIndex,paste,h,oneSpin,hn e h,spinChar_zero]
  · simp [joinIndex,paste,h,oneSpin,hr e h,spinChar_zero]

def separate (r n : Pattern) : Prop := ∃ c : Site3D Λ → Bool,
    (∀ e, r e ≠ 0 → c e.1 = true ∧ c (shiftSite3D e.1 e.2) = true) ∧
    (∀ e, n e ≠ 0 → c e.1 = false ∧ c (shiftSite3D e.1 e.2) = false)

set_option maxHeartbeats 2600000 in
-- Factor both the link product and the vertex average across disjoint sectors.
/-- Average only the site rotations on the retained support. The full
centered source is invariant under each of these rotations. -/
theorem separated_projection {D : Bits} {r n : Pattern} (hr : outside D r)
    (hn : inside D n) (hv : separate r n) {φ : Ω → ℝ} (hφ : Continuous φ)
    (hinv : ∀ (τ : Γ) X, φ (gauge3D τ X) = φ X) (W Y : Ω) :
    readBlock φ (joinIndex D r n) (paste D W Y) =
    readBlock (fun X ↦ φ X * physicalBlock r W X) n Y := by
  obtain ⟨c,hrc,hnc⟩ := hv
  let g := fun X ↦ φ X * blockKernel n Y X
  have hg : Continuous g :=
    hφ.mul
      (block_slice_ct n Y)
  have ha (τ : Γ) : readBlock g r (gauge3D τ W) = readBlock g r W := by
    let σ : Γ := fun z ↦ if c z then τ z else 1
    have h₁ (X : Ω) : blockKernel r (gauge3D τ W) X = blockKernel r (gauge3D σ W) X := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : r e = 0
      · simp [he,oneSpin,spinChar_zero]
      · obtain ⟨h₁,h₂⟩ := hrc e he
        simp [gauge3D,σ,h₁,h₂]
    have h₂ (X : Ω) : blockKernel n Y (gauge3D σ⁻¹ X) = blockKernel n Y X := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : n e = 0
      · simp [he,oneSpin,spinChar_zero]
      · obtain ⟨h₁,h₂⟩ := hnc e he
        simp [gauge3D,σ,h₁,h₂]
    let tr := (gaugeHomeomorph3D SU2Group (M := Λ) σ⁻¹).toMeasurableEquiv
    have hm : MeasurePreserving tr μ₃ μ₃ := measurePreserving_gauge3D SU2Group σ⁻¹
    unfold readBlock
    rw [← hm.integral_comp' (fun X ↦ blockKernel r W X * g X)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    change blockKernel r (gauge3D τ W) X * g X =
      blockKernel r W (gauge3D σ⁻¹ X) * g (gauge3D σ⁻¹ X)
    unfold g
    rw [h₁,reflect_spin,block_symm r _ W,hinv,h₂]
  calc
    _ = readBlock g r W := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only [g]
      rw [joined_kernel hr hn]
      ring
    _ = ∫ X, physicalBlock r W X * g X ∂μ₃ := by
      rw [averaged_read r W hg]
      simp_rw [ha]
      simp
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only [g]
      ring

def squareIndex (p : P) := walkPattern (Sum.inl p)

set_option maxHeartbeats 2000000 in
-- Factor the projected two-face trial and integrate both copies of its character.
theorem two_face_trial {D : Bits} (p q : P) (ho : outside D (squareIndex p))
    (hi : inside D (squareIndex q)) (hv : separate (squareIndex p) (squareIndex q)) :
    let m := joinIndex D (squareIndex p) (squareIndex q)
    assignmentWeight m * trialGain m spatial = fundamental ^ 8 * slabMean p q ^ 2 := by
  let m := joinIndex D (squareIndex p) (squareIndex q)
  have hw : assignmentWeight m = fundamental ^ 8 := by
    rw [show m = joinIndex D (squareIndex p) (squareIndex q) from rfl,
      joined_weight ho hi,squareIndex,squareIndex,assignmentWeight_walk,assignmentWeight_walk]
    ring
  have h (T : Ω) : readBlock spatial m T = sqChar p T * sqChar q T * slabMean p q := by
    have hs := separated_projection ho hi hv sp_ct.1 spatial_gauge T T
    have ht : paste D T T = T := by
      funext e
      cases he : D e <;> simp [paste,he]
    rw [ht] at hs
    have hI (τ : Γ) (X : Ω) :
        spatial (gauge3D τ X) * physicalBlock (squareIndex p) T (gauge3D τ X) =
          spatial X * physicalBlock (squareIndex p) T X := by
      rw [spatial_gauge,physical_symmetric,physical_invariant,physical_symmetric]
    refine hs.trans ?_
    rw [← on_invariant_source _ _ (g := fun X ↦ spatial X * physicalBlock (squareIndex p) T X)
      (sp_ct.1.mul (physical_col _ _)) hI]
    have he (X : Ω) : spatial X * physicalBlock (squareIndex p) T X *
        physicalBlock (squareIndex q) T X =
        sqChar p T * sqChar q T * (spatial X * (sqChar p X * sqChar q X)) := by
      rw [squareIndex,squareIndex,physicalBlock_walk,physicalBlock_walk]
      change spatial X * (sqChar p T * sqChar p X) * (sqChar q T * sqChar q X) = _
      ring
    change (∫ X, spatial X * physicalBlock (squareIndex p) T X *
      physicalBlock (squareIndex q) T X ∂μ₃) = _
    simp_rw [he,integral_const_mul,slabMean]
  have hz : (∫ X, spatial X * readBlock spatial m X ∂μ₃) = slabMean p q ^ 2 := by
    simp_rw [h, ← mul_assoc (spatial _) (_ * _) _,integral_mul_const]
    exact (sq _).symm
  have ht : (∫ X, readBlock spatial m X * readBlock spatial m X ∂μ₃) =
      ∫ X, spatial X * readBlock spatial m X ∂μ₃ := by
    rw [read_inner sp_ct.1,ite_eq_left rfl]
  change assignmentWeight m * trialGain m spatial = fundamental ^ 8 * slabMean p q ^ 2
  rw [hw,trialGain,ht,hz,two_mul,add_sub_cancel_right,max_eq_right (sq_nonneg _)]

private lemma square_card : squareTrials.card = 192 := by
  rw [squareTrials,Finset.card_map,Finset.card_univ,card_plaquettes_side_four]

private lemma square_value {m : Pattern} (hm : m ∈ squareTrials) :
    labelDegree m = 4 ∧ 0.23526^4 * (0.47053 * sliceTotal)^2 ≤
      assignmentWeight m * trialGain m spatial := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hm
  refine ⟨labelDegree_walk (Sum.inl p),?_⟩
  change _ ≤ assignmentWeight (walkPattern (Sum.inl p)) *
    trialGain (walkPattern (Sum.inl p)) spatial
  rw [assignmentWeight_walk,trialGain_walk]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 4)
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) common_probability.1.le)
      ((mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans
        (square_lower p)) 2) (sq_nonneg _) (by positivity)

/-! ## The finite transfer assignment counted by the cut tests -/

abbrev Plane := {ab : Fin 3 × Fin 3 // ab.1 < ab.2}
abbrev Split := Fin 3 × Bool
abbrev Side := Fin 3 × R

def left (s : Split) : Side := (s.1,if s.2 then 1 else 0)
def swap (d : Side) : Side := (d.1,d.2+2)

def half (d : Side) : Finset P :=
  Finset.univ.filter fun p ↦ p.1 d.1 - d.2 = 3 ∨
    (p.2.1.1 ≠ d.1 ∧ p.2.1.2 ≠ d.1) ∧ p.1 d.1 - d.2 = 0

theorem mem_half (p : P) (d : Side) : p ∈ half d ↔ west d.1 d.2 p := by
  simp only [half,Finset.mem_filter,Finset.mem_univ,true_and,west_iff]

private def accepts (d : Side) (a : Plane) (j : Fin 3) (t : R) : Prop :=
  j ≠ d.1 ∨ t - d.2 = 3 ∨ (a.1.1 ≠ d.1 ∧ a.1.2 ≠ d.1) ∧ t - d.2 = 0

private instance (d : Side) (a : Plane) (j : Fin 3) (t : R) :
    Decidable (accepts d a j t) := by unfold accepts; infer_instance

private def coords (d b : Side) (a : Plane) (j : Fin 3) :=
  Finset.univ.filter fun t : R ↦ accepts d a j t ∧ accepts b a j t

private lemma accepts_all (d : Side) (x : V) (a : Plane) :
    (∀ j, accepts d a j (x j)) ↔ (x,a) ∈ half d := by
  rw [mem_half,west_iff]
  constructor
  · intro h
    exact (h d.1).resolve_left (not_not.mpr rfl)
  · intro h j
    by_cases hj : j = d.1
    · subst j
      exact Or.inr h
    · exact Or.inl hj

private lemma box_count (d b : Side) :
    (half d ∩ half b).card = ∑ a : Plane, ∏ j : Fin 3, (coords d b a j).card := by
  let f := fun a : Plane ↦ Fintype.piFinset (δ := fun _ : Fin 3 ↦ R) (coords d b a)
  have he (a : Plane) (x : V) :
      x ∈ f a ↔ (x,a) ∈ half d ∩ half b := by
    simp only [f,Fintype.mem_piFinset,coords,Finset.mem_filter,Finset.mem_univ,
      true_and,forall_and,accepts_all,Finset.mem_inter]
  let B : Finset (Σ _a : Plane, V) := Finset.univ.sigma f
  let T : (Σ _a : Plane, V) → P := fun z ↦ (z.2,z.1)
  have hin : Function.Injective T := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain ⟨rfl,rfl⟩ : x = y ∧ a = b := Prod.mk.inj h
    rfl
  have him : B.image T = half d ∩ half b := by
    ext ⟨x,a⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨c,y⟩,hc,ht⟩
      obtain ⟨rfl,rfl⟩ : y = x ∧ c = a := Prod.mk.inj ht
      exact (he _ _).mp (Finset.mem_sigma.mp hc).2
    · intro h
      exact ⟨⟨a,x⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,(he _ _).mpr h⟩,rfl⟩
  rw [← him,Finset.card_image_of_injective B hin]
  simp only [B,f,Finset.card_sigma,Fintype.card_piFinset]

private def overlaps (d b : Side) :=
  ∑ a : Plane, ∏ j : Fin 3, (coords d b a j).card

set_option maxHeartbeats 5000000 in
-- The finite decision checks all periodic axis pairs by kernel reduction.
private lemma four_axis_table :
    ∀ d b : Side, overlaps d b =
      if d.1 ≠ b.1 then 20 else if d.2 = b.2 then 64 else
        if b.2 = d.2 + 2 then 0 else 16 := by
  decide +kernel

theorem contacts (d b : Side) :
    (half d ∩ half b).card =
      if d.1 ≠ b.1 then 20 else if d.2 = b.2 then 64 else
        if b.2 = d.2 + 2 then 0 else 16 :=
  (box_count d b).trans (four_axis_table d b)

theorem half_card (d : Side) : (half d).card = 64 := by
  simpa using contacts d d

private def westAt (d : Side) (x : V) : Bool :=
  decide (x d.1 - d.2 = 3 ∨ x d.1 - d.2 = 0)

private def mask (d : Side) : Bits := fun e ↦ !(westAt d e.1)

private lemma step_at (d : Side) (x : V) (j : Fin 3) :
    shiftSite3D x j d.1 - d.2 = x d.1 - d.2 + (if j = d.1 then 1 else 0) := by
  by_cases h : j = d.1
  · subst j
    simp only [shiftSite3D,Function.update_self]
    simpa only [ite_true] using add_sub_right_comm (x d.1) (1:R) d.2
  · simp [shiftSite3D,Function.update_of_ne (Ne.symm h),h]

private lemma endpoint_side {d : Side} {p : P} (hp : p ∈ half d)
    {e : E} (he : e ∈ sqLinks p) :
    westAt d e.1 = true ∧ westAt d (shiftSite3D e.1 e.2) = true := by
  have h := (west_iff _ _ _).mp ((mem_half p d).mp hp)
  have hbase : westAt d p.1 = true := decide_eq_true (h.imp_right And.right)
  have hs (i : Fin 3) (hi : i = p.2.1.1 ∨ i = p.2.1.2) :
      westAt d (shiftSite3D p.1 i) = true := by
    unfold westAt
    simp only [step_at,decide_eq_true_eq]
    rcases h with ht|⟨⟨h₁,h₂⟩,ht⟩
    · rw [ht]
      split
      · exact Or.inr (by decide : (3:R) + 1 = 0)
      · exact Or.inl (add_zero _)
    · have hn : i ≠ d.1 := by rcases hi with rfl|rfl <;> assumption
      simp [hn,ht]
  have hh (i j : Fin 3) (hij : i ≠ j) (hi : i = p.2.1.1 ∨ i = p.2.1.2)
      (hj : j = p.2.1.1 ∨ j = p.2.1.2) :
      westAt d (shiftSite3D (shiftSite3D p.1 i) j) = true := by
    by_cases hu : j = d.1
    · have hn : i ≠ d.1 := fun h' ↦ hij (h'.trans hu.symm)
      simpa only [westAt,step_at,ite_eq_right hn,add_zero] using hs j hj
    · simpa only [westAt,step_at,ite_eq_right hu,add_zero] using hs i hi
  have hd := ne_of_lt p.2.2
  rcases mem_sqLinks.mp he with rfl|rfl|rfl|rfl
  · exact ⟨hbase,hs _ (Or.inl rfl)⟩
  · exact ⟨hs _ (Or.inl rfl),hh _ _ hd (Or.inl rfl) (Or.inr rfl)⟩
  · exact ⟨hs _ (Or.inr rfl),hh _ _ hd.symm (Or.inr rfl) (Or.inl rfl)⟩
  · exact ⟨hbase,hs _ (Or.inr rfl)⟩

private lemma opposite_at (d : Side) (x : V) :
    westAt (swap d) x = !westAt d x := by
  have h : ∀ u : R, decide (u-2 = 3 ∨ u-2 = 0) = !decide (u = 3 ∨ u = 0) := by decide
  simpa only [westAt,swap,← sub_sub] using h (x d.1 - d.2)

private lemma square_binary (p : P) : binary (sqLinks p) = squareIndex p := by
  funext e
  apply Fin.ext
  by_cases h : e ∈ sqLinks p
  · rw [binary,ite_eq_left h]
    exact (walkJ_val_of_mem (N := 11) (w := Sum.inl p) h).symm
  · rw [binary,ite_eq_right h]
    exact (walkJ_val_of_not_mem (N := 11) (w := Sum.inl p) h).symm

private lemma card_links (p : P) : (sqLinks p).card = 4 := by
  rw [← binary_degree,square_binary]
  exact labelDegree_walk _

def jointIndex (p q : P) := binary (sqLinks p ∪ sqLinks q)

private lemma joint_comm (p q : P) : jointIndex p q = jointIndex q p := by
  rw [jointIndex,jointIndex,Finset.union_comm]

private lemma separated {d : Side} {p q : P} (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    outside (mask d) (squareIndex p) ∧ inside (mask d) (squareIndex q) ∧
    separate (squareIndex p) (squareIndex q) ∧
    jointIndex p q = joinIndex (mask d) (squareIndex p) (squareIndex q) := by
  have hl (e) (h : e ∈ sqLinks p) := endpoint_side hp h
  have hr (e) (h : e ∈ sqLinks q) : westAt d e.1 = false ∧
      westAt d (shiftSite3D e.1 e.2) = false := by
    simpa [opposite_at] using endpoint_side hq h
  rw [← square_binary,← square_binary]
  refine ⟨?_,?_,⟨westAt d,?_,?_⟩,?_⟩
  · intro e he
    have h : e ∉ sqLinks p := fun hx ↦ by simp [mask,(hl e hx).1] at he
    simp [binary,h]
  · intro e he
    have h : e ∉ sqLinks q := fun hx ↦ by simp [mask,(hr e hx).1] at he
    simp [binary,h]
  · intro e h
    exact hl e (by by_contra h'; simp [binary,h'] at h)
  · intro e h
    exact hr e (by by_contra h'; simp [binary,h'] at h)
  · funext e
    cases h : westAt d e.1
    · have he : e ∉ sqLinks p := fun hx ↦ by have := (hl e hx).1; simp [h] at this
      simp [jointIndex,joinIndex,binary,mask,h,he]
    · have he : e ∉ sqLinks q := fun hx ↦ by have := (hr e hx).1; simp [h] at this
      simp [jointIndex,joinIndex,binary,mask,h,he]

private lemma east_side {d : Side} {q : P} (hq : q ∈ half (swap d)) {e : E}
    (h : e ∈ sqLinks q) : westAt d e.1 = false ∧ westAt d (shiftSite3D e.1 e.2) = false := by
  simpa [opposite_at] using endpoint_side hq h

private lemma different {d : Side} {p q : P} (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    Disjoint (sqLinks p) (sqLinks q) := by
  refine Finset.disjoint_left.mpr fun e he hf ↦ ?_
  exact (by decide : true ≠ false) ((endpoint_side hp he).1.symm.trans (east_side hq hf).1)

theorem joint_eight {d : Side} {p q : P} (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    labelDegree (jointIndex p q) = 8 := by
  rw [jointIndex,binary_degree,Finset.card_union_of_disjoint (different hp hq),
    card_links,card_links]

theorem joint_gain {d : Side} {p q : P} (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    assignmentWeight (jointIndex p q) * trialGain (jointIndex p q) spatial =
      fundamental ^ 8 * slabMean p q ^ 2 := by
  obtain ⟨ho,hi,hs,he⟩ := separated hp hq
  rw [he]
  exact two_face_trial p q ho hi hs

private lemma contained {d : Side} {p q t : P}
    (hp : p ∈ half d) (hq : q ∈ half (swap d))
    (h : sqLinks t ⊆ sqLinks p ∪ sqLinks q) : t = p ∨ t = q := by
  have he (e : E) (ht : e ∈ sqLinks t) :
      westAt d e.1 = westAt d (shiftSite3D e.1 e.2) := by
    rcases Finset.mem_union.mp (h ht) with h₁ | h₂
    · exact (endpoint_side hp h₁).1.trans (endpoint_side hp h₁).2.symm
    · exact (east_side hq h₂).1.trans (east_side hq h₂).2.symm
  have h₁ := he (t.1,t.2.1.1) (mem_sqLinks.mpr (Or.inl rfl))
  have h₂ := he (t.1,t.2.1.2) (mem_sqLinks.mpr (Or.inr (Or.inr (Or.inr rfl))))
  have ht (e : E) (hx : e ∈ sqLinks t) : westAt d t.1 = westAt d e.1 := by
    rcases mem_sqLinks.mp hx with rfl | rfl | rfl | rfl
    · rfl
    · exact h₁
    · exact h₂
    · rfl
  have finish (a : P) (ha : sqLinks t ⊆ sqLinks a) : t = a := by
    have hta := Finset.eq_of_subset_of_card_le ha (by rw [card_links,card_links])
    exact sqLinks_injective fun _ ↦ by rw [hta]
  cases hc : westAt d t.1
  · refine Or.inr (finish q (fun e he ↦ (Finset.mem_union.mp (h he)).resolve_left ?_))
    intro hx
    exact Bool.false_ne_true (hc.symm.trans ((ht e he).trans (endpoint_side hp hx).1))
  · refine Or.inl (finish p (fun e he ↦ (Finset.mem_union.mp (h he)).resolve_right ?_))
    intro hx
    exact (by decide : true ≠ false) (hc.symm.trans ((ht e he).trans (east_side hq hx).1))

/-- Each assignment has only the two presentations given by reversal,
even if another direction is used for the split. -/
theorem unordered {d b : Side} {p q a c : P}
    (hp : p ∈ half d) (hq : q ∈ half (swap d))
    (ha : a ∈ half b) (hc : c ∈ half (swap b))
    (h : jointIndex p q = jointIndex a c) :
    (p = a ∧ q = c) ∨ (p = c ∧ q = a) := by
  have he := congrArg support h
  rw [jointIndex,jointIndex,binary_support,binary_support] at he
  have h₁ := contained ha hc (show sqLinks p ⊆ sqLinks a ∪ sqLinks c by
    rw [← he]; exact Finset.subset_union_left)
  have h₂ := contained ha hc (show sqLinks q ⊆ sqLinks a ∪ sqLinks c by
    rw [← he]; exact Finset.subset_union_right)
  have hne : p ≠ q := by
    rintro rfl
    have hx := different hp hq
    exact Finset.disjoint_left.mp hx (mem_sqLinks.mpr (Or.inl rfl))
      (mem_sqLinks.mpr (Or.inl rfl))
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> simp_all only [ne_eq, not_true_eq_false,
    true_and, false_and, true_or, or_true]

private def pairMap (t : P × P) := jointIndex t.1 t.2

def panel (d : Side) := ((half d) ×ˢ (half (swap d))).image pairMap

private lemma panel_pair {d : Side} {m : Pattern} (h : m ∈ panel d) :
    ∃ p ∈ half d, ∃ q ∈ half (swap d), jointIndex p q = m := by
  obtain ⟨⟨p,q⟩,hmem,rfl⟩ := Finset.mem_image.mp h
  exact ⟨p,(Finset.mem_product.mp hmem).1,q,(Finset.mem_product.mp hmem).2,rfl⟩

private lemma opposite_disjoint (d : Side) : Disjoint (half d) (half (swap d)) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero,contacts]
  simpa [swap] using (by decide : (2:R) ≠ 0)


theorem panel_size (d : Side) : (panel d).card = 4096 := by
  have hi : Set.InjOn pairMap ↑(half d ×ˢ half (swap d)) := by
    rintro ⟨p,q⟩ hpq ⟨a,b⟩ hab he
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    rcases unordered hp hq ha hb he with h|h
    · exact Prod.ext h.1 h.2
    · exact (Finset.disjoint_left.mp (opposite_disjoint d) hp (h.1.symm ▸ hb)).elim
  rw [panel,Finset.card_image_iff.mpr hi,Finset.card_product,half_card,half_card]

theorem panel_overlap (d b : Side) :
    (panel d ∩ panel b).card ≤
      (half d ∩ half b).card * (half (swap d) ∩ half (swap b)).card +
      (half d ∩ half (swap b)).card * (half (swap d) ∩ half b).card := by
  let U := (half d ∩ half b) ×ˢ (half (swap d) ∩ half (swap b))
  let T := (half d ∩ half (swap b)) ×ˢ (half (swap d) ∩ half b)
  have hs : panel d ∩ panel b ⊆ (U ∪ T).image pairMap := by
    intro m hm
    obtain ⟨hd,hb⟩ := Finset.mem_inter.mp hm
    obtain ⟨p,hp,q,hq,he⟩ := panel_pair hd
    obtain ⟨a,ha,c,hc,hf⟩ := panel_pair hb
    refine Finset.mem_image.mpr ⟨(p,q),?_,he⟩
    rcases unordered hp hq ha hc (he.trans hf.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hp,ha⟩,Finset.mem_inter.mpr ⟨hq,hc⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hp,hc⟩,Finset.mem_inter.mpr ⟨hq,ha⟩⟩)
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans
    ((Finset.card_union_le U T).trans ?_))
  simp [U,T,Finset.card_product]

def trials : Finset Pattern := Finset.univ.biUnion fun s : Split ↦ panel (left s)

def hits (m : Pattern) : ℝ :=
  ∑ s : Split, if m ∈ panel (left s) then (1:ℝ) else 0

private def num (d b : Side) : ℕ :=
  if d.1 ≠ b.1 then 20 else if d.2 = b.2 then 64 else if b.2 = d.2 + 2 then 0 else 16

private lemma finite_total :
    (∑ s : Split, ∑ t : Split,
      (num (left s) (left t) * num (swap (left s)) (swap (left t)) +
       num (left s) (swap (left t)) * num (swap (left s)) (left t))) = 46848 := by
  decide +kernel

private lemma panel_sub (s : Split) : panel (left s) ⊆ trials :=
  fun _ hm ↦ Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hm⟩

private lemma weighted_sum (g : Pattern → ℝ) :
    (∑ m ∈ trials, hits m * g m) = ∑ s : Split, ∑ m ∈ panel (left s), g m := by
  simp only [hits,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have he : trials.filter (fun m ↦ m ∈ panel (left s)) = panel (left s) := by
    ext m
    exact Finset.mem_filter.trans ⟨And.right,fun h ↦ ⟨panel_sub s h,h⟩⟩
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,he]

theorem hits_sum : (∑ m ∈ trials, hits m) = 24576 := by
  have h := weighted_sum (fun _ ↦ 1)
  norm_num [panel_size, Split,Fintype.card_prod] at h
  exact h

/-- The count of ordered pairs of witnesses for one and the same
unordered spin assignment. Only an upper bound is needed. -/
theorem hits_square : (∑ m ∈ trials, hits m ^ 2) ≤ 46848 := by
  simp only [sq]
  rw [weighted_sum]
  have hsum : (∑ s : Split, ∑ m ∈ panel (left s), hits m) =
      ∑ s : Split, ∑ t : Split, ((panel (left s) ∩ panel (left t)).card : ℝ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold hits
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter]
  rw [hsum]
  have hr : (46848:ℝ) = ((46848:ℕ) : ℝ) := by norm_num
  rw [hr]
  rw [← finite_total]
  simp only [Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  have hn := panel_overlap (left s) (left t)
  simp only [contacts] at hn
  unfold num
  exact Nat.cast_le.mpr hn

def value (m : Pattern) := assignmentWeight m * trialGain m spatial

private lemma value_nn (m : Pattern) : 0 ≤ value m :=
  mul_nonneg (assignmentWeight_nn m) (le_max_left _ _)

private lemma right_place (d : Side) (p : ↥(half d)) :
    oppositeFace d.1 d.2 p.val ∈ half (swap d) :=
  (mem_half _ _).mpr (opposite_west _ _ p.val ((mem_half _ _).mp p.property))

private def takePair (d : Side) (z : ↥(half d) × ↥(half d)) : Pattern :=
  jointIndex z.1.val (oppositeFace d.1 d.2 z.2.val)

private lemma take_inj (d : Side) : Function.Injective (takePair d) := by
  rintro ⟨a,b⟩ ⟨i,j⟩ h
  rcases unordered a.property (right_place d b) i.property (right_place d j) h with
    ⟨h₁,h₂⟩|⟨h₁,_⟩
  · exact Prod.ext (Subtype.ext h₁) (Subtype.ext ((opposite_twice _ _).injective h₂))
  · exact (Finset.disjoint_left.mp (opposite_disjoint d) a.property
      (h₁.symm ▸ right_place d j)).elim

def unitTest : ℝ := 0.23526^4 * (0.47053^2 * sliceTotal)

private lemma signal (d : Side) :
    4096 * unitTest ≤ ∑ m ∈ panel d, Real.sqrt (value m) := by
  let f := (⟨takePair d,take_inj d⟩ : (↥(half d) × ↥(half d)) ↪ Pattern)
  have hs : Finset.univ.map f ⊆ panel d := by
    intro m hm
    obtain ⟨⟨p,q⟩,_,rfl⟩ := Finset.mem_map.mp hm
    exact Finset.mem_image.mpr ⟨(p.val,oppositeFace d.1 d.2 q.val),
      Finset.mem_product.mpr ⟨p.property,right_place d q⟩,rfl⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Real.sqrt_nonneg _))
  rw [Finset.sum_map,Fintype.sum_prod_type]
  have ha := slab_sum d.1 d.2 (fun p : ↥(half d) ↦ p.val)
    (fun p ↦ (mem_half _ _).mp p.property)
  have hc : Fintype.card ↥(half d) = 64 := by rw [Fintype.card_coe,half_card]
  simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at ha
  have h₀ : 0 ≤ sliceTotal := common_probability.1.le
  have h₁ : 0 ≤ fundamental := by linarith only [fundamental_window.1]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left ha (pow_nonneg h₁ 4)) ?_)
  · unfold unitTest
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) fundamental_window.1 4) (by positivity))
    exact le_of_eq (by ring)
  · simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    change _ ≤ Real.sqrt (value (jointIndex a.val (oppositeFace d.1 d.2 b.val)))
    rw [value,joint_gain a.property (right_place d b)]
    apply Real.le_sqrt_of_sq_le
    exact le_of_eq (by ring)

theorem all_six_signal :
    24576 * unitTest ≤ ∑ m ∈ trials, hits m * Real.sqrt (value m) := by
  rw [weighted_sum]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Split)) (fun s _ ↦ signal (left s))
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card Split = 6 by decide]
  push_cast
  ring

theorem all_six_credit :
    (786432/61 : ℝ) * unitTest ^ 2 ≤ ∑ m ∈ trials, value m := by
  have hu : 0 ≤ unitTest := by
    have h₀ : 0 ≤ sliceTotal := common_probability.1.le
    unfold unitTest
    positivity
  have h := (pow_le_pow_left₀ (by positivity) all_six_signal 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq trials hits (fun m ↦ Real.sqrt (value m)))
  simp_rw [Real.sq_sqrt (value_nn _)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hits_square
    (Finset.sum_nonneg (fun m _ ↦ value_nn m)))
  linarith only [h']

/-! ### A pointwise constraint on the same trials

Use the number of separations, not the number of shared crossing cuts.
The latter is used only as a yes/no test on a pair. -/

private def separatedBy (p q : P) (s : Split) : Prop :=
  (p ∈ half (left s) ∧ q ∈ half (swap (left s))) ∨
  (q ∈ half (left s) ∧ p ∈ half (swap (left s)))

private instance (p q : P) (s : Split) : Decidable (separatedBy p q s) := by
  unfold separatedBy
  infer_instance

private def times (p q : P) : ℕ := ∑ s : Split, if separatedBy p q s then 1 else 0

private lemma order_swap (p q : P) : times p q = times q p := by
  unfold times
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  unfold separatedBy
  exact if_congr or_comm rfl rfl


private lemma some_cut {p q : P} (h : 0 < times p q) :
    ∃ s, separatedBy p q s := by
  by_contra! ht
  simp [times, ht] at h

private lemma witness {p q : P} (h : 0 < times p q) :
    ∃ d : Side, p ∈ half d ∧ q ∈ half (swap d) := by
  obtain ⟨s,h|h⟩ := some_cut h
  · exact ⟨left s,h⟩
  · have hs : ∀ d : Side, swap (swap d) = d := by decide +kernel
    exact ⟨swap (left s),h.2,by rw [hs]; exact h.1⟩

private lemma membership {p q : P} (h : 0 < times p q) (s : Split) :
    jointIndex p q ∈ panel (left s) ↔ separatedBy p q s := by
  constructor
  · intro ha
    obtain ⟨d,hp,hq⟩ := witness h
    obtain ⟨a,ha,c,hc,he⟩ := panel_pair ha
    rcases unordered hp hq ha hc he.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨ha,hc⟩
    · exact Or.inr ⟨ha,hc⟩
  · rintro (hv|hv)
    · exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr hv,rfl⟩
    · exact Finset.mem_image.mpr ⟨(q,p),Finset.mem_product.mpr hv,joint_comm q p⟩

private lemma hit_count {p q : P} (h : 0 < times p q) :
    jointIndex p q ∈ trials ∧ hits (jointIndex p q) = (times p q : ℝ) := by
  obtain ⟨s,hs⟩ := some_cut h
  refine ⟨panel_sub s ((membership h s).mpr hs),?_⟩
  simp only [hits,times,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,membership h]

private def active (a : Plane) (j : Fin 3) : Bool := decide (a.1.1 = j ∨ a.1.2 = j)

private def crosses (p q : P) : Bool :=
  decide (∃ j : Fin 3, active p.2 j = true ∧ active q.2 j = true ∧
    (q.1 j - p.1 j = 0 ∨ q.1 j - p.1 j = 2))

private def sameCut (p q : P) := ∃ i c, crossing i c p ∧ crossing i c q

private lemma together (p q : P) : crosses p q = true ↔ sameCut p q := by
  have h₄ : ∀ x y c : R, (x-c = 0 ∨ x-c = 2) → (y-c = 0 ∨ y-c = 2) →
      y-x = 0 ∨ y-x = 2 := by decide +kernel
  simp only [crosses,decide_eq_true_eq,active]
  constructor
  · rintro ⟨j,hp,hq,hs⟩
    exact ⟨j,p.1 j,⟨hp,Or.inl (sub_self _)⟩,hq,hs⟩
  · rintro ⟨j,c,⟨hp,ha⟩,hq,hb⟩
    exact ⟨j,hp,hq,h₄ _ _ _ ha hb⟩

def crossRows (k : ℕ) (b : Bool) : Finset (P × P) :=
  Finset.univ.filter fun z ↦ times z.1 z.2 = k ∧ crosses z.1 z.2 = b

def crossTrials (k : ℕ) (b : Bool) : Finset Pattern := (crossRows k b).image pairMap

private lemma cross_twice (k : ℕ) (b : Bool) (hk : 0 < k) :
    (crossRows k b).card = (crossTrials k b).card * 2 := by
  have fiber (m) (h : m ∈ crossTrials k b) :
      ((crossRows k b).filter fun a ↦ pairMap a = m).card = 2 := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hpq).2
    obtain ⟨d,hp,hq⟩ := witness (p := p) (q := q) (h₁.symm ▸ hk)
    have hne : (p,q) ≠ (q,p) := by
      intro he
      exact Finset.disjoint_left.mp (opposite_disjoint d) hp ((Prod.mk.inj he).1.symm ▸ hq)
    have hrev : crosses q p = crosses p q := by
      apply Bool.eq_iff_iff.mpr
      rw [together,together]
      exact ⟨fun ⟨i,c,hg,hh⟩ ↦ ⟨i,c,hh,hg⟩,fun ⟨i,c,hg,hh⟩ ↦ ⟨i,c,hh,hg⟩⟩
    have eq : ((crossRows k b).filter fun a ↦ pairMap a = pairMap (p,q)) = {(p,q),(q,p)} := by
      ext ⟨a,c⟩
      constructor
      · intro ha
        obtain ⟨hmem,he⟩ := Finset.mem_filter.mp ha
        have hh : times a c = k := (Finset.mem_filter.mp hmem).2.1
        obtain ⟨u,h₃,h₄⟩ := witness (p := a) (q := c) (by rwa [hh])
        rcases unordered h₃ h₄ hp hq he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact Finset.mem_filter.mpr ⟨hpq,rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (order_swap _ _).trans h₁,hrev.trans h₂⟩,joint_comm _ _⟩
    rw [eq,Finset.card_pair hne]
  rw [Finset.card_eq_sum_card_image pairMap (crossRows k b)]
  exact (Finset.sum_congr (rfl : (crossRows k b).image pairMap = crossTrials k b) fiber).trans (by
    rw [Finset.sum_const,smul_eq_mul]; rfl)

private def sideTest (a : Bool) (x c : R) : Bool :=
  decide (x-c = 3 ∨ a = false ∧ x-c = 0)

private def axisHits (a b : Bool) (x y : R) : ℕ :=
  ∑ u : Bool,
    let c : R := if u then 1 else 0
    if (sideTest a x c ∧ sideTest b y (c+2)) ∨
       (sideTest b y c ∧ sideTest a x (c+2)) then 1 else 0

private lemma shift_table :
    ∀ a b x y, axisHits a b x y = axisHits a b 0 (y-x) := by decide +kernel

private def relative (a b : Plane) (z : V) : ℕ × Bool :=
  (∑ j : Fin 3, axisHits (active a j) (active b j) 0 (z j),
    decide (∃ j : Fin 3, active a j = true ∧ active b j = true ∧
      (z j = 0 ∨ z j = 2)))

private lemma relative_profile (x y : V) (a b : Plane) :
    (times (x,a) (y,b), crosses (x,a) (y,b)) = relative a b (y-x) := by
  refine Prod.ext ?_ rfl
  change times (x,a) (y,b) = ∑ j : Fin 3, axisHits (active a j) (active b j) 0 (y j - x j)
  rw [times,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← shift_table,axisHits]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [separatedBy,mem_half,west_iff,left,swap,sideTest,decide_eq_true_eq,active,
    decide_eq_false_iff_not,not_or]

private def histogram (k : ℕ) (w : Bool) : ℕ :=
  ∑ a : Plane, ∑ z : V, ∑ b : Plane, if relative a b z = (k,w) then 1 else 0

private lemma translate (k : ℕ) (w : Bool) :
    (crossRows k w).card = 64 * histogram k w := by
  have hs : Fintype.card V = 64 := by
    simp [Site3D,Fintype.card_pi,ZMod.card]
  rw [crossRows,Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  trans ∑ _x : V, histogram k w
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    change (if times (x,a) (y,b) = k ∧ crosses (x,a) (y,b) = w then (1:ℕ) else 0) =
      if relative a b (y-x) = (k,w) then 1 else 0
    simp only [← relative_profile, Prod.mk.injEq]
  · rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,hs]

set_option maxHeartbeats 6000000 in
-- Kernel reduction checks all possible components over the three periodic axes.
private lemma site_table :
    histogram 1 true = 120 ∧ histogram 2 true = 126 ∧
    histogram 3 true = 48 ∧ histogram 4 true = 3 ∧
    histogram 1 false = 120 ∧ histogram 2 false = 60 ∧
    histogram 3 false = 0 ∧ histogram 4 false = 0 := by
  decide +kernel

/-- A face pair has two orders. Either order can have several separating
splits and several shared crossing cuts. The latter need only exist. -/
theorem pattern_table :
    (crossTrials 1 true).card = 3840 ∧ (crossTrials 2 true).card = 4032 ∧
    (crossTrials 3 true).card = 1536 ∧ (crossTrials 4 true).card = 96 ∧
    (crossTrials 1 false).card = 3840 ∧ (crossTrials 2 false).card = 1920 ∧
    (crossTrials 3 false).card = 0 ∧ (crossTrials 4 false).card = 0 := by
  have key (k : ℕ) (b : Bool) (hk : 0 < k) :
      (crossTrials k b).card = 32 * histogram k b := by
    have h := (cross_twice k b hk).symm.trans (translate k b)
    omega
  obtain ⟨a,b,c,d,e,f,g,h⟩ := site_table
  norm_num [key 1 _ (by decide),key 2 _ (by decide),key 3 _ (by decide),key 4 _ (by decide),
    a,b,c,d,e,f,g,h]

/-- The two marks are inserted in the same unshifted product before
dividing by the common partition function. -/
theorem point_floor {k : ℕ} (hk : 0 < k) {m : Pattern} (hm : m ∈ crossTrials k true) :
    m ∈ trials ∧ hits m = (k:ℝ) ∧ unitTest ≤ Real.sqrt (value m) := by
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hpq).2
  have ht : 0 < times p q := lt_of_lt_of_eq hk h₁.symm
  obtain ⟨d,hp,hq⟩ := witness ht
  obtain ⟨i,c,hp',hq'⟩ := (together p q).mp h₂
  have hr : (2 * fundamental)^2 * sliceTotal ≤ slabMean p q := by
    simpa only [slabMean,traceWord,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one] using
        crossing_moment i c [p,q] (by simp [hp',hq'])
  refine ⟨(hit_count ht).1, (hit_count ht).2.trans (congrArg Nat.cast h₁),?_⟩
  change unitTest ≤ Real.sqrt (value (jointIndex p q))
  rw [value,joint_gain hp hq]
  have hq₀ := common_probability.1.le
  have hc := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) isolated_floor 2) hq₀
  have he := mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 4)
    (hc.trans hr) (by positivity) (by positivity)
  refine he.trans (Real.le_sqrt_of_sq_le ?_)
  exact le_of_eq (by ring)

private def slackSq (m : Pattern) :=
  (70 * Real.sqrt (value m) - 33 * hits m * unitTest)^2

private lemma constrained (k : ℕ) (hk : 0 < k) (hu : k ≤ 2) :
    ((crossTrials k true).card : ℝ) * ((70 - 33 * k) * unitTest)^2 ≤
      ∑ m ∈ crossTrials k true, slackSq m := by
  have ht : 0 ≤ unitTest := by
    have h₀ : 0 ≤ sliceTotal := common_probability.1.le
    unfold unitTest
    positivity
  have hl : (k:ℝ) ≤ 2 := by exact_mod_cast hu
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  obtain ⟨_,he,h₁⟩ := point_floor hk hm
  rw [slackSq,he]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hl]) ht) (by linarith only [h₁]) 2

private lemma slack_lower : 5321472 * unitTest^2 ≤ ∑ m ∈ trials, slackSq m := by
  have hd : Disjoint (crossTrials 1 true) (crossTrials 2 true) := by
    refine Finset.disjoint_left.mpr fun m ha hb ↦ ?_
    have h₁ := (point_floor (k := 1) (by decide) ha).2.1
    have h₂ := (point_floor (k := 2) (by decide) hb).2.1
    norm_num at h₁ h₂
    linarith only [h₁,h₂]
  have hs : crossTrials 1 true ∪ crossTrials 2 true ⊆ trials := by
    intro m hm
    rcases Finset.mem_union.mp hm with h|h
    · exact (point_floor (k := 1) (by decide) h).1
    · exact (point_floor (k := 2) (by decide) h).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _))
  rw [Finset.sum_union hd]
  have h := add_le_add (constrained 1 (by decide) (by decide))
    (constrained 2 (by decide) (by decide))
  rw [pattern_table.1,pattern_table.2.1] at h
  push_cast at h
  exact le_trans (le_of_eq (by ring)) h

/-- This uses the shared crossing test just on multiplicities one
and two, where it gives a positive correction to the signed sum. -/
theorem strengthened_credit :
    (969216/70 : ℝ) * unitTest ^ 2 ≤ ∑ m ∈ trials, value m := by
  have hs (m : Pattern) : slackSq m =
      4900 * value m - 4620 * unitTest * (hits m * Real.sqrt (value m)) +
        1089 * unitTest^2 * hits m ^ 2 := by
    unfold slackSq
    rw [sub_sq,mul_pow,Real.sq_sqrt (value_nn m)]
    ring
  have h := slack_lower
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have ht : 0 ≤ unitTest := by
    have h₀ : 0 ≤ sliceTotal := common_probability.1.le
    unfold unitTest
    positivity
  have ha := mul_le_mul_of_nonneg_left all_six_signal ht
  have hb := mul_le_mul_of_nonneg_left hits_square (sq_nonneg unitTest)
  linarith only [h,ha,hb]

theorem trials_eight {m : Pattern} (hm : m ∈ trials) : labelDegree m = 8 := by
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨p,hp,q,hq,rfl⟩ := panel_pair hs
  exact joint_eight hp hq

theorem trials_disjoint : Disjoint squareTrials trials := by
  refine Finset.disjoint_left.mpr fun m h₁ h₂ ↦ ?_
  have h := trials_eight h₂
  rw [(square_value h₁).1] at h
  exact (by decide : (4:ℕ) ≠ 8) h

set_option maxHeartbeats 1800000 in
-- Collect the six signed slab sums after identifying coincidences of projections.
/-- One copy of each spin pattern and one vacuum. All overlap corrections have already been made. -/
theorem firstForm_six_splits :
    vacuum * (1.13658594 * sliceTotal ^ 2) ≤ firstForm := by
  have hn : (0 : Pattern) ∉ squareTrials ∪ trials := by
    intro h
    rcases Finset.mem_union.mp h with ht | ht
    · have hh := (square_value ht).1
      simp [labelDegree] at hh
    · have hh := trials_eight ht
      simp [labelDegree] at hh
  have h := firstForm_trials (squareTrials ∪ trials) (fun _ ↦ spatial) (fun _ ↦ sp_ct.1)
  rw [Finset.erase_eq_of_notMem hn,Finset.sum_union trials_disjoint] at h
  have hl := Finset.sum_le_sum (s := squareTrials) (fun _ hm ↦ (square_value hm).2)
  rw [Finset.sum_const,square_card,nsmul_eq_mul] at hl
  push_cast at hl
  have hu := strengthened_credit
  unfold value unitTest at hu
  refine le_trans (mul_le_mul_of_nonneg_left ?_ vacuum_pos.le) h
  linarith only [hl,hu,sq_nonneg sliceTotal]

theorem full_six_splits :
    (vacuum * sliceTotal)^2 * 1.13658594^2 ≤ fullRoot :=
  full_of_first _ (by norm_num) firstForm_six_splits

/-! ## The gain in the signed difference, with both covariance orders -/

open Aperanton.WilsonHaarContraction4D.OffWalk (otherSquare)
open Aperanton.WilsonHaarContraction4D.PrivateBond (improved_exchange)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (rest restCharge split_price)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)

def surplus : ℝ :=
  fullRoot * sliceTotal ^ 2 - 1.13658594 ^ 2 * (vacuum ^ 2 * sliceTotal ^ 4)

theorem surplus_nn : 0 ≤ surplus := by
  unfold surplus
  linarith only [mul_le_mul_of_nonneg_right full_six_splits (sq_nonneg sliceTotal)]

set_option maxHeartbeats 1800000 in
-- The coefficient multiplies the signed difference before the two squares are separated.
theorem signed_square :
    0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.409 ≤
      1.409 * (vacuum ^ 2 * sliceTotal ^ 4) * (otherSquare - 0.00088477212) := by
  have h := joint_exact 0.409
  have hn : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  unfold unpaid at h
  rw [← selected_price] at h
  unfold surplus
  linarith only [h,hn,signed_full_credit,mul_le_mul_of_nonneg_left selected_bound hn]

private lemma price :
    0.04884517 * (otherSquare - 0.00088477212) ≤
      0.059492 * (StripCover.unpaid - 0.00012736861) := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  have hv := Real.sq_sqrt (show 0 ≤ restCharge + 0.000440711458 by linarith)
  have hu := outside_high_paid
  rw [split_square,split_rest] at hu
  linarith only [PlanarDifference.remaining, hv, hu, diagonal_bound, improved_exchange,
    split_price, sq_nonneg (Real.sqrt (restCharge + 0.000440711458) - 0.029746)]

set_option maxHeartbeats 1800000 in
-- The same side and cutoff as the ordered strip estimate.
theorem signed_slabs :
    0.04884517 * (0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.409) ≤
      0.059492 * 1.409 * (vacuum ^ 2 * sliceTotal ^ 4) * (StripCover.unpaid - 0.00012736861) := by
  refine (mul_le_mul_of_nonneg_left signed_square (by norm_num :
    (0 : ℝ) ≤ 0.04884517)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left price
    (by positivity : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4)]

end
end Aperanton.WilsonHaarContraction4D.AllSlabs
