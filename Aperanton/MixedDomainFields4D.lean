/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Smeared fields on the full mixed Borchers domain

Every channel of JW-1 acts on the same dense subspace. The construction uses
mixedState_cons_adjoint to define each action by its matrix elements against
the dense family of mixed states. This gives the original channel state on the
vacuum, the adjoint relation, Schwartz continuity, translation covariance and
pairwise spacelike commutation on the whole common domain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.MixedDomainFields4D

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelContinuumDischarges4D

noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G} {core : GroundedYangMills4DCore G L}
  (Q : MultiChannelCurvatureFieldSystem4D G L core)

abbrev word (s : ℕ) (β : Fin s → Q.ChannelIdx) (T : SchwartzMap (SpacetimeN s) ℂ) :
    D_borchers Q := ⟨Q.mixedState s β T, mixedState_mem_D_borchers Q s β T⟩

private theorem insert_exists (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ)
    (v : D_borchers Q) :
    ∃ w : D_borchers Q, ∀ r α (S : SchwartzMap (SpacetimeN r) ℂ),
      ⟪Q.mixedState r α S, w.val⟫_ℂ =
      ⟪Q.mixedState (r+1) (Fin.cons γ α) (schwartzCons (schwartzConj4 f) S), v.val⟫_ℂ := by
  induction v using D_borchers_induction Q with
  | hgen s β T =>
    exact ⟨word Q (s+1) (Fin.cons γ β) (schwartzCons f T),
      fun _ α S ↦ mixedState_cons_adjoint Q γ f α β S T⟩
  | hzero => exact ⟨0, fun _ _ _ ↦ by simp⟩
  | hadd x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v+w, fun _ _ _ ↦ by simp only [Submodule.coe_add, inner_add_right, hv, hw]⟩
  | hsmul c x hx =>
    obtain ⟨w, hw⟩ := hx
    exact ⟨c • w, fun _ _ _ ↦ by simp only [SetLike.val_smul, inner_smul_right, hw]⟩

def field (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ) :
    D_borchers Q →ₗ[ℂ] D_borchers Q where
  toFun v := (insert_exists Q γ f v).choose
  map_add' v w := by
    apply Subtype.ext
    apply ext_of_mixedState_inner_eq Q
    intro r α S
    rw [(insert_exists Q γ f (v+w)).choose_spec, Submodule.coe_add, inner_add_right,
      Submodule.coe_add, inner_add_right,
      (insert_exists Q γ f v).choose_spec, (insert_exists Q γ f w).choose_spec]
  map_smul' c v := by
    apply Subtype.ext
    apply ext_of_mixedState_inner_eq Q
    intro r α S
    rw [(insert_exists Q γ f (c • v)).choose_spec]
    simp only [RingHom.id_apply, SetLike.val_smul, inner_smul_right,
      (insert_exists Q γ f v).choose_spec]

theorem field_word (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ)
    (s : ℕ) (β : Fin s → Q.ChannelIdx) (T : SchwartzMap (SpacetimeN s) ℂ) :
    field Q γ f (word Q s β T) = word Q (s+1) (Fin.cons γ β) (schwartzCons f T) := by
  apply Subtype.ext
  apply ext_of_mixedState_inner_eq Q
  intro r α S
  exact ((insert_exists Q γ f (word Q s β T)).choose_spec r α S).trans
    (mixedState_cons_adjoint Q γ f α β S T).symm

theorem field_vacuum (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ) :
    (field Q γ f ⟨Q.Ω_full, vacuum_mem_D_borchers Q⟩).val = Q.channelState γ f := by
  have h0 : (⟨Q.Ω_full, vacuum_mem_D_borchers Q⟩ : D_borchers Q) =
      word Q 0 Fin.elim0 vacTest0 := by
    apply Subtype.ext
    simpa [vacTest0_apply] using (Q.hMixedState_zero Fin.elim0 vacTest0).symm
  have he : Fin.cons γ Fin.elim0 = ![γ] := by ext i; fin_cases i; rfl
  rw [h0, field_word, he]
  exact mixedState_one_eq_channelState Q γ f

theorem field_adjoint (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ)
    (u v : D_borchers Q) :
    ⟪u.val, (field Q γ f v).val⟫_ℂ = ⟪(field Q γ (schwartzConj4 f) u).val, v.val⟫_ℂ := by
  induction u using D_borchers_induction Q with
  | hgen r α S =>
    change _ = ⟪(field Q γ _ (word Q r α S)).val, v.val⟫_ℂ
    rw [field_word]
    exact (insert_exists Q γ f v).choose_spec r α S
  | hzero => simp
  | hadd x y hx hy => simp only [Submodule.coe_add, map_add, inner_add_left, hx, hy]
  | hsmul c x hx => simp only [SetLike.val_smul, map_smul, inner_smul_left, hx]

/-- An operator-valued tempered distribution in the strong domain sense. -/
def fieldDistribution (γ : Q.ChannelIdx) (v : D_borchers Q) :
    SchwartzMap Spacetime4 ℂ →L[ℂ] Q.H_full where
  toFun f := (field Q γ f v).val
  map_add' f g := by
    induction v using D_borchers_induction Q with
    | hgen s β T =>
      change (field Q γ _ (word Q s β T)).val =
        (field Q γ _ (word Q s β T)).val + (field Q γ _ (word Q s β T)).val
      rw [field_word, field_word, field_word]
      simp only [schwartzCons_add_left, map_add]
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]; abel
    | hsmul c x hx => simp only [map_smul, SetLike.val_smul, hx, smul_add]
  map_smul' c f := by
    induction v using D_borchers_induction Q with
    | hgen s β T =>
      change (field Q γ _ (word Q s β T)).val = c • (field Q γ _ (word Q s β T)).val
      rw [field_word, field_word]
      simp only [schwartzCons_smul_left, map_smul]
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, smul_add]
    | hsmul d x hx => simp only [map_smul, SetLike.val_smul, hx, RingHom.id_apply]; rw [smul_comm]
  cont := by
    induction v using D_borchers_induction Q with
    | hgen s β T =>
      change Continuous fun f ↦ (field Q γ f (word Q s β T)).val
      simp_rw [field_word]
      exact (Q.mixedState (s+1) (Fin.cons γ β)).continuous.comp (schwartzConsLeftCLM T).continuous
    | hzero => simpa using (continuous_const : Continuous (fun _ : SchwartzMap Spacetime4 ℂ ↦
        (0 : Q.H_full)))
    | hadd x y hx hy => simp only [map_add, Submodule.coe_add]; exact hx.add hy
    | hsmul c x hx => simp only [map_smul, SetLike.val_smul]; exact hx.const_smul c

/-- Translations preserve the same algebraic domain. -/
def translate (a : Spacetime4) : D_borchers Q →ₗ[ℂ] D_borchers Q :=
  (Q.U_full ⟨a, 1⟩).toLinearMap.restrict (p := D_borchers Q) (q := D_borchers Q) (by
    intro v hv
    change Q.U_full ⟨a, 1⟩ v ∈ D_borchers Q
    refine Submodule.span_induction (p := fun x _ ↦ Q.U_full ⟨a, 1⟩ x ∈ D_borchers Q)
      (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv
    rcases Set.mem_iUnion.mp hx with ⟨r, hx'⟩
    rcases Set.mem_iUnion.mp hx' with ⟨α, S, rfl⟩
    rw [Q.hMixedState_trans]
    exact mixedState_mem_D_borchers Q r α _)

theorem translate_word (a : Spacetime4) (s : ℕ) (β : Fin s → Q.ChannelIdx)
    (T : SchwartzMap (SpacetimeN s) ℂ) :
    translate Q a (word Q s β T) = word Q s β (schwartzShiftN s a T) :=
  Subtype.ext (Q.hMixedState_trans s β a T)

theorem translation_covariance (a : Spacetime4) (γ : Q.ChannelIdx)
    (f : SchwartzMap Spacetime4 ℂ) (v : D_borchers Q) :
    translate Q a (field Q γ f v) =
      field Q γ (SchwartzMap.compSubConstCLM ℂ a f) (translate Q a v) := by
  induction v using D_borchers_induction Q with
  | hgen s β T =>
    change translate Q a (field Q γ f (word Q s β T)) =
      field Q γ _ (translate Q a (word Q s β T))
    rw [field_word, translate_word, translate_word, field_word]
    have h : schwartzShiftN (s+1) a (schwartzCons f T) =
        schwartzCons (SchwartzMap.compSubConstCLM ℂ a f) (schwartzShiftN s a T) := by
      ext x
      rfl
    rw [h]
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]

private def first (r s : ℕ) : Fin (r + (s+2)) := Fin.natAdd r 0
private def second (r s : ℕ) : Fin (r + (s+2)) := Fin.natAdd r (Fin.succ 0)

private lemma before_pair (r s : ℕ) (j : Fin r) :
    Equiv.swap (first r s) (second r s) (Fin.castAdd (s+2) j) = Fin.castAdd (s+2) j := by
  apply Equiv.swap_apply_of_ne_of_ne <;>
    intro h <;> have hv := congrArg Fin.val h <;> simp [first, second] at hv <;> omega

private lemma after_pair (r s : ℕ) (j : Fin s) :
    Equiv.swap (first r s) (second r s) (Fin.natAdd r j.succ.succ) =
      Fin.natAdd r j.succ.succ := by
  apply Equiv.swap_apply_of_ne_of_ne <;>
    intro h <;> have hv := congrArg Fin.val h <;> simp [first, second] at hv

private lemma swap_channels {ι : Type*} {r s : ℕ} (α : Fin r → ι)
    (β : Fin s → ι) (a b : ι) :
    (Fin.append α (Fin.cons a (Fin.cons b β))) ∘ Equiv.swap (first r s) (second r s) =
      Fin.append α (Fin.cons b (Fin.cons a β)) := by
  funext i
  simp only [Function.comp_apply]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [before_pair]
    simp
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · rw [show Fin.natAdd r (0 : Fin (s+2)) = first r s from rfl, Equiv.swap_apply_left]
      simp [first, second]
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · rw [show Fin.natAdd r (0 : Fin (s+1)).succ = second r s from rfl, Equiv.swap_apply_right]
        simp [first, second]
      · rw [after_pair]
        simp

private lemma pair_test {r s : ℕ} (S : SchwartzMap (SpacetimeN r) ℂ)
    (T : SchwartzMap (SpacetimeN s) ℂ) (f g : SchwartzMap Spacetime4 ℂ)
    (x : SpacetimeN (r + (s + 2))) :
    schwartzStarRevProd r (s+2) S (schwartzCons f (schwartzCons g T)) x =
      star (S (fun j ↦ x (Fin.castAdd (s+2) (Fin.rev j)))) *
        (f (x (first r s)) * (g (x (second r s)) *
          T (fun j ↦ x (Fin.natAdd r j.succ.succ)))) := rfl

private lemma swap_tests {r s : ℕ} (S : SchwartzMap (SpacetimeN r) ℂ)
    (T : SchwartzMap (SpacetimeN s) ℂ) (f g : SchwartzMap Spacetime4 ℂ) :
    schwartzPermN _ (Equiv.swap (first r s) (second r s))
      (schwartzStarRevProd r (s+2) S (schwartzCons f (schwartzCons g T))) =
      schwartzStarRevProd r (s+2) S (schwartzCons g (schwartzCons f T)) := by
  ext x
  change schwartzStarRevProd r (s+2) S (schwartzCons f (schwartzCons g T))
    (fun i ↦ x (Equiv.swap (first r s) (second r s) i)) = _
  rw [pair_test, pair_test]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, before_pair, after_pair]
  ring

/-- Locality as an equality of compositions on the entire common invariant domain. -/
theorem spacelike_commute (a b : Q.ChannelIdx) (f g : SchwartzMap Spacetime4 ℂ)
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → minkowskiSq4 (x - y) < 0) (v : D_borchers Q) :
    field Q a f (field Q b g v) = field Q b g (field Q a f v) := by
  induction v using D_borchers_induction Q with
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | hgen s β T =>
    change field Q a f (field Q b g (word Q s β T)) = field Q b g (field Q a f (word Q s β T))
    rw [field_word, field_word, field_word, field_word]
    apply Subtype.ext
    apply ext_of_mixedState_inner_eq Q
    intro r α S
    simp only [mixedState_inner_general]
    have hi : (first r s).val + 1 < r + (s+2) := by simp [first]
    have hej : (⟨(first r s).val+1, hi⟩ : Fin (r+(s+2))) = second r s := by
      ext; simp [first, second]
    have hsep (x : SpacetimeN (r + (s+2)))
        (hx : schwartzStarRevProd r (s + 2) S (schwartzCons f (schwartzCons g T)) x ≠ 0) :
        minkowskiSq4 (x (first r s) - x ⟨(first r s).val+1, hi⟩) < 0 := by
      rw [hej]
      rw [pair_test] at hx
      exact h _ _ (fun hz ↦ hx (by rw [hz, zero_mul, mul_zero]))
        (fun hz ↦ hx (by rw [hz, zero_mul, mul_zero, mul_zero]))
    have hw := Q.hWightman_mixed_locality (r+(s+2))
      (Fin.append (fun k : Fin r ↦ α (Fin.rev k)) (Fin.cons a (Fin.cons b β)))
      (first r s) hi _ hsep
    rw [hej, swap_channels, swap_tests] at hw
    exact hw.symm

end
end Aperanton.MixedDomainFields4D
