/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralQuotientLocalEquiv4D

/-!
# The Second Cohomology of the Discrete Four-Torus by Its Six Flux Periods
(`Aperanton.TorusH2ExactClassification4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
section 6, row `QMTD1`, in the parts `Q1a` to `Q1e` of its sections 7.11 and 7.12.

## What this file proves

For side lengths `N : Fin 4 → ℕ`, all nonzero, and an additive commutative group `Z`, with the
coboundary maps `torusD1`, `torusD2`, the quotient `TorusH2`, the periods `torusFluxPeriod` and the
sheet `torusFluxSheet` of `MonopoleFreeOpenCylinder4D`:

* `Q1a`, `torus4D_exact_of_closed_of_fluxPeriods_zero`: a closed 2-cochain whose six flux periods
  vanish is a 1-coboundary.
* `Q1b`, `torus4D_closed_eq_torusD1_add_fluxSheet`: every closed 2-cochain is a 1-coboundary plus
  the flux sheet of its six periods.
* `Q1c`, `torus4DFluxIso : TorusH2 N Z ≃+ (Plane4D → Z)`, and `torus4DFluxIso_mk`: its value on the
  class of a closed `α`, at a plane, is the flux period of `α` on that plane.
* `Q1d`, `torus4D_H2_card`: `Nat.card (TorusH2 N Z) = Nat.card Z ^ 6`; and
  `torus4D_H2_card_zmod_two`: the count is `64` for `Z = ZMod 2`, at every `N`.
* `Q1e`, `shiftedFluxSheet N c f`, the flux sheet moved to a site `c`: it is closed, its periods
  are `f`, at `c = 0` it is `torusFluxSheet N f`, and every closed 2-cochain is a 1-coboundary
  plus the moved sheet of its periods. On `cube4 (2 * n)`, with `c = antipodalSite4D n`, the moved
  sheet is zero at every plaquette one of whose two in-plane coordinates has a value other than
  `n`, hence at every plaquette whose base site has all four coordinate values below `n`.

`MonopoleFreeOpenCylinder4D.torus4D_H2_surjects_six` gives a surjection of `TorusH2 N Z` onto
`Plane4D → Z`; `Q1c` is the isomorphism. The proof of `Q1a` is a reduction in three steps (step 0
in the private lemmas `torus4D_step0A` and `torus4D_step0B`, then `torus4D_step1` and
`torus4D_step2`), each subtracting a coboundary built from arc sums on `ZMod M` (`zmodArcSum`).

## What this file does not prove

* No declaration here is a statement about the lattice measure: none mentions `linkHaar4D`,
  `wilsonProb4D`, `ymExpect4D`, `swapDefect4D` or `sheetWeight`. These are finite statements about
  cochains on the discrete torus.
* Rows `QMTD2` and `QMTD3` of the page (a bound on the weight of the cochains that carry a
  monopole in a central quotient; the decoupling of the boundary-twist sectors of a quotient
  theory and the transfer of the off-diagonal bound to it) are not in this file, and no file
  holds a part of either.
* That the moved sheet is zero inside a sub-cube says where one representative of a class is zero.
  That the twist sectors of a quotient theory decouple under the measure does not follow from it.
* `(UNB)` and the four-dimensional continuum gap are not proved, and nothing here shortens them.

## Attribution (`W = 0`)

The cohomology of the torus with coefficients (Künneth) is classical. What is built here is the
discrete statement in Lean, with explicit primitives.
-/

set_option autoImplicit false

namespace Aperanton.TorusH2ExactClassification4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D CubeDir4D Cube4D torusD1 torusD2 TorusH2 torusPlaneSite torusFluxPeriod
   torusFluxSheet torusFluxPeriod_torusD1 torusD2_torusFluxSheet
   torusFluxPeriod_torusFluxSheet torusD2_comp_torusD1 box_H2_subsingleton openCylinderDims)

noncomputable section

/-!
## Section 1 (`QMTD1`): Constructive Four-Torus `H^2(T^4(N); Z) ≃+ (Plane4D → Z)` Isomorphism and
Antipodal Boundary-Collar Cocycle Trivialization
-/

section TorusH2ExactClassification

private def zmodArcSum {M : ℕ} {Z : Type*} [AddCommGroup Z]
    (g : ZMod M → Z) (t : ZMod M) : Z :=
  ∑ k : Fin t.val, g (k.val : ZMod M)

private lemma zmodArcSum_zero {M : ℕ} {Z : Type*} [AddCommGroup Z] (g : ZMod M → Z) :
    zmodArcSum g 0 = 0 := by
  unfold zmodArcSum
  have hz : (0 : ZMod M).val = 0 := ZMod.val_zero
  rw [hz]
  simp

private lemma arc_tele_nat {M : ℕ} {Z : Type*} [AddCommGroup Z]
    (f : ZMod M → Z) (n : ℕ) :
    (∑ k : Fin n, (f ((k.val : ZMod M) + 1) - f (k.val : ZMod M))) =
      f (n : ZMod M) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.cast_succ]
      abel

private lemma zmodArcSum_tele {M : ℕ} [NeZero M] {Z : Type*} [AddCommGroup Z]
    (f : ZMod M → Z) (t : ZMod M) :
    zmodArcSum (fun s ↦ f (s + 1) - f s) t = f t - f 0 := by
  unfold zmodArcSum
  rw [arc_tele_nat f t.val, ZMod.natCast_zmod_val]

private lemma zmodArcSum_eq_range {M : ℕ} {Z : Type*} [AddCommGroup Z]
    (g : ZMod M → Z) (t : ZMod M) :
    zmodArcSum g t = ∑ k ∈ Finset.range t.val, g (k : ZMod M) := by
  unfold zmodArcSum
  exact Fin.sum_univ_eq_sum_range (fun k ↦ g (k : ZMod M)) t.val

private lemma zmodArcSum_add_one {M : ℕ} [NeZero M] {Z : Type*} [AddCommGroup Z]
    (g : ZMod M → Z) (t : ZMod M) :
    zmodArcSum g (t + 1) - zmodArcSum g t =
      g t - if t.val + 1 = M then ∑ s : ZMod M, g s else 0 := by
  have ht_lt : t.val < M := ZMod.val_lt t
  by_cases hw : t.val + 1 = M
  · have ht1_zero : t + 1 = 0 := by
      calc t + 1 = (t.val : ZMod M) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((t.val + 1 : ℕ) : ZMod M) := by push_cast; rfl
        _ = (M : ZMod M) := by rw [hw]
        _ = 0 := ZMod.natCast_self M
    let eM : Fin (t.val + 1) ≃ ZMod M :=
      { toFun := fun j ↦ (j.val : ZMod M)
        invFun := fun (s : ZMod M) ↦ ⟨ZMod.val s, lt_of_lt_of_eq (ZMod.val_lt s) hw.symm⟩
        left_inv := fun j ↦ Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_eq j.isLt hw))
        right_inv := fun s ↦ ZMod.natCast_zmod_val s }
    have hsum_all : (∑ s : ZMod M, g s) = zmodArcSum g t + g t := by
      have heq : (∑ j : Fin (t.val + 1), g (eM j)) = ∑ s : ZMod M, g s := eM.sum_comp g
      rw [← heq, Fin.sum_univ_castSucc]
      unfold zmodArcSum
      simp only [eM, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.val_last, ZMod.natCast_zmod_val]
    simp only [hw, ↓reduceIte]
    rw [ht1_zero, zmodArcSum_zero, hsum_all]
    abel
  · have hlt1 : t.val + 1 < M := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ht_lt) hw
    have hval1 : (t + 1).val = t.val + 1 := by
      have hc : t + 1 = ((t.val + 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_cast_of_lt hlt1]
    have harc1 : zmodArcSum g (t + 1) = zmodArcSum g t + g t := by
      rw [zmodArcSum_eq_range, zmodArcSum_eq_range, hval1, Finset.sum_range_succ,
        ZMod.natCast_zmod_val]
    simp only [hw, ↓reduceIte]
    rw [harc1]
    abel

private lemma update_shiftSite4D_comm {N : Fin 4 → ℕ} (x : Site4D N)
    {μ ν : Fin 4} (hne : μ ≠ ν) (s : ZMod (N μ)) :
    Function.update (shiftSite4D x ν) μ s = shiftSite4D (Function.update x μ s) ν := by
  unfold shiftSite4D
  rw [Function.update_comm hne.symm, Function.update_of_ne hne.symm]

private lemma fin4_pos_cases : ∀ b : Fin 4, 0 < b → b = 1 ∨ b = 2 ∨ b = 3 := by
  decide

private lemma fin4_gt_one_cases : ∀ b : Fin 4, 1 < b → b = 2 ∨ b = 3 := by
  decide

private lemma fin4_lt_pair_cases : ∀ a b : Fin 4, a < b →
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨
      (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
  decide

private lemma torus4D_step0A {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z) (hcl : torusD2 N Z α = 0) :
    ∃ η₀A : Link4D N → Z,
      let α₁ := α - torusD1 N Z η₀A
      (∀ (x : Site4D N) (ν : Fin 4) (hν : (0 : Fin 4) < ν),
        α₁ (x, ⟨(0, ν), hν⟩) =
          if (x 0).val + 1 = N 0 then
            ∑ s₀ : ZMod (N 0), α (Function.update x 0 s₀, ⟨(0, ν), hν⟩)
          else 0) ∧
      (∀ (x : Site4D N) (a b : Fin 4) (_ha : (0 : Fin 4) < a) (hab : a < b),
        α₁ (x, ⟨(a, b), hab⟩) = α (Function.update x 0 0, ⟨(a, b), hab⟩)) := by
  let η₀A : Link4D N → Z := fun e ↦
    if h : (0 : Fin 4) < e.2 then
      zmodArcSum (fun s₀ ↦ α (Function.update e.1 0 s₀, ⟨(0, e.2), h⟩)) (e.1 0)
    else 0
  refine ⟨η₀A, ?_, ?_⟩
  · intro x ν hν
    have h00 : ¬ ((0 : Fin 4) < 0) := lt_irrefl 0
    have hsh0 : (shiftSite4D x 0) 0 = x 0 + 1 := by simp [shiftSite4D]
    have hupd_sh : ∀ s₀ : ZMod (N 0),
        Function.update (shiftSite4D x 0) 0 s₀ = Function.update x 0 s₀ := fun _ ↦ by
      unfold shiftSite4D; exact Function.update_idem _ _ x
    change α (x, ⟨(0, ν), hν⟩) - ((η₀A (shiftSite4D x 0, ν) - η₀A (x, ν)) -
      (η₀A (shiftSite4D x ν, 0) - η₀A (x, 0))) = _
    simp only [η₀A, hν, h00, ↓reduceDIte, sub_zero, hsh0, hupd_sh]
    have h1d := zmodArcSum_add_one (fun s₀ ↦ α (Function.update x 0 s₀, ⟨(0, ν), hν⟩)) (x 0)
    simp only [Function.update_eq_self] at h1d
    rw [h1d]
    abel
  · intro x a b ha hab
    have hb : (0 : Fin 4) < b := ha.trans hab
    have hsha0 : (shiftSite4D x a) 0 = x 0 := Function.update_of_ne (ne_of_lt ha) _ _
    have hshb0 : (shiftSite4D x b) 0 = x 0 := Function.update_of_ne (ne_of_lt hb) _ _
    change α (x, ⟨(a, b), hab⟩) - ((η₀A (shiftSite4D x a, b) - η₀A (x, b)) -
      (η₀A (shiftSite4D x b, a) - η₀A (x, a))) = _
    simp only [η₀A, ha, hb, ↓reduceDIte, hsha0, hshb0]
    have hdiff : ((zmodArcSum (fun s₀ ↦ α (Function.update (shiftSite4D x a) 0 s₀, ⟨(0, b), hb⟩))
          (x 0) -
        zmodArcSum (fun s₀ ↦ α (Function.update x 0 s₀, ⟨(0, b), hb⟩)) (x 0)) -
      (zmodArcSum (fun s₀ ↦ α (Function.update (shiftSite4D x b) 0 s₀, ⟨(0, a), ha⟩)) (x 0) -
        zmodArcSum (fun s₀ ↦ α (Function.update x 0 s₀, ⟨(0, a), ha⟩)) (x 0))) =
      zmodArcSum (fun s₀ ↦
        α (Function.update x 0 (s₀ + 1), ⟨(a, b), hab⟩) -
          α (Function.update x 0 s₀, ⟨(a, b), hab⟩)) (x 0) := by
      unfold zmodArcSum
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      set s₀ : ZMod (N 0) := (k.val : ZMod (N 0))
      rw [update_shiftSite4D_comm x (ne_of_lt ha) s₀,
        update_shiftSite4D_comm x (ne_of_lt hb) s₀]
      have hc := congrFun hcl (Function.update x 0 s₀, ⟨(0, a, b), ⟨ha, hab⟩⟩)
      dsimp only [torusD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
      have hsh_upd : shiftSite4D (Function.update x 0 s₀) 0 = Function.update x 0 (s₀ + 1) := by
        unfold shiftSite4D; simp
      rw [hsh_upd] at hc
      exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hc]; abel)
    rw [hdiff, zmodArcSum_tele (fun s₀ ↦ α (Function.update x 0 s₀, ⟨(a, b), hab⟩)) (x 0),
      Function.update_eq_self]
    abel

private lemma zmod_exists_wrapElem (M : ℕ) [NeZero M] :
    ∃ tw : ZMod M, tw.val + 1 = M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine ⟨((M - 1 : ℕ) : ZMod M), ?_⟩
  rw [ZMod.val_cast_of_lt (Nat.sub_lt hM zero_lt_one)]
  omega

private lemma closed1_period_shift_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z]
    (W : Site4D N → (ν : Fin 4) → (0 : Fin 4) < ν → Z)
    (hcurl : ∀ (x : Site4D N) (a b : Fin 4) (ha : (0 : Fin 4) < a) (hab : a < b),
      W (shiftSite4D x a) b (ha.trans hab) - W x b (ha.trans hab) =
        W (shiftSite4D x b) a ha - W x a ha)
    (x : Site4D N) (b c : Fin 4) (hb : (0 : Fin 4) < b) (hc : (0 : Fin 4) < c) (hne : b ≠ c) :
    (∑ sb : ZMod (N b), W (Function.update (shiftSite4D x c) b sb) b hb) =
      ∑ sb : ZMod (N b), W (Function.update x b sb) b hb := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ sb : ZMod (N b),
      W (Function.update (shiftSite4D x c) b sb) b hb - W (Function.update x b sb) b hb =
        W (Function.update x b (sb + 1)) c hc - W (Function.update x b sb) c hc := fun sb ↦ by
    rw [update_shiftSite4D_comm x hne sb]
    have hshb : Function.update x b (sb + 1) = shiftSite4D (Function.update x b sb) b := by
      unfold shiftSite4D; simp
    rw [hshb]
    rcases lt_or_gt_of_ne hne with hbc | hcb
    · have h := hcurl (Function.update x b sb) b c hb hbc
      exact eq_of_sub_eq_zero (by rw [← h]; abel)
    · exact hcurl (Function.update x b sb) c b hc hcb
  simp_rw [hterm, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod (N b)))
    (fun sb ↦ W (Function.update x b sb) c hc))

private lemma closed1_period_coord_indep {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z]
    (W : Site4D N → (ν : Fin 4) → (0 : Fin 4) < ν → Z)
    (hcurl : ∀ (x : Site4D N) (a b : Fin 4) (ha : (0 : Fin 4) < a) (hab : a < b),
      W (shiftSite4D x a) b (ha.trans hab) - W x b (ha.trans hab) =
        W (shiftSite4D x b) a ha - W x a ha)
    (x : Site4D N) (b c : Fin 4) (hb : (0 : Fin 4) < b) (hc : (0 : Fin 4) < c) (hne : b ≠ c) :
    (∑ sb : ZMod (N b), W (Function.update x b sb) b hb) =
      ∑ sb : ZMod (N b), W (Function.update (Function.update x c 0) b sb) b hb := by
  let g : ZMod (N c) → Z := fun sc ↦
    ∑ sb : ZMod (N b), W (Function.update (Function.update x c sc) b sb) b hb
  have hstep : ∀ sc : ZMod (N c), g (sc + 1) - g sc = 0 := fun sc ↦ by
    have hsh : Function.update x c (sc + 1) = shiftSite4D (Function.update x c sc) c := by
      unfold shiftSite4D; simp
    dsimp only [g]
    rw [hsh, closed1_period_shift_eq W hcurl (Function.update x c sc) b c hb hc hne, sub_self]
  have htele := zmodArcSum_tele g (x c)
  simp_rw [hstep] at htele
  unfold zmodArcSum at htele
  simp only [Finset.sum_const_zero] at htele
  have heq : g (x c) = g 0 := eq_of_sub_eq_zero htele.symm
  dsimp only [g] at heq
  rwa [Function.update_eq_self] at heq

private lemma torus4D_step0B {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z)
    (hcl : torusD2 N Z α = 0)
    (hper : ∀ pl : Plane4D, torusFluxPeriod N Z pl α = 0) :
    ∃ η₀ : Link4D N → Z,
      let α₂ := α - torusD1 N Z η₀
      (∀ (x : Site4D N) (ν : Fin 4) (hν : (0 : Fin 4) < ν), α₂ (x, ⟨(0, ν), hν⟩) = 0) ∧
      (∀ (x : Site4D N) (a b : Fin 4) (_ha : (0 : Fin 4) < a) (hab : a < b),
        α₂ (x, ⟨(a, b), hab⟩) = α (Function.update x 0 0, ⟨(a, b), hab⟩)) := by
  obtain ⟨η₀A, h0ν, hab_ind⟩ := torus4D_step0A α hcl
  set α₁ := α - torusD1 N Z η₀A
  have hcl₁ : torusD2 N Z α₁ = 0 := by
    rw [map_sub, hcl, torusD2_comp_torusD1, sub_zero]
  let W : Site4D N → (ν : Fin 4) → (0 : Fin 4) < ν → Z := fun x ν hν ↦
    ∑ s₀ : ZMod (N 0), α (Function.update x 0 s₀, ⟨(0, ν), hν⟩)
  have hW_ind0 : ∀ (x : Site4D N) (s : ZMod (N 0)) (ν : Fin 4) (hν : (0 : Fin 4) < ν),
      W (Function.update x 0 s) ν hν = W x ν hν := fun x s ν hν ↦ by
    dsimp only [W]; simp only [Function.update_idem]
  have hW_curl : ∀ (x : Site4D N) (a b : Fin 4) (ha : (0 : Fin 4) < a) (hab : a < b),
      W (shiftSite4D x a) b (ha.trans hab) - W x b (ha.trans hab) =
        W (shiftSite4D x b) a ha - W x a ha := by
    intro x a b ha hab
    obtain ⟨tw, htw⟩ := zmod_exists_wrapElem (N 0)
    set y := Function.update x 0 tw
    have hc := congrFun hcl₁ (y, ⟨(0, a, b), ⟨ha, hab⟩⟩)
    dsimp only [torusD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
    have h1 : α₁ (shiftSite4D y 0, ⟨(a, b), hab⟩) - α₁ (y, ⟨(a, b), hab⟩) = 0 := by
      rw [hab_ind (shiftSite4D y 0) a b ha hab, hab_ind y a b ha hab]
      have hu : Function.update (shiftSite4D y 0) 0 0 = Function.update y 0 0 := by
        unfold shiftSite4D; exact Function.update_idem _ _ _
      rw [hu, sub_self]
    have hy0 : y 0 = tw := Function.update_self 0 tw x
    have hsha0 : (shiftSite4D y a) 0 = tw := (Function.update_of_ne (ne_of_lt ha) _ _).trans hy0
    have hshb0 : (shiftSite4D y b) 0 = tw :=
      (Function.update_of_ne (ne_of_lt (ha.trans hab)) _ _).trans hy0
    rw [h1, zero_sub, h0ν (shiftSite4D y a) b (ha.trans hab), h0ν y b (ha.trans hab),
      h0ν (shiftSite4D y b) a ha, h0ν y a ha] at hc
    simp only [hy0, hsha0, hshb0, htw, ↓reduceIte] at hc
    change -(W (shiftSite4D y a) b (ha.trans hab) - W y b (ha.trans hab)) +
      (W (shiftSite4D y b) a ha - W y a ha) = 0 at hc
    have hwa : W (shiftSite4D y a) b (ha.trans hab) = W (shiftSite4D x a) b (ha.trans hab) := by
      dsimp only [y]; rw [← update_shiftSite4D_comm x (ne_of_lt ha) tw, hW_ind0]
    have hwb : W (shiftSite4D y b) a ha = W (shiftSite4D x b) a ha := by
      dsimp only [y]; rw [← update_shiftSite4D_comm x (ne_of_lt (ha.trans hab)) tw, hW_ind0]
    have hwy_b : W y b (ha.trans hab) = W x b (ha.trans hab) := hW_ind0 x tw b (ha.trans hab)
    have hwy_a : W y a ha = W x a ha := hW_ind0 x tw a ha
    rw [hwa, hwb, hwy_b, hwy_a] at hc
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hc]; abel)
  have hW_per0 : ∀ (x : Site4D N) (b : Fin 4) (hb : (0 : Fin 4) < b),
      (∑ sb : ZMod (N b), W (Function.update x b sb) b hb) = 0 := by
    intro x b hb
    have h0_eq : ∀ sb : ZMod (N b),
        W (Function.update (0 : Site4D N) b sb) b hb =
          ∑ s₀ : ZMod (N 0), α (torusPlaneSite ⟨(0, b), hb⟩ s₀ sb, ⟨(0, b), hb⟩) := fun sb ↦ by
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      congr 1; congr 1
      unfold torusPlaneSite
      exact Function.update_comm (ne_of_lt hb).symm sb s₀ (0 : Site4D N)
    have hsum0 : (∑ sb : ZMod (N b), W (Function.update (0 : Site4D N) b sb) b hb) = 0 := by
      simp_rw [h0_eq]
      rw [Finset.sum_comm]
      exact hper ⟨(0, b), hb⟩
    rcases fin4_pos_cases b hb with rfl | rfl | rfl
    · rw [closed1_period_coord_indep W hW_curl x 1 2 hb (by decide) (by decide),
        closed1_period_coord_indep W hW_curl (Function.update x 2 0) 1 3 hb (by decide)
          (by decide)]
      have hzero : ∀ s₁ : ZMod (N 1),
          W (Function.update (Function.update (Function.update x 2 0) 3 0) 1 s₁) 1 hb =
            W (Function.update (0 : Site4D N) 1 s₁) 1 hb := fun s₁ ↦ by
        have hsite : Function.update (Function.update (Function.update
            (Function.update x 2 0) 3 0) 1 s₁) 0 0 = Function.update (0 : Site4D N) 1 s₁ := by
          funext μ; fin_cases μ <;> simp
        rw [← hsite, hW_ind0]
      simp_rw [hzero]; exact hsum0
    · rw [closed1_period_coord_indep W hW_curl x 2 1 hb (by decide) (by decide),
        closed1_period_coord_indep W hW_curl (Function.update x 1 0) 2 3 hb (by decide)
          (by decide)]
      have hzero : ∀ s₂ : ZMod (N 2),
          W (Function.update (Function.update (Function.update x 1 0) 3 0) 2 s₂) 2 hb =
            W (Function.update (0 : Site4D N) 2 s₂) 2 hb := fun s₂ ↦ by
        have hsite : Function.update (Function.update (Function.update
            (Function.update x 1 0) 3 0) 2 s₂) 0 0 = Function.update (0 : Site4D N) 2 s₂ := by
          funext μ; fin_cases μ <;> simp
        rw [← hsite, hW_ind0]
      simp_rw [hzero]; exact hsum0
    · rw [closed1_period_coord_indep W hW_curl x 3 1 hb (by decide) (by decide),
        closed1_period_coord_indep W hW_curl (Function.update x 1 0) 3 2 hb (by decide)
          (by decide)]
      have hzero : ∀ s₃ : ZMod (N 3),
          W (Function.update (Function.update (Function.update x 1 0) 2 0) 3 s₃) 3 hb =
            W (Function.update (0 : Site4D N) 3 s₃) 3 hb := fun s₃ ↦ by
        have hsite : Function.update (Function.update (Function.update
            (Function.update x 1 0) 2 0) 3 s₃) 0 0 = Function.update (0 : Site4D N) 3 s₃ := by
          funext μ; fin_cases μ <;> simp
        rw [← hsite, hW_ind0]
      simp_rw [hzero]; exact hsum0
  let Φ : Site4D N → Z := fun x ↦
    let x₀ := Function.update x 0 0
    zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1) +
    zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide)) (x₀ 2) +
    zmodArcSum (fun s₃ ↦
      W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide)) (x₀ 3)
  have hΦ_diff : ∀ (x : Site4D N) (ν : Fin 4) (hν : (0 : Fin 4) < ν),
      Φ (shiftSite4D x ν) - Φ x = W x ν hν := by
    intro x ν hν
    set x₀ := Function.update x 0 0
    have hx₀_eq : Function.update (shiftSite4D x ν) 0 0 = shiftSite4D x₀ ν :=
      update_shiftSite4D_comm x (ne_of_lt hν) 0
    have hWx₀ : W x₀ ν hν = W x ν hν := hW_ind0 x 0 ν hν
    rcases fin4_pos_cases ν hν with rfl | rfl | rfl
    · dsimp only [Φ]
      rw [hx₀_eq]
      have hs1 : (shiftSite4D x₀ 1) 1 = x₀ 1 + 1 := by simp [shiftSite4D]
      have hs2 : (shiftSite4D x₀ 1) 2 = x₀ 2 := by simp [shiftSite4D]
      have hs3 : (shiftSite4D x₀ 1) 3 = x₀ 3 := by simp [shiftSite4D]
      have hu1 : ∀ s₁, Function.update (shiftSite4D x₀ 1) 1 s₁ = Function.update x₀ 1 s₁ :=
        fun _ ↦ Function.update_idem _ _ x₀
      simp only [hs1, hs2, hs3, hu1]
      have h1d := zmodArcSum_add_one (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1)
      rw [hW_per0 x₀ 1 (by decide), Function.update_eq_self] at h1d
      simp only [ite_self, sub_zero] at h1d
      rw [← hWx₀]; exact eq_of_sub_eq_zero (by rw [← h1d]; abel)
    · dsimp only [Φ]
      rw [hx₀_eq]
      have hs1 : (shiftSite4D x₀ 2) 1 = x₀ 1 := by simp [shiftSite4D]
      have hs2 : (shiftSite4D x₀ 2) 2 = x₀ 2 + 1 := by simp [shiftSite4D]
      have hs3 : (shiftSite4D x₀ 2) 3 = x₀ 3 := by simp [shiftSite4D]
      have hu20 : Function.update (shiftSite4D x₀ 2) 1 0 = shiftSite4D (Function.update x₀ 1 0) 2 :=
        update_shiftSite4D_comm x₀ (by decide) 0
      have hu2s : ∀ s₂, Function.update (shiftSite4D (Function.update x₀ 1 0) 2) 2 s₂ =
          Function.update (Function.update x₀ 1 0) 2 s₂ :=
        fun _ ↦ Function.update_idem _ _ (Function.update x₀ 1 0)
      simp only [hs1, hs2, hs3, hu20, hu2s]
      have htele1 : zmodArcSum (fun s₁ ↦ W (Function.update (shiftSite4D x₀ 2) 1 s₁) 1 (by decide))
            (x₀ 1) -
          zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1) =
          W x₀ 2 (by decide) - W (Function.update x₀ 1 0) 2 (by decide) := by
        unfold zmodArcSum
        rw [← Finset.sum_sub_distrib]
        have hc_step : ∀ k : Fin (x₀ 1).val,
            W (Function.update (shiftSite4D x₀ 2) 1 (k.val : ZMod (N 1))) 1 (by decide) -
              W (Function.update x₀ 1 (k.val : ZMod (N 1))) 1 (by decide) =
            W (Function.update x₀ 1 ((k.val : ZMod (N 1)) + 1)) 2 (by decide) -
              W (Function.update x₀ 1 (k.val : ZMod (N 1))) 2 (by decide) := fun k ↦ by
          rw [update_shiftSite4D_comm x₀ (by decide) (k.val : ZMod (N 1))]
          have hsh1 : Function.update x₀ 1 ((k.val : ZMod (N 1)) + 1) =
              shiftSite4D (Function.update x₀ 1 (k.val : ZMod (N 1))) 1 := by
            unfold shiftSite4D; simp
          rw [hsh1]
          exact (hW_curl (Function.update x₀ 1 (k.val : ZMod (N 1))) 1 2
            (by decide) (by decide)).symm
        simp_rw [hc_step]
        rw [arc_tele_nat (fun s₁ ↦ W (Function.update x₀ 1 s₁) 2 (by decide)) (x₀ 1).val,
          ZMod.natCast_zmod_val, Function.update_eq_self]
      have h1d := zmodArcSum_add_one
        (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide)) (x₀ 2)
      have hfix : Function.update (Function.update x₀ 1 0) 2 (x₀ 2) = Function.update x₀ 1 0 := by
        funext μ; fin_cases μ <;> simp
      rw [hW_per0 (Function.update x₀ 1 0) 2 (by decide), hfix] at h1d
      simp only [ite_self, sub_zero] at h1d
      rw [← hWx₀]
      exact eq_of_sub_eq_zero (by
        have hsum : (zmodArcSum (fun s₁ ↦ W (Function.update (shiftSite4D x₀ 2) 1 s₁) 1 (by decide))
              (x₀ 1) +
            zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
              (x₀ 2 + 1) +
            zmodArcSum (fun s₃ ↦
              W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide))
              (x₀ 3)) -
          (zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1) +
            zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
              (x₀ 2) +
            zmodArcSum (fun s₃ ↦
              W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide))
              (x₀ 3)) - W x₀ 2 (by decide) =
          (zmodArcSum (fun s₁ ↦ W (Function.update (shiftSite4D x₀ 2) 1 s₁) 1 (by decide)) (x₀ 1) -
            zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1)) +
          (zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
              (x₀ 2 + 1) -
            zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
              (x₀ 2)) - W x₀ 2 (by decide) := by abel
        rw [hsum, htele1, h1d]; abel)
    · dsimp only [Φ]
      rw [hx₀_eq]
      have hs1 : (shiftSite4D x₀ 3) 1 = x₀ 1 := by simp [shiftSite4D]
      have hs2 : (shiftSite4D x₀ 3) 2 = x₀ 2 := by simp [shiftSite4D]
      have hs3 : (shiftSite4D x₀ 3) 3 = x₀ 3 + 1 := by simp [shiftSite4D]
      have hu31 : Function.update (shiftSite4D x₀ 3) 1 0 = shiftSite4D (Function.update x₀ 1 0) 3 :=
        update_shiftSite4D_comm x₀ (by decide) 0
      have hu32 : Function.update (shiftSite4D (Function.update x₀ 1 0) 3) 2 0 =
          shiftSite4D (Function.update (Function.update x₀ 1 0) 2 0) 3 :=
        update_shiftSite4D_comm (Function.update x₀ 1 0) (by decide) 0
      have hu3s : ∀ s₃,
          Function.update (shiftSite4D (Function.update (Function.update x₀ 1 0) 2 0) 3) 3 s₃ =
            Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃ :=
        fun _ ↦ Function.update_idem _ _ (Function.update (Function.update x₀ 1 0) 2 0)
      simp only [hs1, hs2, hs3, hu31, hu32, hu3s]
      have htele1 : zmodArcSum (fun s₁ ↦ W (Function.update (shiftSite4D x₀ 3) 1 s₁) 1 (by decide))
            (x₀ 1) -
          zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1) =
          W x₀ 3 (by decide) - W (Function.update x₀ 1 0) 3 (by decide) := by
        unfold zmodArcSum
        rw [← Finset.sum_sub_distrib]
        have hc_step : ∀ k : Fin (x₀ 1).val,
            W (Function.update (shiftSite4D x₀ 3) 1 (k.val : ZMod (N 1))) 1 (by decide) -
              W (Function.update x₀ 1 (k.val : ZMod (N 1))) 1 (by decide) =
            W (Function.update x₀ 1 ((k.val : ZMod (N 1)) + 1)) 3 (by decide) -
              W (Function.update x₀ 1 (k.val : ZMod (N 1))) 3 (by decide) := fun k ↦ by
          rw [update_shiftSite4D_comm x₀ (by decide) (k.val : ZMod (N 1))]
          have hsh1 : Function.update x₀ 1 ((k.val : ZMod (N 1)) + 1) =
              shiftSite4D (Function.update x₀ 1 (k.val : ZMod (N 1))) 1 := by
            unfold shiftSite4D; simp
          rw [hsh1]
          exact (hW_curl (Function.update x₀ 1 (k.val : ZMod (N 1))) 1 3
            (by decide) (by decide)).symm
        simp_rw [hc_step]
        rw [arc_tele_nat (fun s₁ ↦ W (Function.update x₀ 1 s₁) 3 (by decide)) (x₀ 1).val,
          ZMod.natCast_zmod_val, Function.update_eq_self]
      have htele2 : zmodArcSum (fun s₂ ↦
            W (Function.update (shiftSite4D (Function.update x₀ 1 0) 3) 2 s₂) 2 (by decide))
            (x₀ 2) -
          zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
            (x₀ 2) =
          W (Function.update x₀ 1 0) 3 (by decide) -
            W (Function.update (Function.update x₀ 1 0) 2 0) 3 (by decide) := by
        unfold zmodArcSum
        rw [← Finset.sum_sub_distrib]
        set y₁ := Function.update x₀ 1 0
        have hc_step : ∀ k : Fin (x₀ 2).val,
            W (Function.update (shiftSite4D y₁ 3) 2 (k.val : ZMod (N 2))) 2 (by decide) -
              W (Function.update y₁ 2 (k.val : ZMod (N 2))) 2 (by decide) =
            W (Function.update y₁ 2 ((k.val : ZMod (N 2)) + 1)) 3 (by decide) -
              W (Function.update y₁ 2 (k.val : ZMod (N 2))) 3 (by decide) := fun k ↦ by
          rw [update_shiftSite4D_comm y₁ (by decide) (k.val : ZMod (N 2))]
          have hsh2 : Function.update y₁ 2 ((k.val : ZMod (N 2)) + 1) =
              shiftSite4D (Function.update y₁ 2 (k.val : ZMod (N 2))) 2 := by
            unfold shiftSite4D; simp
          rw [hsh2]
          exact (hW_curl (Function.update y₁ 2 (k.val : ZMod (N 2))) 2 3
            (by decide) (by decide)).symm
        simp_rw [hc_step]
        have hy₁2 : x₀ 2 = y₁ 2 := by simp [y₁]
        rw [hy₁2, arc_tele_nat (fun s₂ ↦ W (Function.update y₁ 2 s₂) 3 (by decide)) (y₁ 2).val,
          ZMod.natCast_zmod_val, Function.update_eq_self]
      have h1d := zmodArcSum_add_one
        (fun s₃ ↦ W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3
          (by decide)) (x₀ 3)
      have hfix : Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 (x₀ 3) =
          Function.update (Function.update x₀ 1 0) 2 0 := by
        funext μ; fin_cases μ <;> simp
      rw [hW_per0 (Function.update (Function.update x₀ 1 0) 2 0) 3 (by decide), hfix] at h1d
      simp only [ite_self, sub_zero] at h1d
      rw [← hWx₀]
      exact eq_of_sub_eq_zero (by
        have hsum : (zmodArcSum (fun s₁ ↦ W (Function.update (shiftSite4D x₀ 3) 1 s₁) 1 (by decide))
              (x₀ 1) +
            zmodArcSum (fun s₂ ↦
              W (Function.update (shiftSite4D (Function.update x₀ 1 0) 3) 2 s₂) 2 (by decide))
              (x₀ 2) +
            zmodArcSum (fun s₃ ↦
              W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide))
              (x₀ 3 + 1)) -
          (zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1) +
            zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
              (x₀ 2) +
            zmodArcSum (fun s₃ ↦
              W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide))
              (x₀ 3)) - W x₀ 3 (by decide) =
          (zmodArcSum (fun s₁ ↦ W (Function.update (shiftSite4D x₀ 3) 1 s₁) 1 (by decide)) (x₀ 1) -
            zmodArcSum (fun s₁ ↦ W (Function.update x₀ 1 s₁) 1 (by decide)) (x₀ 1)) +
          (zmodArcSum (fun s₂ ↦
              W (Function.update (shiftSite4D (Function.update x₀ 1 0) 3) 2 s₂) 2 (by decide))
              (x₀ 2) -
            zmodArcSum (fun s₂ ↦ W (Function.update (Function.update x₀ 1 0) 2 s₂) 2 (by decide))
              (x₀ 2)) +
          (zmodArcSum (fun s₃ ↦
              W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide))
              (x₀ 3 + 1) -
            zmodArcSum (fun s₃ ↦
              W (Function.update (Function.update (Function.update x₀ 1 0) 2 0) 3 s₃) 3 (by decide))
              (x₀ 3)) - W x₀ 3 (by decide) := by abel
        rw [hsum, htele1, htele2, h1d]; abel)
  let η₀B : Link4D N → Z := fun e ↦
    if e.2 = 0 ∧ (e.1 0).val + 1 = N 0 then -Φ e.1 else 0
  refine ⟨η₀A + η₀B, ?_, ?_⟩
  · intro x ν hν
    have hν0 : ν ≠ 0 := (ne_of_lt hν).symm
    have hsh0 : (shiftSite4D x ν) 0 = x 0 := by simp [shiftSite4D, hν0.symm]
    change (α - torusD1 N Z (η₀A + η₀B)) (x, ⟨(0, ν), hν⟩) = 0
    rw [map_add]
    have hsub : (α - (torusD1 N Z η₀A + torusD1 N Z η₀B)) (x, ⟨(0, ν), hν⟩) =
        α₁ (x, ⟨(0, ν), hν⟩) - torusD1 N Z η₀B (x, ⟨(0, ν), hν⟩) := by
      simp only [α₁, Pi.sub_apply, Pi.add_apply]; abel
    rw [hsub, h0ν x ν hν]
    change (if (x 0).val + 1 = N 0 then W x ν hν else 0) -
      ((η₀B (shiftSite4D x 0, ν) - η₀B (x, ν)) -
        (η₀B (shiftSite4D x ν, 0) - η₀B (x, 0))) = 0
    simp only [η₀B, hν0, false_and, ↓reduceIte, sub_self, zero_sub, true_and, hsh0]
    by_cases hw : (x 0).val + 1 = N 0
    · simp only [hw, ↓reduceIte]
      have hd := hΦ_diff x ν hν
      exact eq_of_sub_eq_zero (by
        have : W x ν hν - -(-Φ (shiftSite4D x ν) - -Φ x) - 0 =
            W x ν hν - (Φ (shiftSite4D x ν) - Φ x) := by abel
        rw [this, hd, sub_self])
    · simp [hw]
  · intro x a b ha hab
    have ha0 : a ≠ 0 := (ne_of_lt ha).symm
    have hb0 : b ≠ 0 := (ne_of_lt (ha.trans hab)).symm
    change (α - torusD1 N Z (η₀A + η₀B)) (x, ⟨(a, b), hab⟩) = _
    rw [map_add]
    have hsub : (α - (torusD1 N Z η₀A + torusD1 N Z η₀B)) (x, ⟨(a, b), hab⟩) =
        α₁ (x, ⟨(a, b), hab⟩) - torusD1 N Z η₀B (x, ⟨(a, b), hab⟩) := by
      simp only [α₁, Pi.sub_apply, Pi.add_apply]; abel
    rw [hsub, hab_ind x a b ha hab]
    have hd0 : torusD1 N Z η₀B (x, ⟨(a, b), hab⟩) = 0 := by
      change (η₀B (shiftSite4D x a, b) - η₀B (x, b)) -
        (η₀B (shiftSite4D x b, a) - η₀B (x, a)) = 0
      simp [η₀B, ha0, hb0]
    rw [hd0, sub_zero]

private lemma torus4D_step1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α₂ : Plaquette4D N → Z)
    (hcl₂ : torusD2 N Z α₂ = 0)
    (hper₂ : ∀ pl : Plane4D, torusFluxPeriod N Z pl α₂ = 0)
    (h0_zero : ∀ (x : Site4D N) (ν : Fin 4) (hν : (0 : Fin 4) < ν), α₂ (x, ⟨(0, ν), hν⟩) = 0)
    (h0_ind : ∀ (x : Site4D N) (a b : Fin 4) (_ha : (0 : Fin 4) < a) (hab : a < b),
      α₂ (Function.update x 0 0, ⟨(a, b), hab⟩) = α₂ (x, ⟨(a, b), hab⟩)) :
    ∃ η₁ : Link4D N → Z,
      let α₃ := α₂ - torusD1 N Z η₁
      (∀ (x : Site4D N) (a b : Fin 4) (hab : a < b),
        (a, b) ≠ (2, 3) → α₃ (x, ⟨(a, b), hab⟩) = 0) ∧
      (∀ x : Site4D N,
        α₃ (x, ⟨(2, 3), by decide⟩) =
          α₂ (Function.update (Function.update x 0 0) 1 0, ⟨(2, 3), by decide⟩)) := by
  let η₁A : Link4D N → Z := fun e ↦
    if h : (1 : Fin 4) < e.2 then
      zmodArcSum (fun s₁ ↦ α₂ (Function.update (Function.update e.1 0 0) 1 s₁, ⟨(1, e.2), h⟩))
        (e.1 1)
    else 0
  have hη₁A_ind0 : ∀ (x : Site4D N) (ν : Fin 4), η₁A (shiftSite4D x 0, ν) = η₁A (x, ν) := by
    intro x ν
    have hs1 : (shiftSite4D x 0) 1 = x 1 := by simp [shiftSite4D]
    have hu0 : Function.update (shiftSite4D x 0) 0 0 = Function.update x 0 0 :=
      Function.update_idem _ _ x
    dsimp only [η₁A]
    simp only [hs1, hu0]
  set β₁ := α₂ - torusD1 N Z η₁A
  have hβ₁_0 : ∀ (x : Site4D N) (ν : Fin 4) (hν : (0 : Fin 4) < ν),
      β₁ (x, ⟨(0, ν), hν⟩) = 0 := by
    intro x ν hν
    have h10 : ¬ ((1 : Fin 4) < 0) := by decide
    change α₂ (x, ⟨(0, ν), hν⟩) - ((η₁A (shiftSite4D x 0, ν) - η₁A (x, ν)) -
      (η₁A (shiftSite4D x ν, 0) - η₁A (x, 0))) = 0
    rw [h0_zero x ν hν, hη₁A_ind0 x ν, sub_self]
    simp [η₁A, h10]
  let U₁ : Site4D N → (ν : Fin 4) → (1 : Fin 4) < ν → Z := fun x ν hν ↦
    ∑ s₁ : ZMod (N 1), α₂ (Function.update (Function.update x 0 0) 1 s₁, ⟨(1, ν), hν⟩)
  have hβ₁_1 : ∀ (x : Site4D N) (ν : Fin 4) (hν : (1 : Fin 4) < ν),
      β₁ (x, ⟨(1, ν), hν⟩) = if (x 1).val + 1 = N 1 then U₁ x ν hν else 0 := by
    intro x ν hν
    have h11 : ¬ ((1 : Fin 4) < 1) := lt_irrefl 1
    have hsh1 : (shiftSite4D x 1) 1 = x 1 + 1 := by simp [shiftSite4D]
    have hu01 : ∀ s₁,
        Function.update (Function.update (shiftSite4D x 1) 0 0) 1 s₁ =
          Function.update (Function.update x 0 0) 1 s₁ := fun _ ↦ by
      rw [update_shiftSite4D_comm x (by decide) 0]
      exact Function.update_idem _ _ (Function.update x 0 0)
    change α₂ (x, ⟨(1, ν), hν⟩) - ((η₁A (shiftSite4D x 1, ν) - η₁A (x, ν)) -
      (η₁A (shiftSite4D x ν, 1) - η₁A (x, 1))) = _
    simp only [η₁A, hν, h11, ↓reduceDIte, sub_self, sub_zero, hsh1, hu01]
    have h1d := zmodArcSum_add_one
      (fun s₁ ↦ α₂ (Function.update (Function.update x 0 0) 1 s₁, ⟨(1, ν), hν⟩)) (x 1)
    have hux : Function.update (Function.update x 0 0) 1 (x 1) = Function.update x 0 0 := by
      funext μ; by_cases hμ : μ = 1
      · subst hμ; simp
      · simp [hμ]
    rw [hux, h0_ind x 1 ν (by decide) hν] at h1d
    rw [h1d]; dsimp only [U₁]; abel
  have hβ₁_23 : ∀ x : Site4D N,
      β₁ (x, ⟨(2, 3), by decide⟩) =
        α₂ (Function.update (Function.update x 0 0) 1 0, ⟨(2, 3), by decide⟩) := by
    intro x
    have h2 : (1 : Fin 4) < 2 := by decide
    have h3 : (1 : Fin 4) < 3 := by decide
    have hs2 : (shiftSite4D x 2) 1 = x 1 := by simp [shiftSite4D]
    have hs3 : (shiftSite4D x 3) 1 = x 1 := by simp [shiftSite4D]
    change α₂ (x, ⟨(2, 3), by decide⟩) - ((η₁A (shiftSite4D x 2, 3) - η₁A (x, 3)) -
      (η₁A (shiftSite4D x 3, 2) - η₁A (x, 2))) = _
    simp only [η₁A, h2, h3, ↓reduceDIte, hs2, hs3]
    set x₀ := Function.update x 0 0
    have hu2 : Function.update (shiftSite4D x 2) 0 0 = shiftSite4D x₀ 2 :=
      update_shiftSite4D_comm x (by decide) 0
    have hu3 : Function.update (shiftSite4D x 3) 0 0 = shiftSite4D x₀ 3 :=
      update_shiftSite4D_comm x (by decide) 0
    rw [hu2, hu3]
    have hdiff : ((zmodArcSum (fun s₁ ↦ α₂ (Function.update (shiftSite4D x₀ 2) 1 s₁, ⟨(1, 3), h3⟩))
          (x 1) -
        zmodArcSum (fun s₁ ↦ α₂ (Function.update x₀ 1 s₁, ⟨(1, 3), h3⟩)) (x 1)) -
      (zmodArcSum (fun s₁ ↦ α₂ (Function.update (shiftSite4D x₀ 3) 1 s₁, ⟨(1, 2), h2⟩)) (x 1) -
        zmodArcSum (fun s₁ ↦ α₂ (Function.update x₀ 1 s₁, ⟨(1, 2), h2⟩)) (x 1))) =
      zmodArcSum (fun s₁ ↦
        α₂ (Function.update x₀ 1 (s₁ + 1), ⟨(2, 3), by decide⟩) -
          α₂ (Function.update x₀ 1 s₁, ⟨(2, 3), by decide⟩)) (x 1) := by
      unfold zmodArcSum
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      set s₁ : ZMod (N 1) := (k.val : ZMod (N 1))
      rw [update_shiftSite4D_comm x₀ (by decide) s₁, update_shiftSite4D_comm x₀ (by decide) s₁]
      have hc := congrFun hcl₂ (Function.update x₀ 1 s₁, ⟨(1, 2, 3), ⟨h2, by decide⟩⟩)
      dsimp only [torusD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
      have hsh_u : shiftSite4D (Function.update x₀ 1 s₁) 1 = Function.update x₀ 1 (s₁ + 1) := by
        unfold shiftSite4D; simp
      rw [hsh_u] at hc
      exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hc]; abel)
    have hx₀1 : x 1 = x₀ 1 := by simp [x₀]
    rw [hdiff, hx₀1, zmodArcSum_tele (fun s₁ ↦ α₂ (Function.update x₀ 1 s₁, ⟨(2, 3), by decide⟩))
      (x₀ 1), Function.update_eq_self, h0_ind x 2 3 (by decide) (by decide)]
    abel
  have hcl_β₁ : torusD2 N Z β₁ = 0 := by
    rw [map_sub, hcl₂, torusD2_comp_torusD1, sub_zero]
  have hU₁_curl : ∀ x : Site4D N,
      U₁ (shiftSite4D x 2) 3 (by decide) - U₁ x 3 (by decide) =
        U₁ (shiftSite4D x 3) 2 (by decide) - U₁ x 2 (by decide) := by
    intro x
    obtain ⟨tw, htw⟩ := zmod_exists_wrapElem (N 1)
    set y := Function.update x 1 tw
    have hc := congrFun hcl_β₁ (y, ⟨(1, 2, 3), ⟨by decide, by decide⟩⟩)
    dsimp only [torusD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
    have h23_zero :
        β₁ (shiftSite4D y 1, ⟨(2, 3), by decide⟩) - β₁ (y, ⟨(2, 3), by decide⟩) = 0 := by
      rw [hβ₁_23 (shiftSite4D y 1), hβ₁_23 y,
        update_shiftSite4D_comm y (by decide) 0]
      have hu : Function.update (shiftSite4D (Function.update y 0 0) 1) 1 0 =
          Function.update (Function.update y 0 0) 1 0 :=
        Function.update_idem _ _ (Function.update y 0 0)
      rw [hu, sub_self]
    have hy1 : y 1 = tw := Function.update_self 1 tw x
    have hs2 : (shiftSite4D y 2) 1 = tw := by simp [shiftSite4D, hy1]
    have hs3 : (shiftSite4D y 3) 1 = tw := by simp [shiftSite4D, hy1]
    rw [h23_zero, zero_sub, hβ₁_1 (shiftSite4D y 2) 3 (by decide), hβ₁_1 y 3 (by decide),
      hβ₁_1 (shiftSite4D y 3) 2 (by decide), hβ₁_1 y 2 (by decide)] at hc
    simp only [hy1, hs2, hs3, htw, ↓reduceIte] at hc
    have hu_eq : ∀ (z : Site4D N) (s₁ : ZMod (N 1)) (ν : Fin 4) (hν : (1 : Fin 4) < ν),
        U₁ (Function.update z 1 s₁) ν hν = U₁ z ν hν := fun z s₁ ν hν ↦ by
      dsimp only [U₁]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Function.update_comm (by decide : (1 : Fin 4) ≠ 0) s₁ 0 z, Function.update_idem]
    have hw2 : U₁ (shiftSite4D y 2) 3 (by decide) = U₁ (shiftSite4D x 2) 3 (by decide) := by
      dsimp only [y]; rw [← update_shiftSite4D_comm x (by decide) tw, hu_eq]
    have hw3 : U₁ (shiftSite4D y 3) 2 (by decide) = U₁ (shiftSite4D x 3) 2 (by decide) := by
      dsimp only [y]; rw [← update_shiftSite4D_comm x (by decide) tw, hu_eq]
    rw [hw2, hw3, hu_eq x tw 3 (by decide), hu_eq x tw 2 (by decide)] at hc
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hc]; abel)
  have hU₁_per0 : ∀ (x : Site4D N) (b : Fin 4) (hb : (1 : Fin 4) < b),
      (∑ sb : ZMod (N b), U₁ (Function.update x b sb) b hb) = 0 := by
    intro x b hb
    have h0_eq : ∀ sb : ZMod (N b),
        U₁ (Function.update (0 : Site4D N) b sb) b hb =
          ∑ s₁ : ZMod (N 1), α₂ (torusPlaneSite ⟨(1, b), hb⟩ s₁ sb, ⟨(1, b), hb⟩) := fun sb ↦ by
      have hb0 : b ≠ 0 := (lt_trans (by decide : (0 : Fin 4) < 1) hb).ne'
      have hz : Function.update (0 : Site4D N) 0 0 = 0 :=
        Function.update_eq_self (0 : Fin 4) (0 : Site4D N)
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      congr 1; congr 1
      change Function.update (Function.update (Function.update (0 : Site4D N) b sb) 0 0) 1 s₁ =
        Function.update (Function.update (0 : Site4D N) 1 s₁) b sb
      rw [Function.update_comm hb0 sb (0 : ZMod (N 0)) (0 : Site4D N), hz]
      exact Function.update_comm hb.ne' sb s₁ (0 : Site4D N)
    have hsum0 : (∑ sb : ZMod (N b), U₁ (Function.update (0 : Site4D N) b sb) b hb) = 0 := by
      simp_rw [h0_eq]; rw [Finset.sum_comm]; exact hper₂ ⟨(1, b), hb⟩
    rcases fin4_gt_one_cases b hb with rfl | rfl
    · let g3 : ZMod (N 3) → Z := fun s₃ ↦
        ∑ s₂ : ZMod (N 2), U₁ (Function.update (Function.update x 3 s₃) 2 s₂) 2 hb
      have hstep3 : ∀ s₃ : ZMod (N 3), g3 (s₃ + 1) - g3 s₃ = 0 := fun s₃ ↦ by
        dsimp only [g3]
        rw [← Finset.sum_sub_distrib]
        have ht : ∀ s₂ : ZMod (N 2),
            U₁ (Function.update (Function.update x 3 (s₃ + 1)) 2 s₂) 2 hb -
              U₁ (Function.update (Function.update x 3 s₃) 2 s₂) 2 hb =
            U₁ (Function.update (Function.update x 3 s₃) 2 (s₂ + 1)) 3 (by decide) -
              U₁ (Function.update (Function.update x 3 s₃) 2 s₂) 3 (by decide) := fun s₂ ↦ by
          set z := Function.update x 3 s₃
          have hs3 : Function.update x 3 (s₃ + 1) = shiftSite4D z 3 := by
            unfold shiftSite4D; simp [z]
          have hs2 : Function.update z 2 (s₂ + 1) = shiftSite4D (Function.update z 2 s₂) 2 := by
            unfold shiftSite4D; simp
          rw [hs3, update_shiftSite4D_comm z (by decide) s₂, hs2]
          exact (hU₁_curl (Function.update z 2 s₂)).symm
        simp_rw [ht, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 2)))
          (fun s₂ ↦ U₁ (Function.update (Function.update x 3 s₃) 2 s₂) 3 (by decide)))
      have htele := zmodArcSum_tele g3 (x 3)
      simp_rw [hstep3] at htele
      unfold zmodArcSum at htele
      simp only [Finset.sum_const_zero] at htele
      have hg0 : g3 (x 3) = g3 0 := eq_of_sub_eq_zero htele.symm
      dsimp only [g3] at hg0
      rw [Function.update_eq_self] at hg0
      rw [hg0]
      have hz : ∀ s₂ : ZMod (N 2),
          U₁ (Function.update (Function.update x 3 0) 2 s₂) 2 hb =
            U₁ (Function.update (0 : Site4D N) 2 s₂) 2 hb := fun s₂ ↦ by
        dsimp only [U₁]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        congr 1; congr 1; funext μ; fin_cases μ <;> simp
      simp_rw [hz]; exact hsum0
    · let g2 : ZMod (N 2) → Z := fun s₂ ↦
        ∑ s₃ : ZMod (N 3), U₁ (Function.update (Function.update x 2 s₂) 3 s₃) 3 hb
      have hstep2 : ∀ s₂ : ZMod (N 2), g2 (s₂ + 1) - g2 s₂ = 0 := fun s₂ ↦ by
        dsimp only [g2]
        rw [← Finset.sum_sub_distrib]
        have ht : ∀ s₃ : ZMod (N 3),
            U₁ (Function.update (Function.update x 2 (s₂ + 1)) 3 s₃) 3 hb -
              U₁ (Function.update (Function.update x 2 s₂) 3 s₃) 3 hb =
            U₁ (Function.update (Function.update x 2 s₂) 3 (s₃ + 1)) 2 (by decide) -
              U₁ (Function.update (Function.update x 2 s₂) 3 s₃) 2 (by decide) := fun s₃ ↦ by
          set z := Function.update x 2 s₂
          have hs2 : Function.update x 2 (s₂ + 1) = shiftSite4D z 2 := by
            unfold shiftSite4D; simp [z]
          have hs3 : Function.update z 3 (s₃ + 1) = shiftSite4D (Function.update z 3 s₃) 3 := by
            unfold shiftSite4D; simp
          rw [hs2, update_shiftSite4D_comm z (by decide) s₃, hs3]
          exact hU₁_curl (Function.update z 3 s₃)
        simp_rw [ht, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 3)))
          (fun s₃ ↦ U₁ (Function.update (Function.update x 2 s₂) 3 s₃) 2 (by decide)))
      have htele := zmodArcSum_tele g2 (x 2)
      simp_rw [hstep2] at htele
      unfold zmodArcSum at htele
      simp only [Finset.sum_const_zero] at htele
      have hg0 : g2 (x 2) = g2 0 := eq_of_sub_eq_zero htele.symm
      dsimp only [g2] at hg0
      rw [Function.update_eq_self] at hg0
      rw [hg0]
      have hz : ∀ s₃ : ZMod (N 3),
          U₁ (Function.update (Function.update x 2 0) 3 s₃) 3 hb =
            U₁ (Function.update (0 : Site4D N) 3 s₃) 3 hb := fun s₃ ↦ by
        dsimp only [U₁]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        congr 1; congr 1; funext μ; fin_cases μ <;> simp
      simp_rw [hz]; exact hsum0
  let Ψ : Site4D N → Z := fun x ↦
    let y := Function.update (Function.update x 0 0) 1 0
    zmodArcSum (fun s₂ ↦ U₁ (Function.update y 2 s₂) 2 (by decide)) (y 2) +
    zmodArcSum (fun s₃ ↦ U₁ (Function.update (Function.update y 2 0) 3 s₃) 3 (by decide)) (y 3)
  have hΨ_ind0 : ∀ x : Site4D N, Ψ (shiftSite4D x 0) = Ψ x := fun x ↦ by
    have hu0 : Function.update (shiftSite4D x 0) 0 0 = Function.update x 0 0 :=
      Function.update_idem _ _ x
    dsimp only [Ψ]
    rw [hu0]
  have hΨ_diff : ∀ (x : Site4D N) (ν : Fin 4) (hν : (1 : Fin 4) < ν),
      Ψ (shiftSite4D x ν) - Ψ x = U₁ x ν hν := by
    intro x ν hν
    set y := Function.update (Function.update x 0 0) 1 0
    have hy_sh : Function.update (Function.update (shiftSite4D x ν) 0 0) 1 0 = shiftSite4D y ν := by
      have hν0 : (0 : Fin 4) ≠ ν := ne_of_lt (lt_trans (by decide) hν)
      rw [update_shiftSite4D_comm x hν0 0,
        update_shiftSite4D_comm (Function.update x 0 0) (ne_of_lt hν) 0]
    have hUy : U₁ y ν hν = U₁ x ν hν := by
      dsimp only [U₁, y]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      congr 1; congr 1; funext μ; fin_cases μ <;> simp
    rcases fin4_gt_one_cases ν hν with rfl | rfl
    · dsimp only [Ψ]
      rw [hy_sh]
      have hs2 : (shiftSite4D y 2) 2 = y 2 + 1 := by simp [shiftSite4D]
      have hs3 : (shiftSite4D y 2) 3 = y 3 := by simp [shiftSite4D]
      have hu2 : ∀ s₂, Function.update (shiftSite4D y 2) 2 s₂ = Function.update y 2 s₂ :=
        fun _ ↦ Function.update_idem _ _ y
      simp only [hs2, hs3, hu2]
      have h1d := zmodArcSum_add_one (fun s₂ ↦ U₁ (Function.update y 2 s₂) 2 (by decide)) (y 2)
      rw [hU₁_per0 y 2 (by decide), Function.update_eq_self] at h1d
      simp only [ite_self, sub_zero] at h1d
      rw [← hUy]; exact eq_of_sub_eq_zero (by rw [← h1d]; abel)
    · dsimp only [Ψ]
      rw [hy_sh]
      have hs2 : (shiftSite4D y 3) 2 = y 2 := by simp [shiftSite4D]
      have hs3 : (shiftSite4D y 3) 3 = y 3 + 1 := by simp [shiftSite4D]
      have hu30 : Function.update (shiftSite4D y 3) 2 0 = shiftSite4D (Function.update y 2 0) 3 :=
        update_shiftSite4D_comm y (by decide) 0
      have hu3s : ∀ s₃, Function.update (shiftSite4D (Function.update y 2 0) 3) 3 s₃ =
          Function.update (Function.update y 2 0) 3 s₃ :=
        fun _ ↦ Function.update_idem _ _ (Function.update y 2 0)
      simp only [hs2, hs3, hu30, hu3s]
      have htele : zmodArcSum (fun s₂ ↦ U₁ (Function.update (shiftSite4D y 3) 2 s₂) 2 (by decide))
            (y 2) -
          zmodArcSum (fun s₂ ↦ U₁ (Function.update y 2 s₂) 2 (by decide)) (y 2) =
          U₁ y 3 (by decide) - U₁ (Function.update y 2 0) 3 (by decide) := by
        unfold zmodArcSum
        rw [← Finset.sum_sub_distrib]
        have hc_step : ∀ k : Fin (y 2).val,
            U₁ (Function.update (shiftSite4D y 3) 2 (k.val : ZMod (N 2))) 2 (by decide) -
              U₁ (Function.update y 2 (k.val : ZMod (N 2))) 2 (by decide) =
            U₁ (Function.update y 2 ((k.val : ZMod (N 2)) + 1)) 3 (by decide) -
              U₁ (Function.update y 2 (k.val : ZMod (N 2))) 3 (by decide) := fun k ↦ by
          rw [update_shiftSite4D_comm y (by decide) (k.val : ZMod (N 2))]
          have hsh2 : Function.update y 2 ((k.val : ZMod (N 2)) + 1) =
              shiftSite4D (Function.update y 2 (k.val : ZMod (N 2))) 2 := by
            unfold shiftSite4D; simp
          rw [hsh2]
          exact (hU₁_curl (Function.update y 2 (k.val : ZMod (N 2)))).symm
        simp_rw [hc_step]
        rw [arc_tele_nat (fun s₂ ↦ U₁ (Function.update y 2 s₂) 3 (by decide)) (y 2).val,
          ZMod.natCast_zmod_val, Function.update_eq_self]
      have h1d := zmodArcSum_add_one
        (fun s₃ ↦ U₁ (Function.update (Function.update y 2 0) 3 s₃) 3 (by decide)) (y 3)
      have hfix : Function.update (Function.update y 2 0) 3 (y 3) = Function.update y 2 0 := by
        funext μ; fin_cases μ <;> simp
      rw [hU₁_per0 (Function.update y 2 0) 3 (by decide), hfix] at h1d
      simp only [ite_self, sub_zero] at h1d
      rw [← hUy]
      exact eq_of_sub_eq_zero (by
        have hsum : (zmodArcSum (fun s₂ ↦ U₁ (Function.update (shiftSite4D y 3) 2 s₂) 2 (by decide))
              (y 2) +
            zmodArcSum (fun s₃ ↦ U₁ (Function.update (Function.update y 2 0) 3 s₃) 3 (by decide))
              (y 3 + 1)) -
          (zmodArcSum (fun s₂ ↦ U₁ (Function.update y 2 s₂) 2 (by decide)) (y 2) +
            zmodArcSum (fun s₃ ↦ U₁ (Function.update (Function.update y 2 0) 3 s₃) 3 (by decide))
              (y 3)) - U₁ y 3 (by decide) =
          (zmodArcSum (fun s₂ ↦ U₁ (Function.update (shiftSite4D y 3) 2 s₂) 2 (by decide)) (y 2) -
            zmodArcSum (fun s₂ ↦ U₁ (Function.update y 2 s₂) 2 (by decide)) (y 2)) +
          (zmodArcSum (fun s₃ ↦ U₁ (Function.update (Function.update y 2 0) 3 s₃) 3 (by decide))
              (y 3 + 1) -
            zmodArcSum (fun s₃ ↦ U₁ (Function.update (Function.update y 2 0) 3 s₃) 3 (by decide))
              (y 3)) - U₁ y 3 (by decide) := by abel
        rw [hsum, htele, h1d]; abel)
  let η₁B : Link4D N → Z := fun e ↦
    if e.2 = 1 ∧ (e.1 1).val + 1 = N 1 then -Ψ e.1 else 0
  refine ⟨η₁A + η₁B, ?_, ?_⟩
  · intro x a b hab hne23
    rw [map_add]
    have hsub : (α₂ - (torusD1 N Z η₁A + torusD1 N Z η₁B)) (x, ⟨(a, b), hab⟩) =
        β₁ (x, ⟨(a, b), hab⟩) - torusD1 N Z η₁B (x, ⟨(a, b), hab⟩) := by
      simp only [β₁, Pi.sub_apply, Pi.add_apply]; abel
    rw [hsub]
    rcases fin4_lt_pair_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hβ₁_0 x 1 (by decide)]
      change 0 - ((η₁B (shiftSite4D x 0, 1) - η₁B (x, 1)) -
        (η₁B (shiftSite4D x 1, 0) - η₁B (x, 0))) = 0
      have hs01 : (shiftSite4D x 0) 1 = x 1 := by simp [shiftSite4D]
      simp only [η₁B, (by decide : (0 : Fin 4) ≠ 1), false_and, ↓reduceIte, true_and, hs01,
        hΨ_ind0 x, sub_self]
    · rw [hβ₁_0 x 2 (by decide)]
      change 0 - ((η₁B (shiftSite4D x 0, 2) - η₁B (x, 2)) -
        (η₁B (shiftSite4D x 2, 0) - η₁B (x, 0))) = 0
      simp [η₁B]
    · rw [hβ₁_0 x 3 (by decide)]
      change 0 - ((η₁B (shiftSite4D x 0, 3) - η₁B (x, 3)) -
        (η₁B (shiftSite4D x 3, 0) - η₁B (x, 0))) = 0
      simp [η₁B]
    · rw [hβ₁_1 x 2 (by decide)]
      change (if (x 1).val + 1 = N 1 then U₁ x 2 (by decide) else 0) -
        ((η₁B (shiftSite4D x 1, 2) - η₁B (x, 2)) -
          (η₁B (shiftSite4D x 2, 1) - η₁B (x, 1))) = 0
      have hs21 : (shiftSite4D x 2) 1 = x 1 := by simp [shiftSite4D]
      simp only [η₁B, (by decide : (2 : Fin 4) ≠ 1), false_and, ↓reduceIte, sub_self, zero_sub,
        true_and, hs21]
      by_cases hw : (x 1).val + 1 = N 1
      · simp only [hw, ↓reduceIte]
        have hd := hΨ_diff x 2 (by decide)
        exact eq_of_sub_eq_zero (by
          have : U₁ x 2 (by decide) - -(-Ψ (shiftSite4D x 2) - -Ψ x) - 0 =
              U₁ x 2 (by decide) - (Ψ (shiftSite4D x 2) - Ψ x) := by abel
          rw [this, hd, sub_self])
      · simp [hw]
    · rw [hβ₁_1 x 3 (by decide)]
      change (if (x 1).val + 1 = N 1 then U₁ x 3 (by decide) else 0) -
        ((η₁B (shiftSite4D x 1, 3) - η₁B (x, 3)) -
          (η₁B (shiftSite4D x 3, 1) - η₁B (x, 1))) = 0
      have hs31 : (shiftSite4D x 3) 1 = x 1 := by simp [shiftSite4D]
      simp only [η₁B, (by decide : (3 : Fin 4) ≠ 1), false_and, ↓reduceIte, sub_self, zero_sub,
        true_and, hs31]
      by_cases hw : (x 1).val + 1 = N 1
      · simp only [hw, ↓reduceIte]
        have hd := hΨ_diff x 3 (by decide)
        exact eq_of_sub_eq_zero (by
          have : U₁ x 3 (by decide) - -(-Ψ (shiftSite4D x 3) - -Ψ x) - 0 =
              U₁ x 3 (by decide) - (Ψ (shiftSite4D x 3) - Ψ x) := by abel
          rw [this, hd, sub_self])
      · simp [hw]
    · exact absurd rfl hne23
  · intro x
    rw [map_add]
    have hsub : (α₂ - (torusD1 N Z η₁A + torusD1 N Z η₁B)) (x, ⟨(2, 3), by decide⟩) =
        β₁ (x, ⟨(2, 3), by decide⟩) - torusD1 N Z η₁B (x, ⟨(2, 3), by decide⟩) := by
      simp only [β₁, Pi.sub_apply, Pi.add_apply]; abel
    rw [hsub, hβ₁_23 x]
    have hd0 : torusD1 N Z η₁B (x, ⟨(2, 3), by decide⟩) = 0 := by
      change (η₁B (shiftSite4D x 2, 3) - η₁B (x, 3)) -
        (η₁B (shiftSite4D x 3, 2) - η₁B (x, 2)) = 0
      simp [η₁B]
    rw [hd0, sub_zero]

private lemma torus4D_step2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α₃ : Plaquette4D N → Z)
    (hper₃ : torusFluxPeriod N Z ⟨(2, 3), by decide⟩ α₃ = 0)
    (hzero : ∀ (x : Site4D N) (a b : Fin 4) (hab : a < b),
      (a, b) ≠ (2, 3) → α₃ (x, ⟨(a, b), hab⟩) = 0)
    (hdep : ∀ x : Site4D N, α₃ (x, ⟨(2, 3), by decide⟩) =
      α₃ (Function.update (Function.update (0 : Site4D N) 2 (x 2)) 3 (x 3),
        ⟨(2, 3), by decide⟩)) :
    ∃ η : Link4D N → Z, α₃ = torusD1 N Z η := by
  let H : ZMod (N 2) → ZMod (N 3) → Z := fun s₂ s₃ ↦
    α₃ (Function.update (Function.update (0 : Site4D N) 2 s₂) 3 s₃, ⟨(2, 3), by decide⟩)
  have hsumH : ∑ s₂ : ZMod (N 2), ∑ s₃ : ZMod (N 3), H s₂ s₃ = 0 := hper₃
  let W₃ : ZMod (N 3) → Z := fun s₃ ↦ ∑ s₂ : ZMod (N 2), H s₂ s₃
  have hW₃ : ∑ s₃ : ZMod (N 3), W₃ s₃ = 0 := by
    change ∑ s₃ : ZMod (N 3), ∑ s₂ : ZMod (N 2), H s₂ s₃ = 0
    rw [Finset.sum_comm]
    exact hsumH
  let A : ZMod (N 3) → Z := fun t ↦ zmodArcSum W₃ t
  have hA : ∀ t : ZMod (N 3), A (t + 1) - A t = W₃ t := by
    intro t
    have h := zmodArcSum_add_one W₃ t
    rw [hW₃, ite_self, sub_zero] at h
    exact h
  let G : Site4D N → Z := fun x ↦ zmodArcSum (fun s₂ ↦ H s₂ (x 3)) (x 2)
  let η : Link4D N → Z := fun e ↦
    if e.2 = 3 then G e.1 else if e.2 = 2 ∧ (e.1 2).val + 1 = N 2 then -A (e.1 3) else 0
  have hη0 : ∀ y : Site4D N, η (y, 0) = 0 := by
    intro y; simp [η]
  have hη1 : ∀ y : Site4D N, η (y, 1) = 0 := by
    intro y; simp [η]
  have hη2 : ∀ y : Site4D N, η (y, 2) = if (y 2).val + 1 = N 2 then -A (y 3) else 0 := by
    intro y; simp [η]
  have hη3 : ∀ y : Site4D N, η (y, 3) = zmodArcSum (fun s₂ ↦ H s₂ (y 3)) (y 2) := by
    intro y; simp [η, G]
  have hsh : ∀ (y : Site4D N) (μ ν : Fin 4), μ ≠ ν → (shiftSite4D y μ) ν = y ν := by
    intro y μ ν h; exact Function.update_of_ne h.symm _ _
  have hshs : ∀ (y : Site4D N) (μ : Fin 4), (shiftSite4D y μ) μ = y μ + 1 := by
    intro y μ; exact Function.update_self _ _ _
  refine ⟨η, ?_⟩
  funext ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  change α₃ (x, ⟨(a, b), hab⟩) =
    (η (shiftSite4D x a, b) - η (x, b)) - (η (shiftSite4D x b, a) - η (x, a))
  rcases fin4_lt_pair_cases a b hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hzero x 0 1 hab (by decide), hη0, hη1, sub_self]
  · simp only [hzero x 0 2 hab (by decide), hη0, hη2, hsh x 0 2 (by decide),
      hsh x 0 3 (by decide), sub_self]
  · simp only [hzero x 0 3 hab (by decide), hη0, hη3, hsh x 0 2 (by decide),
      hsh x 0 3 (by decide), sub_self]
  · simp only [hzero x 1 2 hab (by decide), hη1, hη2, hsh x 1 2 (by decide),
      hsh x 1 3 (by decide), sub_self]
  · simp only [hzero x 1 3 hab (by decide), hη1, hη3, hsh x 1 2 (by decide),
      hsh x 1 3 (by decide), sub_self]
  · rw [hη3, hη3, hη2, hη2, hsh x 2 3 (by decide), hshs x 2, hsh x 3 2 (by decide),
      hshs x 3, hdep x]
    change H (x 2) (x 3) = _
    rw [zmodArcSum_add_one (fun s₂ ↦ H s₂ (x 3)) (x 2)]
    have hA₃ : A (x 3 + 1) - A (x 3) = ∑ s₂ : ZMod (N 2), H s₂ (x 3) := hA (x 3)
    by_cases hw : (x 2).val + 1 = N 2
    · simp only [hw, ↓reduceIte]
      rw [← hA₃]
      abel
    · simp only [hw, ↓reduceIte]
      abel

/-- **`Q1a`.** On the discrete four-torus, a closed 2-cochain whose six flux periods vanish is a
1-coboundary. -/
theorem torus4D_exact_of_closed_of_fluxPeriods_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z) (hcl : torusD2 N Z α = 0)
    (hper : ∀ pl : Plane4D, torusFluxPeriod N Z pl α = 0) :
    ∃ η : Link4D N → Z, α = torusD1 N Z η := by
  obtain ⟨η₀, h0zero, h0ind⟩ := torus4D_step0B α hcl hper
  have hcl₂ : torusD2 N Z (α - torusD1 N Z η₀) = 0 := by
    rw [map_sub, hcl, torusD2_comp_torusD1, sub_zero]
  have hper₂ : ∀ pl : Plane4D, torusFluxPeriod N Z pl (α - torusD1 N Z η₀) = 0 := by
    intro pl
    rw [map_sub, hper pl, torusFluxPeriod_torusD1, sub_zero]
  have hind₂ : ∀ (x : Site4D N) (a b : Fin 4) (_ha : (0 : Fin 4) < a) (hab : a < b),
      (α - torusD1 N Z η₀) (Function.update x 0 0, ⟨(a, b), hab⟩) =
        (α - torusD1 N Z η₀) (x, ⟨(a, b), hab⟩) := by
    intro x a b ha hab
    rw [h0ind x a b ha hab, h0ind (Function.update x 0 0) a b ha hab, Function.update_idem]
  obtain ⟨η₁, h1zero, h123⟩ := torus4D_step1 (α - torusD1 N Z η₀) hcl₂ hper₂ h0zero hind₂
  have hper₃ : torusFluxPeriod N Z ⟨(2, 3), by decide⟩
      (α - torusD1 N Z η₀ - torusD1 N Z η₁) = 0 := by
    rw [map_sub, hper₂, torusFluxPeriod_torusD1, sub_zero]
  have hdep : ∀ x : Site4D N,
      (α - torusD1 N Z η₀ - torusD1 N Z η₁) (x, ⟨(2, 3), by decide⟩) =
        (α - torusD1 N Z η₀ - torusD1 N Z η₁)
          (Function.update (Function.update (0 : Site4D N) 2 (x 2)) 3 (x 3),
            ⟨(2, 3), by decide⟩) := by
    intro x
    have hs : Function.update (Function.update x 0 0) 1 0 =
        Function.update (Function.update (Function.update
          (Function.update (0 : Site4D N) 2 (x 2)) 3 (x 3)) 0 0) 1 0 := by
      funext μ; fin_cases μ <;> simp
    rw [h123 x, h123, hs]
  obtain ⟨η₂, h2⟩ := torus4D_step2 _ hper₃ h1zero hdep
  refine ⟨η₀ + η₁ + η₂, ?_⟩
  rw [map_add, map_add, ← h2]
  abel

/-- **`Q1b`.** Every closed 2-cochain on the discrete four-torus is a 1-coboundary plus the flux
sheet of its six periods. -/
theorem torus4D_closed_eq_torusD1_add_fluxSheet {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z) (hcl : torusD2 N Z α = 0) :
    ∃ η : Link4D N → Z,
      α = torusD1 N Z η + torusFluxSheet N (fun pl ↦ torusFluxPeriod N Z pl α) := by
  obtain ⟨η, hη⟩ := torus4D_exact_of_closed_of_fluxPeriods_zero
    (α - torusFluxSheet N (fun pl ↦ torusFluxPeriod N Z pl α))
    (by rw [map_sub, hcl, torusD2_torusFluxSheet, sub_zero])
    (by intro pl; simp only [map_sub, torusFluxPeriod_torusFluxSheet, sub_self])
  exact ⟨η, by rw [← hη]; abel⟩

private def torusFluxPeriodsHom (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*)
    [AddCommGroup Z] : (torusD2 N Z).ker →+ (Plane4D → Z) where
  toFun α pl := torusFluxPeriod N Z pl α.1
  map_zero' := by funext pl; simp
  map_add' _ _ := by funext pl; simp

private lemma torusFluxPeriodsHom_le_ker (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*)
    [AddCommGroup Z] :
    (torusD1 N Z).range.comap (torusD2 N Z).ker.subtype ≤ (torusFluxPeriodsHom N Z).ker := by
  rintro ⟨α, _⟩ ⟨ω, hω⟩
  rw [AddMonoidHom.mem_ker]
  funext pl
  change torusFluxPeriod N Z pl α = 0
  have hω' : torusD1 N Z ω = α := hω
  rw [← hω', torusFluxPeriod_torusD1]

private def torusFluxPeriodsH2 (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*)
    [AddCommGroup Z] : TorusH2 N Z →+ (Plane4D → Z) :=
  QuotientAddGroup.lift _ (torusFluxPeriodsHom N Z) (torusFluxPeriodsHom_le_ker N Z)

private lemma torusFluxPeriodsH2_injective (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*)
    [AddCommGroup Z] : Function.Injective (torusFluxPeriodsH2 N Z) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨η, hη⟩ := torus4D_exact_of_closed_of_fluxPeriods_zero α.1
    (AddMonoidHom.mem_ker.mp α.2) (congrFun hc)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  exact ⟨η, hη.symm⟩

private lemma torusFluxPeriodsH2_surjective (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*)
    [AddCommGroup Z] : Function.Surjective (torusFluxPeriodsH2 N Z) := by
  intro f
  refine ⟨QuotientAddGroup.mk ⟨torusFluxSheet N f,
    AddMonoidHom.mem_ker.mpr (torusD2_torusFluxSheet f)⟩, ?_⟩
  funext pl
  exact torusFluxPeriod_torusFluxSheet f pl

/-- **`Q1c`.** The second cohomology of the discrete four-torus with coefficients in `Z` is
`Plane4D → Z`, by the six flux periods. -/
def torus4DFluxIso (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*) [AddCommGroup Z] :
    TorusH2 N Z ≃+ (Plane4D → Z) :=
  AddEquiv.ofBijective (torusFluxPeriodsH2 N Z)
    ⟨torusFluxPeriodsH2_injective N Z, torusFluxPeriodsH2_surjective N Z⟩

/-- The value of `torus4DFluxIso` on the class of a closed `α` at the plane `pl` is the flux
period of `α` on `pl`. -/
theorem torus4DFluxIso_mk {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Z : Type*} [AddCommGroup Z]
    (α : Plaquette4D N → Z) (hα : α ∈ (torusD2 N Z).ker) (pl : Plane4D) :
    torus4DFluxIso N Z (QuotientAddGroup.mk ⟨α, hα⟩) pl = torusFluxPeriod N Z pl α :=
  rfl

/-- **`Q1d`.** `Nat.card (TorusH2 N Z) = Nat.card Z ^ 6`, through `torus4DFluxIso`. -/
theorem torus4D_H2_card (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*) [AddCommGroup Z] :
    Nat.card (TorusH2 N Z) = Nat.card Z ^ 6 := by
  rw [Nat.card_congr (torus4DFluxIso N Z).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Plane4D), card_orientedPlanes4D]

/-- **`Q1d`** at `Z = ZMod 2`: `Nat.card (TorusH2 N (ZMod 2)) = 64` for every `N`. -/
theorem torus4D_H2_card_zmod_two (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Nat.card (TorusH2 N (ZMod 2)) = 64 :=
  calc Nat.card (TorusH2 N (ZMod 2)) = Nat.card (ZMod 2) ^ 6 := torus4D_H2_card N (ZMod 2)
    _ = 2 ^ 6 := by rw [Nat.card_zmod]
    _ = 64 := by norm_num

/-- **`Q1e`.** The flux sheet of `torusFluxSheet` moved to the site `c`: the value `f p.2` at a
plaquette whose two in-plane coordinates are those of `c`, and `0` elsewhere. -/
def shiftedFluxSheet {Z : Type*} [AddCommGroup Z] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (c : Site4D N) (f : Plane4D → Z) : Plaquette4D N → Z :=
  fun p ↦ if p.1 p.2.1.1 = c p.2.1.1 ∧ p.1 p.2.1.2 = c p.2.1.2 then f p.2 else 0

/-- The moved flux sheet is closed. -/
theorem torusD2_shiftedFluxSheet {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Z : Type*}
    [AddCommGroup Z] (c : Site4D N) (f : Plane4D → Z) :
    torusD2 N Z (shiftedFluxSheet N c f) = 0 := by
  funext ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
  have hpr : p < r := hpq.trans hqr
  have h1 : shiftSite4D x p q = x q := Function.update_of_ne (ne_of_lt hpq).symm _ _
  have h2 : shiftSite4D x p r = x r := Function.update_of_ne (ne_of_lt hpr).symm _ _
  have h3 : shiftSite4D x q p = x p := Function.update_of_ne (ne_of_lt hpq) _ _
  have h4 : shiftSite4D x q r = x r := Function.update_of_ne (ne_of_lt hqr).symm _ _
  have h5 : shiftSite4D x r p = x p := Function.update_of_ne (ne_of_lt hpr) _ _
  have h6 : shiftSite4D x r q = x q := Function.update_of_ne (ne_of_lt hqr) _ _
  simp [torusD2, shiftedFluxSheet, h1, h2, h3, h4, h5, h6]

/-- The six flux periods of the moved flux sheet are `f`. -/
theorem torusFluxPeriod_shiftedFluxSheet {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Z : Type*}
    [AddCommGroup Z] (c : Site4D N) (f : Plane4D → Z) (pl : Plane4D) :
    torusFluxPeriod N Z pl (shiftedFluxSheet N c f) = f pl := by
  rcases pl with ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := ne_of_lt hab
  unfold torusFluxPeriod shiftedFluxSheet
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hcoord : ∀ (t₁ : ZMod (N a)) (t₂ : ZMod (N b)),
      (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂ a = c a ∧
        torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂ b = c b) ↔ (t₁ = c a ∧ t₂ = c b) := by
    intro t₁ t₂
    simp [torusPlaneSite, hne]
  simp_rw [hcoord]
  rw [Finset.sum_eq_single (c a)]
  · rw [Finset.sum_eq_single (c b)]
    · simp
    · intro t₂ _ ht₂; simp [ht₂]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro t₁ _ ht₁
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [ht₁]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- At `c = 0` the moved flux sheet is `torusFluxSheet N f`. -/
theorem shiftedFluxSheet_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Z : Type*}
    [AddCommGroup Z] (f : Plane4D → Z) : shiftedFluxSheet N 0 f = torusFluxSheet N f :=
  rfl

/-- Every closed `α` is a 1-coboundary plus the flux sheet of its six periods moved to `c`. -/
theorem torus4D_closed_eq_torusD1_add_shiftedFluxSheet {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (c : Site4D N) (α : Plaquette4D N → Z)
    (hcl : torusD2 N Z α = 0) :
    ∃ η : Link4D N → Z,
      α = torusD1 N Z η + shiftedFluxSheet N c (fun pl ↦ torusFluxPeriod N Z pl α) := by
  obtain ⟨η, hη⟩ := torus4D_exact_of_closed_of_fluxPeriods_zero
    (α - shiftedFluxSheet N c (fun pl ↦ torusFluxPeriod N Z pl α))
    (by rw [map_sub, hcl, torusD2_shiftedFluxSheet, sub_zero])
    (by intro pl; simp only [map_sub, torusFluxPeriod_shiftedFluxSheet, sub_self])
  exact ⟨η, by rw [← hη]; abel⟩

/-- The site of `cube4 (2 * n)` whose four coordinates are `n`. -/
def antipodalSite4D (n : ℕ) : Site4D (cube4 (2 * n)) := fun _ ↦ (n : ZMod (2 * n))

/-- On `cube4 (2 * n)` the flux sheet moved to `antipodalSite4D n` vanishes at every plaquette
one of whose two in-plane coordinates has a value other than `n`. -/
theorem shiftedFluxSheet_antipodal_eq_zero {Z : Type*} [AddCommGroup Z] (n : ℕ) [NeZero n]
    (f : Plane4D → Z) (p : Plaquette4D (cube4 (2 * n)))
    (hp : (p.1 p.2.1.1).val ≠ n ∨ (p.1 p.2.1.2).val ≠ n) :
    shiftedFluxSheet (cube4 (2 * n)) (antipodalSite4D n) f p = 0 := by
  have hval : ∀ μ : Fin 4, (antipodalSite4D n μ).val = n := by
    intro μ
    exact ZMod.val_cast_of_lt (by change n < 2 * n; have := NeZero.pos n; omega)
  simp only [shiftedFluxSheet]
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  rcases hp with h | h
  · exact (h (by rw [h1, hval])).elim
  · exact (h (by rw [h2, hval])).elim

/-- On `cube4 (2 * n)` the flux sheet moved to `antipodalSite4D n` vanishes at every plaquette
whose base site has all four coordinate values below `n`. -/
theorem shiftedFluxSheet_antipodal_eq_zero_of_lt {Z : Type*} [AddCommGroup Z] (n : ℕ)
    [NeZero n] (f : Plane4D → Z) (p : Plaquette4D (cube4 (2 * n)))
    (hp : ∀ μ : Fin 4, (p.1 μ).val < n) :
    shiftedFluxSheet (cube4 (2 * n)) (antipodalSite4D n) f p = 0 :=
  shiftedFluxSheet_antipodal_eq_zero n f p (Or.inl (hp _).ne)

end TorusH2ExactClassification

end

end Aperanton.TorusH2ExactClassification4D
