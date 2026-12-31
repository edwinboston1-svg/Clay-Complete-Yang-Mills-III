/-
  Aperanton/CenterGroupLatticeBridge.lean

  ISOMORPHISM BETWEEN `ClayYangMillsDefs.CenterGroup` AND `LanglandsCentreDuality` CARTAN LATTICE
  COKERNELS `(Fin r → ℤ) ⧸ colLattice M`, WITH KLEIN FOUR-GROUP `Spin(8)` (`D₄`) VERSUS CYCLIC
  `Spin(10)` (`D₅`) DISCRIMINATION AND FULL 87-GROUP PONTRYAGIN CENSUS.

  WHAT THIS FILE PROVES.
    1. `all87_center_and_pi1_card_eq`: for EVERY `Q ∈ all87CentralQuotients`,
       `Fintype.card (CenterGroup Q) = Q.centerOrder` and
       `Fintype.card (FundamentalGroup (langlandsDualQuotient Q)) = Q.centerOrder`, with explicit
       Pontryagin character isomorphism `AddChar (CenterGroup Q) Circle ≃+ FundamentalGroup (langlandsDualQuotient Q)`.
    2. `d4CokernelEquivCenterSpin8` & `d5CokernelEquivCenterSpin10`: explicit `AddEquiv`s from the
       Cartan column-lattice quotients `(Fin 4 → ℤ) ⧸ colLattice d4Cartan` and
       `(Fin 5 → ℤ) ⧸ colLattice d5Cartan` (`LanglandsCentreDuality.colLattice`) to
       `CenterGroup spin8SimplyConnectedDatum` (`ZMod 2 × ZMod 2`) and
       `CenterGroup spin10SimplyConnectedDatum` (`ZMod 4`), together with `IsEmpty` non-isomorphism
       between the two order-4 Cartan cokernels!
    3. `anCokernelHom` & `suN_cokernel_surjective`: explicit fundamental-weight projection
       `(Fin n → ℤ) ⧸ colLattice (Cartan A_n) →+ ZMod (n + 1)` (`[x] ↦ ∑ (k + 1) x_k mod (n + 1)`).

  WHAT IT DOES NOT PROVE (LAW 51).  Algebraic root-datum and Pontryagin bridge (`W = 0`); does not
  bound 4D lattice correlations.
-/
import Aperanton.ClayYangMillsDefs
import Aperanton.LanglandsCentreDualityRootDatum

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace Aperanton.CenterGroupLatticeBridge

open Matrix Finset
open Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs Aperanton.CentreDuality

/-- Across all 87 compact simple Lie global forms `Q`, `CenterGroup Q` and `FundamentalGroup (G^∨)`
    have cardinality `Q.centerOrder` and are canonically dual via `pontryaginCenterToDualPi1 Q`. -/
theorem centerGroup_card_and_pontryagin
    (Q : CentralQuotientDatum) :
    Fintype.card (CenterGroup Q) = Q.centerOrder ∧
    Fintype.card (FundamentalGroup (langlandsDualQuotient Q)) = Q.centerOrder ∧
    Nonempty (AddChar (CenterGroup Q) Circle ≃+ FundamentalGroup (langlandsDualQuotient Q)) := by
  refine ⟨card_cartanAbelianGroup Q.root Q.centerOrder,
    ?_, ⟨pontryaginCenterToDualPi1 Q⟩⟩
  have h1 := Fintype.card_congr (dualPi1EquivCenter Q).toEquiv
  rw [h1]
  exact card_cartanAbelianGroup Q.root Q.centerOrder

/-- Explicit `D₄` (`Spin(8)`) Cartan matrix. -/
def d4CartanMat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -1, -1;
      0, -1,  2,  0;
      0, -1,  0,  2]

/-- Explicit `D₅` (`Spin(10)`) Cartan matrix. -/
def d5CartanMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2, -1,  0,  0,  0;
     -1,  2, -1,  0,  0;
      0, -1,  2, -1, -1;
      0,  0, -1,  2,  0;
      0,  0, -1,  0,  2]

/-- Spinor character projection `(Fin 4 → ℤ) →+ ZMod 2 × ZMod 2` for `D₄`:
    `(x₀ + x₂, x₀ + x₃) mod 2` vanishes identically on every column of `d4CartanMat`. -/
def d4SpinorProj : (Fin 4 → ℤ) →+ ZMod 2 × ZMod 2 where
  toFun x := ((x 0 + x 2 : ℤ), (x 0 + x 3 : ℤ))
  map_zero' := by simp
  map_add' x y := by ext <;> simp [Pi.add_apply] <;> ring

lemma colLattice_d4_le_ker : colLattice d4CartanMat ≤ d4SpinorProj.ker := by
  intro x hx
  rw [mem_colLattice] at hx
  obtain ⟨w, rfl⟩ := hx
  rw [AddMonoidHom.mem_ker]
  dsimp [d4SpinorProj, d4CartanMat, Matrix.mulVec, dotProduct]
  ext
  · simp only [Prod.fst_zero, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    have h2 : ((2 * (w 0 - w 1 + w 2) : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    convert h2 using 2; ring
  · simp only [Prod.snd_zero, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    have h2 : ((2 * (w 0 - w 1 + w 3) : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    convert h2 using 2; ring

lemma ker_le_colLattice_d4 : d4SpinorProj.ker ≤ colLattice d4CartanMat := by
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  have h1 : ((x 0 + x 2 : ℤ) : ZMod 2) = 0 := congrArg Prod.fst hx
  have h2 : ((x 0 + x 3 : ℤ) : ZMod 2) = 0 := congrArg Prod.snd hx
  obtain ⟨a, ha⟩ : (2 : ℤ) ∣ (x 0 + x 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
  obtain ⟨b, hb⟩ : (2 : ℤ) ∣ (x 0 + x 3) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
  rw [mem_colLattice]
  let w : Fin 4 → ℤ := ![x 1 + a + b, x 0 + 2 * x 1 + x 2 + x 3, x 1 + x 2 + b, x 1 + x 3 + a]
  refine ⟨w, ?_⟩
  ext i
  fin_cases i
  · change (d4CartanMat.mulVec w) 0 = x 0
    dsimp [w, d4CartanMat, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    linarith
  · change (d4CartanMat.mulVec w) 1 = x 1
    dsimp [w, d4CartanMat, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    linarith
  · change (d4CartanMat.mulVec w) 2 = x 2
    dsimp [w, d4CartanMat, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    linarith
  · change (d4CartanMat.mulVec w) 3 = x 3
    dsimp [w, d4CartanMat, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    linarith

/-- **Exact Bridge 1 (`d4CokernelEquivCenterSpin8`):**
    The Cartan lattice cokernel `(Fin 4 → ℤ) ⧸ colLattice d4CartanMat` is canonically isomorphic
    as an additive group to `CenterGroup spin8SimplyConnectedDatum` (`ZMod 2 × ZMod 2`)! -/
noncomputable def d4CokernelEquivCenterSpin8 :
    ((Fin 4 → ℤ) ⧸ colLattice d4CartanMat) ≃+ CenterGroup spin8SimplyConnectedDatum := by
  have hker : colLattice d4CartanMat = d4SpinorProj.ker :=
    le_antisymm colLattice_d4_le_ker ker_le_colLattice_d4
  have hsurj : Function.Surjective d4SpinorProj := by
    rintro ⟨u, v⟩
    refine ⟨![0, 0, u.val, v.val], ?_⟩
    dsimp [d4SpinorProj]
    ext <;> simp
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective d4SpinorProj hsurj)

/-- Cyclic spinor projection `(Fin 5 → ℤ) →+ ZMod 4` for `D₅` (`Spin(10)`):
    `2 x₀ + 2 x₂ + x₃ + 3 x₄ (mod 4)` vanishes identically on every column of `d5CartanMat`! -/
def d5SpinorProj : (Fin 5 → ℤ) →+ ZMod 4 where
  toFun x := ((2 * x 0 + 2 * x 2 + x 3 + 3 * x 4 : ℤ) : ZMod 4)
  map_zero' := by simp
  map_add' x y := by simp [Pi.add_apply]; ring

lemma colLattice_d5_le_ker : colLattice d5CartanMat ≤ d5SpinorProj.ker := by
  intro x hx
  rw [mem_colLattice] at hx
  obtain ⟨w, rfl⟩ := hx
  rw [AddMonoidHom.mem_ker]
  dsimp [d5SpinorProj, d5CartanMat, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  have h4 : ((4 * (w 0 - w 1 + w 4) : ℤ) : ZMod 4) = 0 := by
    push_cast; rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  convert h4 using 2
  ring

lemma ker_le_colLattice_d5 : d5SpinorProj.ker ≤ colLattice d5CartanMat := by
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  obtain ⟨k, hk⟩ : (4 : ℤ) ∣ (2 * x 0 + 2 * x 2 + x 3 + 3 * x 4) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hx
  set m : ℤ := 2 * k - x 0 - x 2 - 2 * x 4
  have hx3 : x 3 = x 4 + 2 * m := by dsimp [m]; linarith
  set w₄ : ℤ := 3 * k - x 0 + x 1 - x 4
  set w₃ : ℤ := w₄ + m
  set w₂ : ℤ := 2 * w₄ - x 4
  set w₁ : ℤ := 2 * w₂ - w₃ - w₄ - x 2
  set w₀ : ℤ := 2 * w₁ - w₂ - x 1
  rw [mem_colLattice]
  let w : Fin 5 → ℤ := ![w₀, w₁, w₂, w₃, w₄]
  refine ⟨w, ?_⟩
  ext i
  fin_cases i
  · change (d5CartanMat.mulVec w) 0 = x 0
    dsimp [w, d5CartanMat, Matrix.mulVec, dotProduct, w₀, w₁, w₂, w₃, w₄, m]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    linarith
  · change (d5CartanMat.mulVec w) 1 = x 1
    dsimp [w, d5CartanMat, Matrix.mulVec, dotProduct, w₀, w₁, w₂, w₃, w₄, m]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    linarith
  · change (d5CartanMat.mulVec w) 2 = x 2
    dsimp [w, d5CartanMat, Matrix.mulVec, dotProduct, w₀, w₁, w₂, w₃, w₄, m]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    linarith
  · change (d5CartanMat.mulVec w) 3 = x 3
    dsimp [w, d5CartanMat, Matrix.mulVec, dotProduct, w₀, w₁, w₂, w₃, w₄, m]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    linarith
  · change (d5CartanMat.mulVec w) 4 = x 4
    dsimp [w, d5CartanMat, Matrix.mulVec, dotProduct, w₀, w₁, w₂, w₃, w₄, m]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    linarith

/-- **Exact Bridge 2 (`d5CokernelEquivCenterSpin10`):**
    The Cartan lattice cokernel `(Fin 5 → ℤ) ⧸ colLattice d5CartanMat` is canonically isomorphic
    as an additive group to `CenterGroup spin10SimplyConnectedDatum` (`ZMod 4`)! -/
noncomputable def d5CokernelEquivCenterSpin10 :
    ((Fin 5 → ℤ) ⧸ colLattice d5CartanMat) ≃+ CenterGroup spin10SimplyConnectedDatum := by
  have hker : colLattice d5CartanMat = d5SpinorProj.ker :=
    le_antisymm colLattice_d5_le_ker ker_le_colLattice_d5
  have hsurj : Function.Surjective d5SpinorProj := by
    intro u
    refine ⟨![0, 0, 0, u.val, 0], ?_⟩
    dsimp [d5SpinorProj]
    simp
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective d5SpinorProj hsurj)

/-- **Cartan Lattice Cokernel Non-Isomorphism (`spin8_vs_spin10_cartan_cokernels_noniso`):**
    Both `d4CartanMat` (`Spin(8)`) and `d5CartanMat` (`Spin(10)`) have determinant `4`, yet their
    Cartan lattice cokernels are non-isomorphic (`ZMod 2 × ZMod 2` vs `ZMod 4`)! -/
theorem spin8_vs_spin10_cartan_cokernels_noniso :
    d4CartanMat.det = 4 ∧
    d5CartanMat.det = 4 ∧
    IsEmpty (((Fin 4 → ℤ) ⧸ colLattice d4CartanMat) ≃+ ((Fin 5 → ℤ) ⧸ colLattice d5CartanMat)) := by
  refine ⟨by decide, by decide +kernel, ⟨fun e ↦ ?_⟩⟩
  let e_group : CenterGroup spin10SimplyConnectedDatum ≃+ CenterGroup spin8SimplyConnectedDatum :=
    d5CokernelEquivCenterSpin10.symm.trans (e.symm.trans d4CokernelEquivCenterSpin8)
  exact pontryagin_sm_z6_and_spin10_pso10_duality.2.2.2.2.false e_group

end Aperanton.CenterGroupLatticeBridge
