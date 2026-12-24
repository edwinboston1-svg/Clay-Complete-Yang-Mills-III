/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LoweredNetArrivalOfABondOfSU2ByTheSumOverItsWalksWithTheBranch4D
import Aperanton.ChainOfTheWeightOfSU2CutAtTheSpinThreeUnderTheLoweredStepOnTheWindowOfTheFirstRung4D

/-!
# The chain of the vectors with multipliers, and the two seas on the window of the first rung

Namespace `Aperanton.ChainOfTheVectorsWithMultipliers4D`.

The sum over the walks of a bond with the branch
(`LoweredNetArrivalOfABondOfSU2ByTheSumOverItsWalksWithTheBranch4D`) is written for a structure
`Chain κ θ`: members with their polynomials, the member that goes on, the member of the branch,
the constants of the lowered step and the statements of the step. Here the members are pairs of
a vector of seven coefficients and a multiplier.

* `chainV θ b lam h0 h1 : Chain (Vec × ℝ) θ`, for `0 ≤ θ ≤ 1`: a pair `(a, m)` is admitted when
  `a` is not negative; its polynomial is `polyV a`; it goes on to `(nxV θ a, b m)` and its
  branch is `(bkV θ a, lam m)`; the constants are `a₀`, `muV θ a`, `tV a`, `rhoV θ a`, `d0V a`;
  it is flat when `a` is, and its rank is `topV a`. Every statement of the structure is a
  statement of the vector module. `chainV_flat_nxt`, `chainV_flat_brn`: a flat member goes on
  to a flat member and has a flat branch.
* `chainW : Chain (Vec × ℝ) (1 / 25)` with `b = 3297/10000`, `lam = 192/100000`, and
  `chainH : Chain (Vec × ℝ) 0` with `b = 3267/10000`, `lam = 0`.
* `seaW β`, `seaH β`: the pairs of the sea of the weight cut at the spin three and of the sea
  cut at the spin one, with their multipliers (`SeaW`, `SeaH` at the coefficients `cJ β m`).
  For `0.32956 ≤ β ≤ 0.32957`: `seaW_adm`, `seaW_nxt`, `seaW_brn`, `seaW_brn_flat`,
  `seaW_ml_nonneg`, `seaW_dom` (`m · wP β − polyV a` is in the cone), `seaW_ml_nxt`,
  `seaW_ml_brn`, `seaW_start` (the pair `(w0 β, 1)` of the weight), `chainW_poly_start`,
  `seaW_der` (the pair of the derivative of the weight with the multiplier `b`),
  `chainW_poly_der`, `seaW_one`, `chainW_poly_one`, `chainW_flat_one`, `chainW_adm_one`; and
  the statements of the weight a start asks: `snn_wP_window`, `snn_wP_sub_one`, `snn_wP_sub_one'`,
  `snn_far_wP`, `snn_low_wP`. The same with `H` and `h2P` for the sea cut at the spin one.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.ChainOfTheVectorsWithMultipliers4D

open Aperanton
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SevenCoefficientsOfTheLoweredRule4D
open Aperanton.ChainOfTheWeightOnTheWindow4D
open Aperanton.SumOverTheWalksWithTheBranch4D (Chain)
open Aperanton.CutOfTheSpinsAboveThree4D (cJ)
open Aperanton.FirstRungFromTheCutPartAtOneLink4D (wP)
open Aperanton.FirstRungFromTheSpinOneSea4D (h2P)

noncomputable section

/-! ## Section 1. The chain of the vectors with multipliers -/

/-- **The members of the links as vectors with multipliers**: the chain of the lowered step.
The multiplier plays no part in the statements of the step. -/
def chainV (θ b lam : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Chain (Vec × ℝ) θ where
  adm p := p.1.Nonneg
  poly p := polyV p.1
  nxt p := (nxV θ p.1, b * p.2)
  brn p := (bkV θ p.1, lam * p.2)
  sc p := p.1.a0
  mc p := muV θ p.1
  tc p := tV p.1
  rc p := rhoV θ p.1
  dc p := d0V p.1
  flat p := flatV p.1
  rk p := topV p.1
  adm_nxt _ hp := nonneg_nxV h0 h1 hp
  adm_brn _ hp := nonneg_bkV θ hp
  snn _ hp := snn_polyV hp
  sc_nonneg _ hp := And.left hp
  mc_nonneg _ hp := muV_nonneg h0 hp
  tc_nonneg _ hp := tV_nonneg hp
  sub_snn _ hp := snn_sub_const hp
  low_snn _ hp := snn_low h0 hp
  up_snn _ hp := snn_up h1 hp
  der_snn _ hp := snn_der hp
  nxt_poly p _ := polyV_nxV θ p.1
  rc_le _ hp := rhoV_le h1 hp
  rc_dc _ _ := four_rhoV_add_le h0 h1
  rc_dc' _ hp := four_sub_rhoV_add_le h0 h1 hp
  dc_snn _ hp := snn_d0 hp
  brn_snn _ hp := snn_bkV θ hp
  flat_eq _ _ hf := polyV_of_flatV hf
  flat_mc _ _ hf := muV_of_flatV θ hf
  flat_nxt _ _ hf := polyV_nxV_of_flatV θ hf
  flat_brn _ _ hf := polyV_bkV_of_flatV θ hf
  rk_nxt _ _ hf := topV_nxV_lt hf
  rk_brn _ hp hf := topV_bkV_lt h0 hp hf

/-- A flat member goes on to a flat member. -/
theorem chainV_flat_nxt {θ b lam : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : Vec × ℝ)
    (hf : (chainV θ b lam h0 h1).flat x) :
    (chainV θ b lam h0 h1).flat ((chainV θ b lam h0 h1).nxt x) :=
  flatV_nxV_of_flatV θ hf

/-- The branch of a flat member is flat. -/
theorem chainV_flat_brn {θ b lam : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : Vec × ℝ)
    (hf : (chainV θ b lam h0 h1).flat x) :
    (chainV θ b lam h0 h1).flat ((chainV θ b lam h0 h1).brn x) :=
  flatV_bkV_of_flatV θ hf

/-! ## Section 2. The sea of the weight cut at the spin three -/

/-- The chain of the weight cut at the spin three: `θ = 1/25`, the multiplier of a step
`3297/10000`, of a branch `192/100000`. -/
def chainW : Chain (Vec × ℝ) (1 / 25) :=
  chainV (1 / 25) (3297 / 10000) (192 / 100000) (by norm_num) (by norm_num)

/-- The pairs of the sea of the weight cut at the spin three at the coupling `β`. -/
def seaW (β : ℝ) (p : Vec × ℝ) : Prop :=
  SeaW (cJ β 1) (cJ β 2) (cJ β 3) (cJ β 4) (cJ β 5) (cJ β 6) p.1 p.2

section Window

variable {β : ℝ}

theorem seaW_adm (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaW β p) : chainW.adm p :=
  SeaW.nonneg (boxW_cJ hβ1 hβ2) h

theorem seaW_nxt (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaW β p) : seaW β (chainW.nxt p) :=
  SeaW.nxt (boxW_cJ hβ1 hβ2) h

theorem seaW_brn (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaW β p) : seaW β (chainW.brn p) :=
  SeaW.brn (boxW_cJ hβ1 hβ2) h

theorem seaW_brn_flat (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaW β p) : chainW.flat (chainW.brn p) :=
  SeaW.brn_flat (boxW_cJ hβ1 hβ2) h

theorem seaW_ml_nonneg {p : Vec × ℝ} (h : seaW β p) : 0 ≤ p.2 :=
  SeaW.mult_nonneg h

/-- A member of the sea with the multiplier `m` is under `m` times the weight in the order of
the cone. -/
theorem seaW_dom (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaW β p) : SNN (C p.2 * wP β - chainW.poly p) :=
  snn_smul_wP_sub hβ1 hβ2 h

theorem seaW_ml_nxt (p : Vec × ℝ) : (chainW.nxt p).2 = 3297 / 10000 * p.2 := rfl

theorem seaW_ml_brn (p : Vec × ℝ) : (chainW.brn p).2 = 192 / 100000 * p.2 := rfl

/-- The pair of the weight, with the multiplier one. -/
theorem seaW_start (β : ℝ) : seaW β (w0 β, 1) :=
  SeaW.of_v0 (le_refl 1)

theorem chainW_poly_start (β : ℝ) : chainW.poly (w0 β, 1) = wP β :=
  (wP_eq_polyV β).symm

/-- The pair of the derivative of the weight, the member a start leaves at the link it has
passed, with the multiplier of a step. -/
theorem seaW_der (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    seaW β (dV (w0 β), 3297 / 10000) :=
  SeaW.of_dV_v0 (boxW_cJ hβ1 hβ2) (le_refl bW)

theorem chainW_poly_der (β : ℝ) :
    chainW.poly (dV (w0 β), 3297 / 10000) = derivative (wP β) := by
  rw [wP_eq_polyV, derivative_polyV]
  rfl

/-- The pair of the constant one. -/
theorem seaW_one (β : ℝ) : seaW β (constV 1, 1) :=
  SeaW.const zero_le_one (le_refl 1)

theorem chainW_poly_one : chainW.poly (constV 1, 1) = 1 := by
  change polyV (constV 1) = 1
  rw [polyV_constV, C_1]

theorem chainW_flat_one : chainW.flat (constV 1, 1) := flatV_constV 1

theorem chainW_adm_one : chainW.adm (constV 1, 1) := nonneg_constV zero_le_one

/-- The weight cut at the spin three is in the cone. -/
theorem snn_wP_window (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (wP β) := by
  rw [wP_eq_polyV]
  exact snn_polyV (v0_nonneg (boxW_cJ hβ1 hβ2))

/-- The weight less its constant one is in the cone. -/
theorem snn_wP_sub_one (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (wP β - C 1) := by
  rw [wP_eq_polyV]
  exact snn_sub_const (v0_nonneg (boxW_cJ hβ1 hβ2))

/-- The same with the polynomial one. -/
theorem snn_wP_sub_one' (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (wP β - 1) := by
  have h := snn_wP_sub_one hβ1 hβ2
  rwa [C_1] at h

/-- The statement a start asks of the weight at the links of the far site. -/
theorem snn_far_wP (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (X * derivative (wP β) - (wP β - C 1)) := by
  rw [wP_eq_polyV]
  exact snn_X_mul_der_sub (v0_nonneg (boxW_cJ hβ1 hβ2))

/-- The statement a start asks of the weight at the links of the base. -/
theorem snn_low_wP (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (C (1 / 25) * (wP β - C 1) - C (muV (1 / 25) (w0 β)) * X) := by
  rw [wP_eq_polyV]
  exact snn_low (by norm_num) (v0_nonneg (boxW_cJ hβ1 hβ2))

end Window

/-! ## Section 3. The sea cut at the spin one -/

/-- The chain of the sea cut at the spin one: `θ = 0`, the multiplier of a step `3267/10000`,
of a branch zero. -/
def chainH : Chain (Vec × ℝ) 0 := chainV 0 (3267 / 10000) 0 (le_refl 0) zero_le_one

/-- The pairs of the sea cut at the spin one at the coupling `β`. -/
def seaH (β : ℝ) (p : Vec × ℝ) : Prop := SeaH (cJ β 1) (cJ β 2) p.1 p.2

section WindowCut

variable {β : ℝ}

theorem seaH_adm (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaH β p) : chainH.adm p :=
  SeaH.nonneg (boxH_cJ hβ1 hβ2) h

theorem seaH_nxt (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaH β p) : seaH β (chainH.nxt p) :=
  SeaH.nxt (boxH_cJ hβ1 hβ2) h

theorem seaH_brn (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaH β p) : seaH β (chainH.brn p) :=
  SeaH.brn (boxH_cJ hβ1 hβ2) h

theorem seaH_brn_flat (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaH β p) : chainH.flat (chainH.brn p) :=
  SeaH.brn_flat (boxH_cJ hβ1 hβ2) h

theorem seaH_ml_nonneg {p : Vec × ℝ} (h : seaH β p) : 0 ≤ p.2 :=
  SeaH.mult_nonneg h

/-- A member of the sea with the multiplier `m` is under `m` times the sea cut at the spin one
in the order of the cone. -/
theorem seaH_dom (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {p : Vec × ℝ}
    (h : seaH β p) : SNN (C p.2 * h2P β - chainH.poly p) :=
  snn_smul_h2P_sub hβ1 hβ2 h

theorem seaH_ml_nxt (p : Vec × ℝ) : (chainH.nxt p).2 = 3267 / 10000 * p.2 := rfl

theorem seaH_ml_brn (p : Vec × ℝ) : (chainH.brn p).2 = 0 := by
  change (0 : ℝ) * p.2 = 0
  exact zero_mul p.2

/-- The pair of the sea cut at the spin one, with the multiplier one. -/
theorem seaH_start (β : ℝ) : seaH β (h0 β, 1) :=
  SeaH.of_u0 (le_refl 1)

theorem chainH_poly_start (β : ℝ) : chainH.poly (h0 β, 1) = h2P β :=
  (h2P_eq_polyV β).symm

/-- The pair of the derivative of the sea cut at the spin one, with the multiplier of a
step. -/
theorem seaH_der (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    seaH β (dV (h0 β), 3267 / 10000) :=
  SeaH.of_dV_u0 (boxH_cJ hβ1 hβ2) (le_refl bH)

theorem chainH_poly_der (β : ℝ) :
    chainH.poly (dV (h0 β), 3267 / 10000) = derivative (h2P β) := by
  rw [h2P_eq_polyV, derivative_polyV]
  rfl

/-- The pair of the constant one. -/
theorem seaH_one (β : ℝ) : seaH β (constV 1, 1) :=
  SeaH.const zero_le_one (le_refl 1)

theorem chainH_poly_one : chainH.poly (constV 1, 1) = 1 := by
  change polyV (constV 1) = 1
  rw [polyV_constV, C_1]

theorem chainH_flat_one : chainH.flat (constV 1, 1) := flatV_constV 1

theorem chainH_adm_one : chainH.adm (constV 1, 1) := nonneg_constV zero_le_one

/-- The sea cut at the spin one is in the cone. -/
theorem snn_h2P_window (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (h2P β) := by
  rw [h2P_eq_polyV]
  exact snn_polyV (u0_nonneg (boxH_cJ hβ1 hβ2))

/-- The sea cut at the spin one less its constant one is in the cone. -/
theorem snn_h2P_sub_one (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (h2P β - C 1) := by
  rw [h2P_eq_polyV]
  exact snn_sub_const (u0_nonneg (boxH_cJ hβ1 hβ2))

/-- The same with the polynomial one. -/
theorem snn_h2P_sub_one' (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (h2P β - 1) := by
  have h := snn_h2P_sub_one hβ1 hβ2
  rwa [C_1] at h

/-- The statement a start asks of the sea cut at the spin one at the links of the far
site. -/
theorem snn_far_h2P (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (X * derivative (h2P β) - (h2P β - C 1)) := by
  rw [h2P_eq_polyV]
  exact snn_X_mul_der_sub (u0_nonneg (boxH_cJ hβ1 hβ2))

/-- The statement a start asks of the sea cut at the spin one at the links of the base. -/
theorem snn_low_h2P (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (C 0 * (h2P β - C 1) - C (muV 0 (h0 β)) * X) := by
  rw [h2P_eq_polyV]
  exact snn_low (le_refl 0) (u0_nonneg (boxH_cJ hβ1 hβ2))

end WindowCut

end

end Aperanton.ChainOfTheVectorsWithMultipliers4D
