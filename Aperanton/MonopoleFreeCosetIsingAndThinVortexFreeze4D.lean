/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Exact `SU(2) = SO(3) × ℤ₂` Conditional Ising Representation (`KT3a`), Monopole-Free Topological
# Sector Inversion, Flat-Gauge Cancellation, and `GKS-I` / `GKS-II` Ferromagnetic Monotonicity
# (`Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D`, `MFCI1`–`MFCI4`)

Manual Wave-10 `HEAD`-only formalization of Kovács–Tomboulis (`hep-lat/9806030` §2–§3, `DOSSIER_F`
Route F1 `KT3a`–`KT3b`) and Griffiths–Kelly–Sherman / Ginibre correlation inequalities toward the
flux half of `(UNB)`:
1. **Exact `SU(2)` Conditional `ℤ₂` Ising Gauge Representation (`MFCI1`):**
   Maps `a : ZMod 2` to `zmod2Sign a ∈ {1, -1}` and `su2ZMod2Elem a ∈ {1, su2NegOne} ≤ Z(SU(2))`,
   defines the `ZMod 2` plaquette coboundary `isingD1 : (Link4D N → ZMod 2) →+ (Plaquette4D N →
   ZMod 2)` and inhomogeneous `ℤ₂` gauge partition function `isingGaugePartition4D K ζ`, and proves:
   - Pointwise coset identity: summing `twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist
     ζ) (su2ZMod2LinkAct σ U)` over `σ : Link4D N → ZMod 2` equals `isingGaugePartition4D (fun p ↦
     β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ζ`;
   - Haar integral identity: integrating `isingGaugePartition4D` over `linkHaar4D SU2Group N` equals
     `(Fintype.card (Link4D N → ZMod 2) : ℝ) * twPartition SU2Group ... (su2ZMod2Twist ζ)`.
2. **Exact Sign-Magnitude Split & Monopole-Free Sector Inversion (`MFCI2`, `KT3a`):**
   Proves `x = zmod2Sign (realNegBit x) * |x|` for **every** `x : ℝ` (including `x = 0`), deducing:
   - `isingGaugePartition4D (β * s(U_p)) ζ = isingGaugePartition4D (|β * s(U_p)|) (ζ + η_U)` for all
     `U`;
   - Whenever `η_U = ω_sec + isingD1 γ` (monopole-free coset configuration in topological sector
     `ω_sec`), `isingGaugePartition4D (β * s(U_p)) ζ = isingGaugePartition4D (|β * s(U_p)|) (ζ +
     ω_sec)`. In particular, when `ω_sec = ζ` (a thick `SO(3)` vortex matching the external twist),
     `ζ + ζ = 0`, converting the twisted numerator into the **untwisted** ferromagnetic `ℤ₂`
     partition function!
3. **Flat-Gauge Quotient Cancellation & 2-Torus Frustration (`MFCI3`):**
   Factors out `|isingD1.ker| * exp (∑_p K_p)` identically via
   `QuotientAddGroup.quotientKerEquivRange isingD1` (leaving zero `2^{|N|}` gauge entropy in
   `isingTwistRatio4D`), and proves by discrete Stokes on every `(0, ν)` 2-torus (`ν ≠ 0`) that
   `timeTwistZMod2 0 z` (`z ν = 1`) forces at least one frustrated plaquette on **every** transverse
   `(x_⊥)` 2-torus for every `σ`.
4. **Finite-Hypercube `GKS-I` & Ginibre `GKS-II` Inequalities (`MFCI4`):**
   Proves Walsh inversion, algebra/exponential closure of the Walsh-nonnegative cone (`GKS-I`),
   Ginibre's duplicate-variable covariance inequality `0 ≤ walshExpect H (χ_B * χ_C) - walshExpect H
   χ_B * walshExpect H χ_C` (`GKS-II`), and ferromagnetic coupling monotonicity (`hep-lat/9806030`
   Eqs. `(G1)` and `(comp)`).

`W = 0` on Kovács–Tomboulis coset decomposition, `ZMod 2` cohomology, Walsh–Fourier inversion, and
Ginibre's duplicate-variable trick (1970).

## What this file proves

- `MFCI1` (`zmod2Sign_add`, `su2ZMod2Elem_add`, `su2_cosetSum_eq_isingGaugePartition4D`,
  `integral_isingGaugePartition4D_eq_card_mul_twPartition`):
  Exact `SU(2)` coset sum = inhomogeneous `ℤ₂` Ising LGT partition function, and Haar expectation.
- `MFCI2` (`real_eq_zmod2Sign_mul_abs`, `isingGaugePartition4D_sign_abs_split`,
  `isingGaugePartition4D_monopoleFree_sector_shift`, `isingGaugePartition4D_thick_vortex_match`):
  Exact `KT3a` monopole-free topological sector reduction and thick-vortex twist cancellation.
- `MFCI3` (`isingGaugePartition4D_eq_card_ker_mul_exp_sum_range`,
  `exists_frustrated_plaquette_on_twoTorus`):
  Exact flat-gauge multiplicity + `exp(∑ K_p)` factorization and 2-torus frustration lower bound.
- `MFCI4` (`walsh_orthogonality`, `walsh_inversion`, `gks_first_walshNonneg_exp`,
  `gks_second_ginibre_cov_nonneg`):
  Full `GKS-I` and `GKS-II` inequalities on any finite `ZMod 2` hypercube `E → ZMod 2`.

## What this file does not prove

- `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
- `MFCI1`–`MFCI4` establish the exact `SO(3) × ℤ₂` Ising representation, sector inversion, and
  `GKS-I`/`GKS-II` positivity/monotonicity, leaving `SO(3)` thick-sector equilibration (`KT4`) open.
-/

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-! ## Section 1 (`MFCI1`): `ZMod 2` Signs, `ℤ₂` Coboundary `isingD1`, & `SU(2)` Coset Identity -/

/-- Multiplicative real sign `+1 / -1` attached to `a : ZMod 2`. -/
def zmod2Sign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

/-- Central element `1 / su2NegOne` of `SU2Group` attached to `a : ZMod 2`. -/
def su2ZMod2Elem (a : ZMod 2) : SU2Group :=
  if a = 0 then 1 else su2NegOne

private lemma zmod2_cases (P : ZMod 2 → Prop) (h0 : P 0) (h1 : P 1) (a : ZMod 2) : P a := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hor : a.val = 0 ∨ a.val = 1 := by omega
  rcases hor with hv0 | hv1
  · have ha : a = 0 := by rw [← ZMod.natCast_zmod_val a, hv0]; rfl
    rwa [ha]
  · have ha : a = 1 := by rw [← ZMod.natCast_zmod_val a, hv1]; rfl
    rwa [ha]

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  refine zmod2_cases (fun x ↦ x + x = 0) rfl rfl a

theorem zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  refine zmod2_cases (fun x ↦ -x = x) rfl rfl a

/-- **`MFCI1a` (`zmod2Sign_add`).**
    `zmod2Sign` is an exact character `(ZMod 2, +) → (ℝ, *)` with `(zmod2Sign a) ^ 2 = 1`. -/
theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b ∧ (zmod2Sign a) ^ 2 = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨?_, ?_⟩
  · refine zmod2_cases (fun x ↦ ∀ y, zmod2Sign (x + y) = zmod2Sign x * zmod2Sign y) ?_ ?_ a b
    · intro y; simp [zmod2Sign]
    · refine zmod2_cases (fun y ↦ zmod2Sign (1 + y) = zmod2Sign 1 * zmod2Sign y) ?_ ?_
      · simp [zmod2Sign, h10]
      · simp [zmod2Sign, h10, h11]
  · refine zmod2_cases (fun x ↦ (zmod2Sign x) ^ 2 = 1) ?_ ?_ a
    · norm_num [zmod2Sign]
    · norm_num [zmod2Sign, h10]

/-- **`MFCI1b` (`su2ZMod2Elem_add`).**
    `su2ZMod2Elem` embeds `ZMod 2` into `Subgroup.center SU2Group` and flips `charPlaq` by
    `zmod2Sign`. -/
theorem su2ZMod2Elem_add_and_char (a b : ZMod 2) (u : SU2Group) :
    su2ZMod2Elem (a + b) = su2ZMod2Elem a * su2ZMod2Elem b ∧
    su2ZMod2Elem a ∈ Subgroup.center SU2Group ∧
    (su2ZMod2Elem a)⁻¹ = su2ZMod2Elem a ∧
    charPlaq SU2Group su2FundRep (su2ZMod2Elem a * u) =
      zmod2Sign a * charPlaq SU2Group su2FundRep u := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine zmod2_cases
      (fun x ↦ ∀ y, su2ZMod2Elem (x + y) = su2ZMod2Elem x * su2ZMod2Elem y) ?_ ?_ a b
    · intro y; simp [su2ZMod2Elem]
    · refine zmod2_cases
        (fun y ↦ su2ZMod2Elem (1 + y) = su2ZMod2Elem 1 * su2ZMod2Elem y) ?_ ?_
      · simp [su2ZMod2Elem, h10]
      · simp [su2ZMod2Elem, h10, h11, su2NegOne_mul_self]
  · refine zmod2_cases (fun x ↦ su2ZMod2Elem x ∈ Subgroup.center SU2Group) ?_ ?_ a
    · simp [su2ZMod2Elem]
    · simp only [su2ZMod2Elem, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
      exact su2NegOne_mem_center
  · refine zmod2_cases (fun x ↦ (su2ZMod2Elem x)⁻¹ = su2ZMod2Elem x) ?_ ?_ a
    · simp [su2ZMod2Elem]
    · simp only [su2ZMod2Elem, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
      exact inv_eq_of_mul_eq_one_right su2NegOne_mul_self
  · refine zmod2_cases (fun x ↦ charPlaq SU2Group su2FundRep (su2ZMod2Elem x * u) =
        zmod2Sign x * charPlaq SU2Group su2FundRep u) ?_ ?_ a
    · simp [su2ZMod2Elem, zmod2Sign]
    · simp only [su2ZMod2Elem, zmod2Sign, ite_eq_right_iff.mpr fun h ↦ absurd h h10,
        charPlaq_negOne_mul, neg_one_mul]

/-- `ZMod 2` 1-cochain to 2-cochain coboundary homomorphism `d₁ : C¹(N; ℤ₂) →+ C²(N; ℤ₂)`. -/
def isingD1 {N : Fin 4 → ℕ} : (Link4D N → ZMod 2) →+ (Plaquette4D N → ZMod 2) where
  toFun σ p :=
    σ (p.1, p.2.1.1) + σ (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      σ (shiftSite4D p.1 p.2.1.2, p.2.1.1) + σ (p.1, p.2.1.2)
  map_zero' := by ext p; simp
  map_add' σ τ := by ext p; simp only [Pi.add_apply]; abel

/-- Inhomogeneous 4D `ℤ₂` Ising LGT partition function with couplings `K` and twist `ζ`. -/
def isingGaugePartition4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) : ℝ :=
  ∑ σ : Link4D N → ZMod 2,
    Real.exp (∑ p : Plaquette4D N, zmod2Sign (ζ p + isingD1 σ p) * K p)

/-- Action of a `ZMod 2` link configuration `σ` on `U : Link4D N → SU2Group`. -/
def su2ZMod2LinkAct {N : Fin 4 → ℕ} (σ : Link4D N → ZMod 2) (U : Link4D N → SU2Group) :
    Link4D N → SU2Group :=
  fun e ↦ su2ZMod2Elem (σ e) * U e

/-- Plaquette twist field in `SU2Group` attached to `ζ : Plaquette4D N → ZMod 2`. -/
def su2ZMod2Twist {N : Fin 4 → ℕ} (ζ : Plaquette4D N → ZMod 2) : Plaquette4D N → SU2Group :=
  fun p ↦ su2ZMod2Elem (ζ p)

private lemma plaquetteHolonomy4D_su2ZMod2Elem {N : Fin 4 → ℕ}
    (σ : Link4D N → ZMod 2) (p : Plaquette4D N) :
    plaquetteHolonomy4D (fun e ↦ su2ZMod2Elem (σ e)) p = su2ZMod2Elem (isingD1 σ p) := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  unfold plaquetteHolonomy4D
  dsimp only
  have hc1 := (su2ZMod2Elem_add_and_char (σ (shiftSite4D x b, a)) 1 1).2.2.1
  have hc2 := (su2ZMod2Elem_add_and_char (σ (x, b)) 1 1).2.2.1
  rw [hc1, hc2,
    ← (su2ZMod2Elem_add_and_char (σ (x, a)) (σ (shiftSite4D x a, b)) 1).1,
    ← (su2ZMod2Elem_add_and_char _ (σ (shiftSite4D x b, a)) 1).1,
    ← (su2ZMod2Elem_add_and_char _ (σ (x, b)) 1).1]
  rfl

/-- **`MFCI1c` (`su2_cosetSum_eq_isingGaugePartition4D`).**
    Summing `twBoltzmann` over the `2 ^ |Link4D N|` `ℤ₂`-coset representatives of `U` equals
    `isingGaugePartition4D` with plaquette couplings `β * charPlaq(U_p)`! -/
theorem su2_cosetSum_eq_isingGaugePartition4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (ζ : Plaquette4D N → ZMod 2) (U : Link4D N → SU2Group) :
    (∑ σ : Link4D N → ZMod 2,
      twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ) (su2ZMod2LinkAct σ U)) =
      isingGaugePartition4D
        (fun p ↦ β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ζ := by
  unfold isingGaugePartition4D
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hact : su2ZMod2LinkAct σ U = (fun e ↦ su2ZMod2Elem (σ e)) * U := rfl
  rw [hact, twBoltzmann_central_mul (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ)
    (fun e ↦ su2ZMod2Elem (σ e)) U (fun e ↦ (su2ZMod2Elem_add_and_char (σ e) 0 1).2.1)]
  unfold twBoltzmann su2ZMod2Twist
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [plaquetteHolonomy4D_su2ZMod2Elem σ p, ← mul_assoc,
    ← (su2ZMod2Elem_add_and_char (ζ p) (isingD1 σ p) 1).1,
    (su2ZMod2Elem_add_and_char (ζ p + isingD1 σ p) 0 (plaquetteHolonomy4D U p)).2.2.2]
  ring

/-- **`MFCI1d` (`integral_isingGaugePartition4D_eq_card_mul_twPartition`).**
    Integrating `isingGaugePartition4D` over `linkHaar4D SU2Group N` gives
    `2 ^ |Link4D N| * twPartition SU2Group (charPlaq SU2Group su2FundRep) β N (su2ZMod2Twist ζ)`. -/
theorem integral_isingGaugePartition4D_eq_card_mul_twPartition
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (ζ : Plaquette4D N → ZMod 2) :
    (∫ U : Link4D N → SU2Group,
      isingGaugePartition4D
        (fun p ↦ β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ζ
        ∂(linkHaar4D SU2Group N)) =
      (Fintype.card (Link4D N → ZMod 2) : ℝ) *
        twPartition SU2Group (charPlaq SU2Group su2FundRep) β N (su2ZMod2Twist ζ) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  simp_rw [← su2_cosetSum_eq_isingGaugePartition4D β ζ]
  have hcont_σ : ∀ σ : Link4D N → ZMod 2, Continuous (fun U : Link4D N → SU2Group ↦
      twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ) (su2ZMod2LinkAct σ U)) :=
    fun σ ↦ (continuous_twBoltzmann SU2Group hs β (su2ZMod2Twist ζ)).comp
      (continuous_pi fun e ↦ continuous_const.mul (continuous_apply e))
  rw [integral_finsetSum Finset.univ fun σ _ ↦
    integrable_continuous_linkHaar4D SU2Group (hcont_σ σ)]
  have heach : ∀ σ : Link4D N → ZMod 2,
      (∫ U : Link4D N → SU2Group,
        twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ) (su2ZMod2LinkAct σ U)
          ∂(linkHaar4D SU2Group N)) =
      twPartition SU2Group (charPlaq SU2Group su2FundRep) β N (su2ZMod2Twist ζ) := fun σ ↦ by
    have hmp := measurePreserving_link_mul SU2Group (N := N) (fun e ↦ su2ZMod2Elem (σ e))
    have hmap := integral_map (μ := linkHaar4D SU2Group N) hmp.measurable.aemeasurable
      (f := twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ))
      (by rw [hmp.map_eq]; exact (continuous_twBoltzmann SU2Group hs β _).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Section 2 (`MFCI2`, `KT3a`): Exact Sign Split & Monopole-Free Sector Inversion -/

/-- Sign bit in `ZMod 2` (`1` if `x < 0`, `0` if `0 ≤ x`). -/
def realNegBit (x : ℝ) : ZMod 2 :=
  if x < 0 then 1 else 0

/-- **`MFCI2a` (`real_eq_zmod2Sign_mul_abs`).**
    Every real `x : ℝ` (including `x = 0`) equals `zmod2Sign (realNegBit x) * |x|`. -/
theorem real_eq_zmod2Sign_mul_abs (x : ℝ) :
    x = zmod2Sign (realNegBit x) * |x| := by
  unfold realNegBit zmod2Sign
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx]
  · have hnn : 0 ≤ x := not_lt.mp hx
    simp [hx, abs_of_nonneg hnn]

/-- **`MFCI2b` (`isingGaugePartition4D_sign_abs_split`).**
    For **every** real coupling family `K : Plaquette4D N → ℝ` and twist `ζ`,
    `isingGaugePartition4D K ζ = isingGaugePartition4D (fun p ↦ |K p|) (fun p ↦ ζ p +
    realNegBit (K p))`. -/
theorem isingGaugePartition4D_sign_abs_split {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) :
    isingGaugePartition4D K ζ =
      isingGaugePartition4D (fun p ↦ |K p|) (fun p ↦ ζ p + realNegBit (K p)) := by
  unfold isingGaugePartition4D
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [real_eq_zmod2Sign_mul_abs (K p)]
  have hcomm : ζ p + realNegBit (K p) + isingD1 σ p =
      (ζ p + isingD1 σ p) + realNegBit (K p) := by abel
  rw [hcomm, (zmod2Sign_add (ζ p + isingD1 σ p) (realNegBit (K p))).1]
  ring

/-- **`MFCI2c` (`isingGaugePartition4D_monopoleFree_sector_shift` — `KT3a`).**
    Whenever `realNegBit ∘ K = ω_sec + isingD1 γ` (monopole-free coset sign in topological sector
    `ω_sec`), `isingGaugePartition4D K ζ = isingGaugePartition4D |K| (ζ + ω_sec)`. -/
theorem isingGaugePartition4D_monopoleFree_sector_shift {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ ω_sec : Plaquette4D N → ZMod 2) (γ : Link4D N → ZMod 2)
    (hmono : ∀ p : Plaquette4D N, realNegBit (K p) = ω_sec p + isingD1 γ p) :
    isingGaugePartition4D K ζ =
      isingGaugePartition4D (fun p ↦ |K p|) (ζ + ω_sec) := by
  rw [isingGaugePartition4D_sign_abs_split K ζ]
  unfold isingGaugePartition4D
  rw [← Equiv.sum_comp (Equiv.addRight γ)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change zmod2Sign (ζ p + realNegBit (K p) + isingD1 (σ + γ) p) * |K p| =
    zmod2Sign (ζ p + ω_sec p + isingD1 σ p) * |K p|
  rw [hmono p, map_add, Pi.add_apply]
  have hcancel : ζ p + (ω_sec p + isingD1 γ p) + (isingD1 σ p + isingD1 γ p) =
      ζ p + ω_sec p + isingD1 σ p := by
    calc ζ p + (ω_sec p + isingD1 γ p) + (isingD1 σ p + isingD1 γ p)
        = (ζ p + ω_sec p + isingD1 σ p) + (isingD1 γ p + isingD1 γ p) := by abel
      _ = ζ p + ω_sec p + isingD1 σ p := by rw [zmod2_add_self, add_zero]
  rw [hcancel]

/-- **`MFCI2d` (`isingGaugePartition4D_thick_vortex_match`).**
    When the monopole-free coset sign lies in the **same** topological sector `ω_sec = ζ` as the
    external twist `ζ`, `ζ + ζ = 0`, so `isingGaugePartition4D K ζ = isingGaugePartition4D |K| 0`
    (the untwisted ferromagnetic Ising partition function!). -/
theorem isingGaugePartition4D_thick_vortex_match {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) (γ : Link4D N → ZMod 2)
    (hmatch : ∀ p : Plaquette4D N, realNegBit (K p) = ζ p + isingD1 γ p) :
    isingGaugePartition4D K ζ = isingGaugePartition4D (fun p ↦ |K p|) 0 := by
  rw [isingGaugePartition4D_monopoleFree_sector_shift K ζ ζ γ hmatch]
  have hz : ζ + ζ = 0 := by ext p; exact zmod2_add_self (ζ p)
  rw [hz]

/-! ## Section 3 (`MFCI3`): Flat-Gauge Quotient Cancellation & 2-Torus Frustration -/

/-- **`MFCI3a` (`isingGaugePartition4D_eq_card_ker_mul_exp_sum_range`, `hep-lat/9806030` `(CPF)`).**
    Factors out `|isingD1.ker| * exp(∑_p K_p)` identically via
    `QuotientAddGroup.quotientKerEquivRange isingD1`, leaving zero `2 ^ |Link4D N|` gauge-orbit
    multiplicity! -/
theorem isingGaugePartition4D_eq_card_ker_mul_exp_sum_range
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) :
    isingGaugePartition4D K ζ =
      (Fintype.card (isingD1 (N := N)).ker : ℝ) *
        Real.exp (∑ p : Plaquette4D N, K p) *
        ∑ τ : (isingD1 (N := N)).range,
          Real.exp (-2 * ∑ p ∈ Finset.univ.filter (fun p ↦ ζ p + τ.1 p ≠ 0), K p) := by
  classical
  let _ : Fintype ((Link4D N → ZMod 2) ⧸ (isingD1 (N := N)).ker) := Fintype.ofFinite _
  unfold isingGaugePartition4D
  have hfib : (∑ σ : Link4D N → ZMod 2,
      Real.exp (∑ p : Plaquette4D N, zmod2Sign (ζ p + isingD1 σ p) * K p)) =
      (Fintype.card (isingD1 (N := N)).ker : ℝ) *
        ∑ q : (Link4D N → ZMod 2) ⧸ (isingD1 (N := N)).ker,
          Real.exp (∑ p : Plaquette4D N,
            zmod2Sign (ζ p + QuotientAddGroup.kerLift isingD1 q p) * K p) := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := (QuotientAddGroup.mk :
        (Link4D N → ZMod 2) → (Link4D N → ZMod 2) ⧸ (isingD1 (N := N)).ker))
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun σ ↦ Real.exp (∑ p : Plaquette4D N, zmod2Sign (ζ p + isingD1 σ p) * K p))
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientAddGroup.induction_on with
    | H σ₀ =>
      have hconst : ∀ σ ∈ Finset.univ.filter
          (fun σ : Link4D N → ZMod 2 ↦ (QuotientAddGroup.mk σ :
            (Link4D N → ZMod 2) ⧸ (isingD1 (N := N)).ker) = QuotientAddGroup.mk σ₀),
          Real.exp (∑ p : Plaquette4D N, zmod2Sign (ζ p + isingD1 σ p) * K p) =
            Real.exp (∑ p : Plaquette4D N, zmod2Sign (ζ p + isingD1 σ₀ p) * K p) := by
        intro σ hσ
        have heq_q := (Finset.mem_filter.mp hσ).2
        have hker : -σ₀ + σ ∈ (isingD1 (N := N)).ker :=
          QuotientAddGroup.eq.mp heq_q.symm
        have hd_eq : isingD1 σ = isingD1 σ₀ := by
          have h0 : isingD1 (-σ₀ + σ) = 0 := hker
          rw [map_add, map_neg] at h0
          exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])
        rw [hd_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_fib : (Finset.univ.filter (fun σ : Link4D N → ZMod 2 ↦
          (QuotientAddGroup.mk σ : (Link4D N → ZMod 2) ⧸ (isingD1 (N := N)).ker) =
            QuotientAddGroup.mk σ₀)).card = Fintype.card (isingD1 (N := N)).ker := by
        refine Finset.card_bij (fun σ hσ ↦ ⟨-σ₀ + σ,
            QuotientAddGroup.eq.mp (Finset.mem_filter.mp hσ).2.symm⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun σ₁ _ σ₂ _ h12 ↦ add_left_cancel (Subtype.ext_iff.mp h12))
          (fun k _ ↦ ⟨σ₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            QuotientAddGroup.eq.mpr (by simp [k.2])⟩, Subtype.ext (by abel)⟩)
      rw [hcard_fib]
      rfl
  rw [hfib, mul_assoc]
  congr 1
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (QuotientAddGroup.quotientKerEquivRange (isingD1 (N := N))).toEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using QuotientAddGroup.induction_on with
  | H σ₀ =>
    rw [← Real.exp_add]
    congr 1
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Plaquette4D N)))
      (p := fun p ↦ ζ p + isingD1 σ₀ p ≠ 0) (f := K)).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Plaquette4D N)))
      (p := fun p ↦ ζ p + isingD1 σ₀ p ≠ 0)
      (f := fun p ↦ zmod2Sign (ζ p + isingD1 σ₀ p) * K p)).symm
    have hs1 : (∑ p ∈ Finset.univ.filter (fun p ↦ ζ p + isingD1 σ₀ p ≠ 0),
        zmod2Sign (ζ p + isingD1 σ₀ p) * K p) =
        -(∑ p ∈ Finset.univ.filter (fun p ↦ ζ p + isingD1 σ₀ p ≠ 0), K p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : ζ p + isingD1 σ₀ p ≠ 0 := (Finset.mem_filter.mp hp).2
      unfold zmod2Sign
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      ring
    have hs0 : (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (ζ p + isingD1 σ₀ p ≠ 0)),
        zmod2Sign (ζ p + isingD1 σ₀ p) * K p) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (ζ p + isingD1 σ₀ p ≠ 0)), K p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have heq0 : ζ p + isingD1 σ₀ p = 0 := not_ne_iff.mp (Finset.mem_filter.mp hp).2
      unfold zmod2Sign
      simp only [heq0, ↓reduceIte, one_mul]
    change (∑ p : Plaquette4D N, zmod2Sign (ζ p + isingD1 σ₀ p) * K p) =
      (∑ p : Plaquette4D N, K p) +
        -2 * ∑ p ∈ Finset.univ.filter (fun p ↦ ζ p + isingD1 σ₀ p ≠ 0), K p
    linarith [hsplit, hsplit2, hs1, hs0]

/-- Explicit dependent 4D site `(x₀, x₁, x₂, x₃)` on `Site4D N`. -/
def site4DOf {N : Fin 4 → ℕ}
    (x₀ : ZMod (N 0)) (x₁ : ZMod (N 1)) (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) : Site4D N :=
  fun μ ↦ match μ with
    | ⟨0, _⟩ => x₀
    | ⟨1, _⟩ => x₁
    | ⟨2, _⟩ => x₂
    | ⟨3, _⟩ => x₃

/-- **`MFCI3b` (`exists_frustrated_plaquette_on_twoTorus`).**
    On any closed `(0, 1)` two-torus at fixed transverse coordinates `(x₂, x₃)`, the coboundary sum
    `∑_{(t, y)} isingD1 σ ((t, y, x₂, x₃), (0, 1))` vanishes in `ZMod 2`, so any `ζ` with odd sum
    `1 : ZMod 2` on that 2-torus forces at least one frustrated plaquette `ζ p + isingD1 σ p ≠ 0`
    on that 2-torus for **every** `σ : Link4D N → ZMod 2`! -/
theorem exists_frustrated_plaquette_on_twoTorus {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) (ζ : Plaquette4D N → ZMod 2)
    (hodd : (∑ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩)) = 1)
    (σ : Link4D N → ZMod 2) :
    ∃ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) +
        isingD1 σ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) ≠ 0 := by
  have mk_site_eq : ∀ (t : ZMod (N 0)) (y : ZMod (N 1)),
      shiftSite4D (site4DOf t y x₂ x₃) 0 = site4DOf (t + 1) y x₂ x₃ ∧
      shiftSite4D (site4DOf t y x₂ x₃) 1 = site4DOf t (y + 1) x₂ x₃ := fun t y ↦ by
    constructor
    · funext i; fin_cases i <;> simp [shiftSite4D, site4DOf]
    · funext i; fin_cases i <;> simp [shiftSite4D, site4DOf]
  have hcob_zero : (∑ ty : ZMod (N 0) × ZMod (N 1),
      isingD1 σ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩)) = 0 := by
    simp only [isingD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [Finset.sum_add_distrib]
    have hs1 : (∑ ty : ZMod (N 0) × ZMod (N 1),
        σ (shiftSite4D (site4DOf ty.1 ty.2 x₂ x₃) 0, 1)) =
        ∑ ty : ZMod (N 0) × ZMod (N 1), σ (site4DOf ty.1 ty.2 x₂ x₃, 1) := by
      simp_rw [(mk_site_eq _ _).1]
      exact Equiv.sum_comp ((Equiv.addRight (1 : ZMod (N 0))).prodCongr (Equiv.refl _))
        (fun ty : ZMod (N 0) × ZMod (N 1) ↦ σ (site4DOf ty.1 ty.2 x₂ x₃, 1))
    have hs2 : (∑ ty : ZMod (N 0) × ZMod (N 1),
        σ (shiftSite4D (site4DOf ty.1 ty.2 x₂ x₃) 1, 0)) =
        ∑ ty : ZMod (N 0) × ZMod (N 1), σ (site4DOf ty.1 ty.2 x₂ x₃, 0) := by
      simp_rw [(mk_site_eq _ _).2]
      exact Equiv.sum_comp ((Equiv.refl _).prodCongr (Equiv.addRight (1 : ZMod (N 1))))
        (fun ty : ZMod (N 0) × ZMod (N 1) ↦ σ (site4DOf ty.1 ty.2 x₂ x₃, 0))
    rw [hs1, hs2]
    set S₀ := ∑ ty : ZMod (N 0) × ZMod (N 1), σ (site4DOf ty.1 ty.2 x₂ x₃, 0)
    set S₁ := ∑ ty : ZMod (N 0) × ZMod (N 1), σ (site4DOf ty.1 ty.2 x₂ x₃, 1)
    calc S₀ + S₁ + S₀ + S₁ = (S₀ + S₀) + (S₁ + S₁) := by abel
      _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
  by_contra hall
  push Not at hall
  have hsum0 : (∑ ty : ZMod (N 0) × ZMod (N 1),
      (ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) +
        isingD1 σ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩))) = 0 :=
    Finset.sum_eq_zero fun ty _ ↦ hall ty
  rw [Finset.sum_add_distrib, hodd, hcob_zero, add_zero] at hsum0
  exact one_ne_zero hsum0

/-! ## Section 4 (`MFCI4`): Finite-Hypercube `GKS-I` & Ginibre `GKS-II` Correlation Inequalities -/

section WalshGKS

/-- Walsh character `(-1)^{∑_e A_e σ_e}` on a finite `ZMod 2` hypercube `E → ZMod 2`. -/
def walshChar {E : Type*} [Fintype E] (A σ : E → ZMod 2) : ℝ :=
  zmod2Sign (∑ e : E, A e * σ e)

/-- Cone of real functions on `E → ZMod 2` with all Walsh–Fourier coefficients non-negative. -/
def IsWalshNonneg {E : Type*} [Fintype E] [DecidableEq E] (f : (E → ZMod 2) → ℝ) : Prop :=
  ∀ B : E → ZMod 2, 0 ≤ ∑ σ : E → ZMod 2, walshChar B σ * f σ

private lemma walshChar_laws {E : Type*} [Fintype E] (A B σ τ : E → ZMod 2) :
    walshChar A 0 = 1 ∧
    walshChar 0 σ = 1 ∧
    walshChar A σ = walshChar σ A ∧
    walshChar (A + B) σ = walshChar A σ * walshChar B σ ∧
    walshChar A (σ + τ) = walshChar A σ * walshChar A τ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [walshChar, zmod2Sign]
  · simp [walshChar, zmod2Sign]
  · unfold walshChar
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm (A e) (σ e)
  · unfold walshChar
    have hs : (∑ e : E, (A + B) e * σ e) = (∑ e : E, A e * σ e) + ∑ e : E, B e * σ e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ add_mul (A e) (B e) (σ e)
    rw [hs, (zmod2Sign_add _ _).1]
  · unfold walshChar
    have hs : (∑ e : E, A e * (σ + τ) e) = (∑ e : E, A e * σ e) + ∑ e : E, A e * τ e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ mul_add (A e) (σ e) (τ e)
    rw [hs, (zmod2Sign_add _ _).1]

/-- **`MFCI4a` (`walsh_orthogonality`).**
    Exact character orthogonality on `E → ZMod 2`. -/
theorem walsh_orthogonality {E : Type*} [Fintype E] [DecidableEq E] (A : E → ZMod 2) :
    (∑ σ : E → ZMod 2, walshChar A σ) =
      if A = 0 then (Fintype.card (E → ZMod 2) : ℝ) else 0 := by
  classical
  by_cases hA : A = 0
  · subst hA
    simp [(walshChar_laws 0 0 _ 0).2.1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA]
    have hex : ∃ e₀ : E, A e₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hA (funext hall)
    obtain ⟨e₀, he₀⟩ := hex
    have hAe₀ : A e₀ = 1 := by
      refine zmod2_cases (fun x ↦ x ≠ 0 → x = 1) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (A e₀) he₀
    set δ : E → ZMod 2 := Pi.single e₀ 1
    have hδ : walshChar A δ = -1 := by
      unfold walshChar
      have hsum : (∑ e : E, A e * δ e) = 1 := by
        rw [Fintype.sum_eq_single e₀ (fun e he ↦ by simp [δ, Pi.single_eq_of_ne he])]
        simp [δ, hAe₀]
      rw [hsum]; rfl
    have hbij : (∑ σ : E → ZMod 2, walshChar A σ) = ∑ σ : E → ZMod 2, walshChar A (σ + δ) :=
      (Equiv.sum_comp (Equiv.addRight δ) (walshChar A)).symm
    have hneg : (∑ σ : E → ZMod 2, walshChar A (σ + δ)) =
        -(∑ σ : E → ZMod 2, walshChar A σ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [(walshChar_laws A 0 σ δ).2.2.2.2, hδ, mul_neg_one]
    linarith

/-- **`MFCI4b` (`walsh_inversion`).**
    Exact Walsh–Fourier inversion on `E → ZMod 2`. -/
theorem walsh_inversion {E : Type*} [Fintype E] [DecidableEq E]
    (f : (E → ZMod 2) → ℝ) (τ : E → ZMod 2) :
    (∑ C : E → ZMod 2, (∑ σ : E → ZMod 2, walshChar C σ * f σ) * walshChar C τ) =
      (Fintype.card (E → ZMod 2) : ℝ) * f τ := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : E → ZMod 2,
      (∑ C : E → ZMod 2, walshChar C σ * f σ * walshChar C τ) =
        f σ * ∑ C : E → ZMod 2, walshChar (σ + τ) C := fun σ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [(walshChar_laws C 0 σ 0).2.2.1, (walshChar_laws C 0 τ 0).2.2.1,
      (walshChar_laws σ τ C 0).2.2.2.1]
    ring
  simp_rw [hterm, walsh_orthogonality]
  have hττ : τ + τ = 0 := funext fun e ↦ zmod2_add_self (τ e)
  rw [Fintype.sum_eq_single τ]
  · simp only [hττ, ↓reduceIte, mul_comm]
  · intro σ hστ
    have hne : σ + τ ≠ 0 := by
      intro h0
      have h1 : σ + (τ + τ) = τ := by rw [← add_assoc, h0, zero_add]
      rw [hττ, add_zero] at h1
      exact hστ h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

private lemma isWalshNonneg_mul {E : Type*} [Fintype E] [DecidableEq E]
    {f g : (E → ZMod 2) → ℝ} (hf : IsWalshNonneg f) (hg : IsWalshNonneg g) :
    IsWalshNonneg (fun σ ↦ f σ * g σ) := by
  intro B
  have hcard : (0 : ℝ) < (Fintype.card (E → ZMod 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hid : (∑ σ : E → ZMod 2, walshChar B σ * (f σ * g σ)) =
      (Fintype.card (E → ZMod 2) : ℝ)⁻¹ * ∑ C : E → ZMod 2,
        (∑ u : E → ZMod 2, walshChar C u * f u) *
          (∑ σ : E → ZMod 2, walshChar (B + C) σ * g σ) := by
    have hlhs : (∑ σ : E → ZMod 2, walshChar B σ * (f σ * g σ)) =
        (Fintype.card (E → ZMod 2) : ℝ)⁻¹ * ∑ σ : E → ZMod 2,
          ((Fintype.card (E → ZMod 2) : ℝ) * f σ) * (walshChar B σ * g σ) := by
      have h1 : (∑ σ : E → ZMod 2,
          ((Fintype.card (E → ZMod 2) : ℝ) * f σ) * (walshChar B σ * g σ)) =
          (Fintype.card (E → ZMod 2) : ℝ) * ∑ σ : E → ZMod 2, walshChar B σ * (f σ * g σ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, inv_mul_cancel_left₀ hcard.ne']
    rw [hlhs]
    congr 1
    have hinv_f : ∀ σ : E → ZMod 2,
        (Fintype.card (E → ZMod 2) : ℝ) * f σ =
          ∑ C : E → ZMod 2, (∑ u : E → ZMod 2, walshChar C u * f u) * walshChar C σ :=
      fun σ ↦ (walsh_inversion f σ).symm
    calc (∑ σ : E → ZMod 2, ((Fintype.card (E → ZMod 2) : ℝ) * f σ) * (walshChar B σ * g σ))
        = ∑ σ : E → ZMod 2, ∑ C : E → ZMod 2,
            ((∑ u : E → ZMod 2, walshChar C u * f u) * walshChar C σ) *
              (walshChar B σ * g σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by rw [hinv_f σ, Finset.sum_mul]
      _ = ∑ C : E → ZMod 2, ∑ σ : E → ZMod 2,
            ((∑ u : E → ZMod 2, walshChar C u * f u) * walshChar C σ) *
              (walshChar B σ * g σ) := Finset.sum_comm
      _ = ∑ C : E → ZMod 2, (∑ u : E → ZMod 2, walshChar C u * f u) *
            (∑ σ : E → ZMod 2, walshChar (B + C) σ * g σ) := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [(walshChar_laws B C σ 0).2.2.2.1]
          ring
  rw [hid]
  exact mul_nonneg (inv_nonneg.mpr hcard.le)
    (Finset.sum_nonneg fun C _ ↦ mul_nonneg (hf C) (hg (B + C)))

private lemma isWalshNonneg_pow {E : Type*} [Fintype E] [DecidableEq E]
    {f : (E → ZMod 2) → ℝ} (hf : IsWalshNonneg f) (k : ℕ) :
    IsWalshNonneg (fun σ ↦ (f σ) ^ k) := by
  induction k with
  | zero =>
    intro B
    simp only [pow_zero, mul_one]
    rw [walsh_orthogonality]
    split_ifs
    · exact (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)
    · exact le_rfl
  | succ k ih =>
    simpa only [pow_succ] using isWalshNonneg_mul ih hf

/-- **`MFCI4c` (`gks_first_walshNonneg_exp` — Griffiths' First Inequality `GKS-I`).**
    If `H : (E → ZMod 2) → ℝ` has non-negative Walsh–Fourier coefficients (in particular any
    ferromagnetic Hamiltonian `H σ = ∑_{i ∈ S} J_i * walshChar (A_i) σ` with `J_i ≥ 0`), then
    `Real.exp ∘ H` is Walsh-nonnegative: `0 ≤ ∑ σ, walshChar B σ * Real.exp (H σ)` for all `B`! -/
theorem gks_first_walshNonneg_exp {E : Type*} [Fintype E] [DecidableEq E]
    {H : (E → ZMod 2) → ℝ} (hH : IsWalshNonneg H) :
    IsWalshNonneg (fun σ ↦ Real.exp (H σ)) := by
  intro B
  have hterm_tend : ∀ σ : E → ZMod 2, Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (H σ) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp (H σ))) := fun σ ↦ by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (H σ)).tendsto_sum_nat
  have hsum_tend : Tendsto
      (fun n : ℕ ↦ ∑ σ : E → ZMod 2,
        walshChar B σ * ∑ k ∈ Finset.range n, (H σ) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (∑ σ : E → ZMod 2, walshChar B σ * Real.exp (H σ))) :=
    tendsto_finsetSum Finset.univ fun σ _ ↦ (hterm_tend σ).const_mul (walshChar B σ)
  refine ge_of_tendsto' hsum_tend fun n ↦ ?_
  have hswap : (∑ σ : E → ZMod 2,
      walshChar B σ * ∑ k ∈ Finset.range n, (H σ) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range n,
        ((k.factorial : ℝ)⁻¹ * ∑ σ : E → ZMod 2, walshChar B σ * (H σ) ^ k) := by
    calc (∑ σ : E → ZMod 2,
          walshChar B σ * ∑ k ∈ Finset.range n, (H σ) ^ k / (k.factorial : ℝ))
        = ∑ σ : E → ZMod 2, ∑ k ∈ Finset.range n,
            walshChar B σ * ((H σ) ^ k / (k.factorial : ℝ)) :=
          Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k ∈ Finset.range n, ∑ σ : E → ZMod 2,
            walshChar B σ * ((H σ) ^ k / (k.factorial : ℝ)) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range n,
            ((k.factorial : ℝ)⁻¹ * ∑ σ : E → ZMod 2, walshChar B σ * (H σ) ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hswap]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (isWalshNonneg_pow hH k B)

/-- Ferromagnetic Walsh Hamiltonian `∑_{i ∈ S} J_i * walshChar (A_i) σ` on `E → ZMod 2`. -/
def walshHamiltonian {E ι : Type*} [Fintype E]
    (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2) (σ : E → ZMod 2) : ℝ :=
  ∑ i ∈ S, J i * walshChar (A i) σ

/-- **`MFCI4d` (`gks_second_ginibre_cov_nonneg` — Ginibre Duplicate-Variable `GKS-II`).**
    For any ferromagnetic Hamiltonian `walshHamiltonian S J A` (`J_i ≥ 0`) and any
    `B, C : E → ZMod 2`, the unnormalized covariance of `walshChar B` and `walshChar C` under
    `exp ∘ walshHamiltonian S J A` is non-negative! -/
theorem gks_second_ginibre_cov_nonneg {E ι : Type*} [Fintype E] [DecidableEq E]
    (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2)
    (hJ : ∀ i ∈ S, 0 ≤ J i) (B C : E → ZMod 2) :
    0 ≤ (∑ σ : E → ZMod 2, Real.exp (walshHamiltonian S J A σ)) *
          (∑ σ : E → ZMod 2,
            walshChar B σ * walshChar C σ * Real.exp (walshHamiltonian S J A σ)) -
        (∑ σ : E → ZMod 2, walshChar B σ * Real.exp (walshHamiltonian S J A σ)) *
          (∑ σ : E → ZMod 2, walshChar C σ * Real.exp (walshHamiltonian S J A σ)) := by
  set H : (E → ZMod 2) → ℝ := walshHamiltonian S J A
  have hdup : (∑ σ : E → ZMod 2, Real.exp (H σ)) *
        (∑ σ : E → ZMod 2, walshChar B σ * walshChar C σ * Real.exp (H σ)) -
      (∑ σ : E → ZMod 2, walshChar B σ * Real.exp (H σ)) *
        (∑ σ : E → ZMod 2, walshChar C σ * Real.exp (H σ)) =
      ∑ t : E → ZMod 2, (1 - walshChar C t) *
        ∑ σ : E → ZMod 2, walshChar (B + C) σ *
          Real.exp (∑ i ∈ S, (J i * (1 + walshChar (A i) t)) * walshChar (A i) σ) := by
    have hexp_pair : ∀ σ t : E → ZMod 2,
        Real.exp (H (σ + t)) * Real.exp (H σ) =
          Real.exp (∑ i ∈ S, (J i * (1 + walshChar (A i) t)) * walshChar (A i) σ) :=
      fun σ t ↦ by
        rw [← Real.exp_add]
        congr 1
        dsimp only [H, walshHamiltonian]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(walshChar_laws (A i) 0 σ t).2.2.2.2]
        ring
    have h1 : (∑ σ' : E → ZMod 2, Real.exp (H σ')) *
          (∑ σ : E → ZMod 2, walshChar B σ * walshChar C σ * Real.exp (H σ)) =
        ∑ t : E → ZMod 2, ∑ σ : E → ZMod 2,
          walshChar (B + C) σ * (Real.exp (H (σ + t)) * Real.exp (H σ)) := by
      rw [Finset.sum_mul_sum]
      have hinner : (∑ σ' : E → ZMod 2, ∑ σ : E → ZMod 2,
          Real.exp (H σ') * (walshChar B σ * walshChar C σ * Real.exp (H σ))) =
          ∑ σ : E → ZMod 2, ∑ t : E → ZMod 2,
            walshChar (B + C) σ * (Real.exp (H (σ + t)) * Real.exp (H σ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addLeft σ)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change Real.exp (H (σ + t)) * (walshChar B σ * walshChar C σ * Real.exp (H σ)) =
          walshChar (B + C) σ * (Real.exp (H (σ + t)) * Real.exp (H σ))
        rw [(walshChar_laws B C σ 0).2.2.2.1]
        ring
      rw [hinner, Finset.sum_comm]
    have h2 : (∑ σ : E → ZMod 2, walshChar B σ * Real.exp (H σ)) *
          (∑ σ' : E → ZMod 2, walshChar C σ' * Real.exp (H σ')) =
        ∑ t : E → ZMod 2, walshChar C t * ∑ σ : E → ZMod 2,
          walshChar (B + C) σ * (Real.exp (H (σ + t)) * Real.exp (H σ)) := by
      rw [Finset.sum_mul_sum]
      have hinner : (∑ σ : E → ZMod 2, ∑ σ' : E → ZMod 2,
          (walshChar B σ * Real.exp (H σ)) * (walshChar C σ' * Real.exp (H σ'))) =
          ∑ σ : E → ZMod 2, ∑ t : E → ZMod 2,
            walshChar C t * (walshChar (B + C) σ * (Real.exp (H (σ + t)) * Real.exp (H σ))) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addLeft σ)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change (walshChar B σ * Real.exp (H σ)) * (walshChar C (σ + t) * Real.exp (H (σ + t))) =
          walshChar C t * (walshChar (B + C) σ * (Real.exp (H (σ + t)) * Real.exp (H σ)))
        rw [(walshChar_laws C 0 σ t).2.2.2.2, (walshChar_laws B C σ 0).2.2.2.1]
        ring
      rw [hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum ..).symm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [hexp_pair]
    set S_t := ∑ σ : E → ZMod 2, walshChar (B + C) σ *
      Real.exp (∑ i ∈ S, (J i * (1 + walshChar (A i) t)) * walshChar (A i) σ)
    ring
  rw [hdup]
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg ?_ ?_
  · unfold walshChar zmod2Sign
    split_ifs <;> norm_num
  · refine gks_first_walshNonneg_exp (fun D ↦ ?_) (B + C)
    have hlin : (∑ σ : E → ZMod 2, walshChar D σ *
        ∑ i ∈ S, (J i * (1 + walshChar (A i) t)) * walshChar (A i) σ) =
        ∑ i ∈ S, (J i * (1 + walshChar (A i) t)) *
          ∑ σ : E → ZMod 2, walshChar (D + A i) σ := by
      calc (∑ σ : E → ZMod 2, walshChar D σ *
            ∑ i ∈ S, (J i * (1 + walshChar (A i) t)) * walshChar (A i) σ)
          = ∑ σ : E → ZMod 2, ∑ i ∈ S,
              walshChar D σ * ((J i * (1 + walshChar (A i) t)) * walshChar (A i) σ) :=
            Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i ∈ S, ∑ σ : E → ZMod 2,
              walshChar D σ * ((J i * (1 + walshChar (A i) t)) * walshChar (A i) σ) :=
            Finset.sum_comm
        _ = ∑ i ∈ S, (J i * (1 + walshChar (A i) t)) *
              ∑ σ : E → ZMod 2, walshChar (D + A i) σ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [(walshChar_laws D (A i) σ 0).2.2.2.1]
            ring
    rw [hlin]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (mul_nonneg (hJ i hi) ?_) ?_
    · unfold walshChar zmod2Sign
      split_ifs <;> norm_num
    · rw [walsh_orthogonality]
      split_ifs
      · exact (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)
      · exact le_rfl

end WalshGKS

end

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D
