/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOverTheFourLinksOfASquareOfTheSliceTheLinksOffItGiven4D
import Aperanton.CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D

/-!
# The chain rule for the spin characters of a square of SU(2) on the slice

## What it binds
`sqE`, `outerW`, `outerSet`, `listInt`, `sqE_eq_iterated` of root 1997; `spinChar`, `spinLevel`,
`spin_tilted_link`, `spin_tilted_link_inv` of root 1989; `tiltZ` of root 1985;
`exists_staple3D` of root 1981; `card_starSet_le` of root 1983; `wilsonP` of
`Aperanton.LayerBlockSplit4D`.

## The statement it supplies
The chain rule of Lemma S (`hand_20261210b/d2_1221/PROOF.md`, section 4): for SU(2) at
Wilson's weight on a slice of even sides at least three, given the links off a square `p`,
each link of `p` has an outer factor `exp (κ_i χ(x u_i))` with `0 ≤ κ_i ≤ 3 β`, and the
integral over the four links of the character of the spin `m / 2` at the holonomy of `p`
against the four outer factors is the product of the four levels and the four totals times the
character at one member: `Q_J = Π_i u_J(κ_i) χ_J(V)`, with the same `κ_i` and the same member
for every spin. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `continuous_plaquetteHolonomy3D`, `continuous_outerW`, `continuous_sqIntegrand`,
  `outerW_prod_pos`, `sqE_add`, `sqE_sum`, `sqE_one_pos`, `abs_sqE_le`: the integral over the
  four links of a square is additive, positive and bounded, for every compact group.
* `su2_exists_tilt_of_squares`, `card_outerSet_le`, `su2_exists_outer_tilt`: the outer factor
  of a link of a square is a tilt with `0 ≤ r ≤ 3`.
* `spinChar_tilted`, `spinChar_tilted_inv`: the integral of a tilted link against the
  character of a spin at a word through the link, in either direction.
* `four_link_chain`: four tilted links in the word `x₀ x₁ x₂⁻¹ x₃⁻¹`.
* `su2_sqE_spinChar`: the chain rule at a square of the slice.

## From which hypotheses
The sides of the slice are even and at least three.

## The domain of the theorems
SU(2), every spin, every real `β`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinCharactersOfASquare4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkOfSU2OnTheSlice4D (exists_staple3D class_comm')
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho pr_sum pr_smul qn qn_rho qn_sum_le qShape_rho
  exists_polar)
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 0. The integral over the four links of a square as a functional -/

section Functional

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ a, NeZero (M a)] in
theorem continuous_plaquetteHolonomy3D (p : Plaquette3D M) :
    Continuous fun V : Link3D M → G ↦ plaquetteHolonomy3D V p := by
  unfold plaquetteHolonomy3D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_outerW {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (p : Plaquette3D M) (i : Fin 4) : Continuous fun V : Link3D M → G ↦ outerW w p i V := by
  unfold outerW
  exact continuous_finsetProd _ fun q _ ↦ (hw _).comp (continuous_plaquetteHolonomy3D G q)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_sqIntegrand {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (p : Plaquette3D M) {φ : G → ℝ} (hφ : Continuous φ) :
    Continuous fun V : Link3D M → G ↦
      φ (plaquetteHolonomy3D V p) * ∏ i : Fin 4, outerW w p i V :=
  (hφ.comp (continuous_plaquetteHolonomy3D G p)).mul
    (continuous_finsetProd _ fun i _ ↦ continuous_outerW G hw p i)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem outerW_prod_pos {w : Plane4 → G → ℝ} (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M)
    (V : Link3D M → G) : 0 < ∏ i : Fin 4, outerW w p i V :=
  Finset.prod_pos fun i _ ↦ by
    unfold outerW
    exact Finset.prod_pos fun q _ ↦ hpos _ _

/-- The integral over the four links of a square is additive. -/
theorem sqE_add {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q)) (p : Plaquette3D M)
    {φ ψ : G → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (V : Link3D M → G) :
    sqE G w p (fun g ↦ φ g + ψ g) V = sqE G w p φ V + sqE G w p ψ V := by
  calc sqE G w p (fun g ↦ φ g + ψ g) V
      = listInt G (sqLinks p) (fun V ↦ φ (plaquetteHolonomy3D V p) *
            (∏ i : Fin 4, outerW w p i V) +
          ψ (plaquetteHolonomy3D V p) * ∏ i : Fin 4, outerW w p i V) V := by
        unfold sqE
        congr 1
        funext V'
        exact add_mul _ _ _
    _ = sqE G w p φ V + sqE G w p ψ V :=
        listInt_add G (sqLinks p) (continuous_sqIntegrand G hw p hφ)
          (continuous_sqIntegrand G hw p hψ) V

/-- The integral over the four links of a square of a finite combination. -/
theorem sqE_sum {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q)) (p : Plaquette3D M)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) {φ : ι → G → ℝ} (hφ : ∀ i, Continuous (φ i))
    (V : Link3D M → G) :
    sqE G w p (fun g ↦ ∑ i ∈ s, c i * φ i g) V = ∑ i ∈ s, c i * sqE G w p (φ i) V := by
  have hsum := listInt_sum G (sqLinks p) s
    (F := fun i V ↦ c i * (φ i (plaquetteHolonomy3D V p) * ∏ j : Fin 4, outerW w p j V))
    (fun i ↦ continuous_const.mul (continuous_sqIntegrand G hw p (hφ i))) V
  calc sqE G w p (fun g ↦ ∑ i ∈ s, c i * φ i g) V
      = listInt G (sqLinks p) (fun V ↦ ∑ i ∈ s,
          c i * (φ i (plaquetteHolonomy3D V p) * ∏ j : Fin 4, outerW w p j V)) V := by
        unfold sqE
        congr 1
        funext V'
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i ∈ s, listInt G (sqLinks p)
          (fun V ↦ c i * (φ i (plaquetteHolonomy3D V p) * ∏ j : Fin 4, outerW w p j V)) V :=
        hsum
    _ = ∑ i ∈ s, c i * sqE G w p (φ i) V :=
        Finset.sum_congr rfl fun i _ ↦ listInt_const_mul G (sqLinks p) (c i) _ V

/-- The integral over the four links of a square of the constant one is positive. -/
theorem sqE_one_pos {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) (V : Link3D M → G) :
    0 < sqE G w p (fun _ ↦ 1) V := by
  unfold sqE
  refine listInt_pos G (sqLinks p)
    (continuous_sqIntegrand G hw p (φ := fun _ ↦ 1) continuous_const) (fun V' ↦ ?_) V
  have h := outerW_prod_pos G hpos p V'
  simpa using h

/-- A function bounded by `ε` has an integral over the four links of a square bounded by `ε`
times the integral of the constant one. -/
theorem abs_sqE_le {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) {φ : G → ℝ} (hφ : Continuous φ) {ε : ℝ}
    (h : ∀ g, |φ g| ≤ ε) (V : Link3D M → G) :
    |sqE G w p φ V| ≤ ε * sqE G w p (fun _ ↦ 1) V := by
  have hcW : Continuous fun V' : Link3D M → G ↦
      (fun _ : G ↦ (1 : ℝ)) (plaquetteHolonomy3D V' p) * ∏ i : Fin 4, outerW w p i V' :=
    continuous_sqIntegrand G hw p (φ := fun _ ↦ 1) continuous_const
  unfold sqE
  refine abs_listInt_le G (sqLinks p) (continuous_sqIntegrand G hw p hφ) hcW (fun V' ↦ ?_) V
  have hO := (outerW_prod_pos G hpos p V').le
  simp only [abs_mul, one_mul]
  rw [abs_of_nonneg hO]
  exact mul_le_mul_of_nonneg_right (h _) hO

end Functional

/-! ## Section 1. The outer factor of a link of a square -/

section OuterTilt

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [∀ a, NeZero (M a)] in
/-- **The weight of a set of squares around a link of SU(2) at Wilson's weight**, as a function
of the link, is `exp (β r χ(x u))` with `u` a member and `0 ≤ r ≤` the number of the squares. -/
theorem su2_exists_tilt_of_squares (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M)
    (S : Finset (Plaquette3D M)) (hS : ∀ q ∈ S, ∃ i, plaqLinks3D q i = e)
    (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ≤ S.card ∧
      ∀ x : SU2Group,
        ∏ q ∈ S, wilsonP χ β (spatPlane q.2)
            (plaquetteHolonomy3D (Function.update V e x) q) =
          Real.exp (β * r * χ (x * u)) := by
  have hconj : ∀ h u : SU2Group, χ (h * u * h⁻¹) = χ u := fun h u ↦
    charPlaq_conj SU2Group su2FundRep h u
  have hinv : ∀ u : SU2Group, χ u⁻¹ = χ u := fun u ↦ charPlaq_inv SU2Group su2FundRep u
  have hex : ∀ q ∈ S, ∃ v : SU2Group, ∀ x : SU2Group,
      χ (plaquetteHolonomy3D (Function.update V e x) q) = χ (v * x) :=
    fun q hq ↦ exists_staple3D hM hconj hinv V (hS q hq)
  choose! v hv using hex
  have hQ : QShape (∑ q ∈ S, su2FundRep.ρ (v q)) :=
    qShape_sum _ _ fun q _ ↦ qShape_rho (v q)
  obtain ⟨r, u, hr, hr2, hMu⟩ := exists_polar hQ
  refine ⟨r, u, hr, ?_, fun x ↦ ?_⟩
  · have h1 : qn (∑ q ∈ S, su2FundRep.ρ (v q)) ≤
        (S.card : ℝ) * ∑ q ∈ S, qn (su2FundRep.ρ (v q)) := qn_sum_le _ _
    have h2 : ∑ q ∈ S, qn (su2FundRep.ρ (v q)) = (S.card : ℝ) := by
      simp only [qn_rho, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2, ← hr2] at h1
    have hc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    by_contra hlt
    have hlt' := not_le.mp hlt
    have h3 : 0 < (r - S.card) * (r + S.card) := mul_pos (sub_pos.mpr hlt') (by linarith)
    nlinarith [h3]
  · have hprod : ∏ q ∈ S, wilsonP χ β (spatPlane q.2)
          (plaquetteHolonomy3D (Function.update V e x) q) =
        Real.exp (β * ∑ q ∈ S, χ (plaquetteHolonomy3D (Function.update V e x) q)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    have hsum : ∑ q ∈ S, χ (plaquetteHolonomy3D (Function.update V e x) q) =
        r * χ (x * u) := by
      calc ∑ q ∈ S, χ (plaquetteHolonomy3D (Function.update V e x) q)
          = ∑ q ∈ S, pr (su2FundRep.ρ (v q)) x :=
            Finset.sum_congr rfl fun q hq ↦ by rw [hv q hq x, pr_rho]
        _ = pr (∑ q ∈ S, su2FundRep.ρ (v q)) x := (pr_sum _ _ x).symm
        _ = r * χ (u * x) := by rw [hMu, pr_smul, pr_rho]
        _ = r * χ (x * u) := by rw [class_comm' hconj u x]
    rw [hprod, hsum, mul_assoc]

/-- At most three other squares lie around a link of a square. -/
theorem card_outerSet_le (p : Plaquette3D M) (i : Fin 4) : (outerSet p i).card ≤ 3 := by
  have hnot : p ∉ outerSet p i := fun h ↦ (mem_outerSet.mp h).1 rfl
  have hss : outerSet p i ⊂ starSet (plaqLinks3D p i) :=
    ⟨fun q hq ↦ (mem_outerSet.mp hq).2, fun h ↦ hnot (h (mem_starSet_self p i))⟩
  have h1 := Finset.card_lt_card hss
  have h2 := card_starSet_le (plaqLinks3D p i)
  omega

/-- **The outer factor of a link of a square of SU(2) at Wilson's weight**, the other links
given, is `exp (β r χ(x u))` with `u` a member and `0 ≤ r ≤ 3`. -/
theorem su2_exists_outer_tilt (hM : ∀ a, 2 ∣ M a) (β : ℝ) (p : Plaquette3D M) (i : Fin 4)
    (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ≤ 3 ∧
      ∀ x : SU2Group,
        outerW (wilsonP χ β) p i (Function.update V (plaqLinks3D p i) x) =
          Real.exp (β * r * χ (x * u)) := by
  obtain ⟨r, u, hr, hrc, h⟩ := su2_exists_tilt_of_squares hM β (plaqLinks3D p i) (outerSet p i)
    (fun q hq ↦ mem_starSet.mp (mem_outerSet.mp hq).2) V
  have hc : ((outerSet p i).card : ℝ) ≤ 3 := by exact_mod_cast card_outerSet_le p i
  exact ⟨r, u, hr, hrc.trans hc, fun x ↦ h x⟩

end OuterTilt

/-! ## Section 2. A tilted link against the character of a spin -/

section OneLink

/-- **A tilted link in a word, against the character of a spin.** -/
theorem spinChar_tilted (m : ℕ) (κ : ℝ) (S a b : SU2Group) :
    ∫ x, Real.exp (κ * χ (x * S)) * spinChar m (a * x * b) ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (a * S⁻¹ * b) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hE : Continuous fun x : SU2Group ↦ ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hχc.comp (continuous_id.mul continuous_const))))
  have hent : ∀ i : Fin (m + 1),
      ∫ x, ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) * ((spinRep m).ρ (a * x * b)) i i
        ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) * ((spinRep m).ρ (a * S⁻¹ * b)) i i := by
    intro i
    have h := spin_tilted_link m κ S ((spinRep m).ρ a) ((spinRep m).ρ b) i i
    simp only [← (spinRep m).ρ_mul] at h
    exact h
  have hint : ∀ i : Fin (m + 1), Integrable
      (fun x : SU2Group ↦ ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) *
        ((spinRep m).ρ (a * x * b)) i i) (probHaar SU2Group) := fun i ↦
    (hE.mul (((spinRep m).ρ_cont i i).comp
      ((continuous_const.mul continuous_id).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ x, ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) * (spinRep m).char (a * x * b)
      ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) * (spinRep m).char (a * S⁻¹ * b) := by
    unfold ContUnitaryRep.char Matrix.trace
    simp only [Matrix.diag_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    exact Finset.sum_congr rfl fun i _ ↦ hent i
  simp only [spinRep_char] at hsum
  have hreal : ∫ x, ((Real.exp (κ * χ (x * S)) * spinChar m (a * x * b) : ℝ) : ℂ)
      ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ * spinChar m (a * S⁻¹ * b) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul] at hsum ⊢
    exact hsum
  rw [integral_complex_ofReal] at hreal
  exact_mod_cast hreal

/-- **A tilted link in a word in the other direction, against the character of a spin.** -/
theorem spinChar_tilted_inv (m : ℕ) (κ : ℝ) (S a b : SU2Group) :
    ∫ x, Real.exp (κ * χ (x * S)) * spinChar m (a * x⁻¹ * b) ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (a * S * b) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hE : Continuous fun x : SU2Group ↦ ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hχc.comp (continuous_id.mul continuous_const))))
  have hent : ∀ i : Fin (m + 1),
      ∫ x, ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) * ((spinRep m).ρ (a * x⁻¹ * b)) i i
        ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) * ((spinRep m).ρ (a * S * b)) i i := by
    intro i
    have h := spin_tilted_link_inv m κ S ((spinRep m).ρ a) ((spinRep m).ρ b) i i
    simp only [← (spinRep m).ρ_mul] at h
    exact h
  have hint : ∀ i : Fin (m + 1), Integrable
      (fun x : SU2Group ↦ ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) *
        ((spinRep m).ρ (a * x⁻¹ * b)) i i) (probHaar SU2Group) := fun i ↦
    (hE.mul (((spinRep m).ρ_cont i i).comp
      ((continuous_const.mul continuous_inv).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ x, ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) * (spinRep m).char (a * x⁻¹ * b)
      ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) * (spinRep m).char (a * S * b) := by
    unfold ContUnitaryRep.char Matrix.trace
    simp only [Matrix.diag_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    exact Finset.sum_congr rfl fun i _ ↦ hent i
  simp only [spinRep_char] at hsum
  have hreal : ∫ x, ((Real.exp (κ * χ (x * S)) * spinChar m (a * x⁻¹ * b) : ℝ) : ℂ)
      ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ * spinChar m (a * S * b) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul] at hsum ⊢
    exact hsum
  rw [integral_complex_ofReal] at hreal
  exact_mod_cast hreal

end OneLink

/-! ## Section 3. Four tilted links -/

section FourLinks

/-- **The chain rule for four tilted links.** The integral of the character of the spin
`m / 2` at `x₀ x₁ x₂⁻¹ x₃⁻¹` against four tilts `exp (κ_i χ(x_i u_i))` is the product of the
four levels and totals times the character at `u₀⁻¹ u₁⁻¹ u₂ u₃`. -/
theorem four_link_chain (m : ℕ) (κ₀ κ₁ κ₂ κ₃ : ℝ) (u₀ u₁ u₂ u₃ : SU2Group) :
    ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, spinChar m (x₀ * x₁ * x₂⁻¹ * x₃⁻¹) *
        (Real.exp (κ₀ * χ (x₀ * u₀)) * Real.exp (κ₁ * χ (x₁ * u₁)) *
          Real.exp (κ₂ * χ (x₂ * u₂)) * Real.exp (κ₃ * χ (x₃ * u₃)))
        ∂(probHaar SU2Group) ∂(probHaar SU2Group) ∂(probHaar SU2Group) ∂(probHaar SU2Group) =
      spinLevel m κ₀ * tiltZ χ κ₀ * (spinLevel m κ₁ * tiltZ χ κ₁) *
        (spinLevel m κ₂ * tiltZ χ κ₂) * (spinLevel m κ₃ * tiltZ χ κ₃) *
        spinChar m (u₀⁻¹ * u₁⁻¹ * u₂ * u₃) := by
  have h3 : ∀ x₀ x₁ x₂ : SU2Group,
      ∫ x₃, spinChar m (x₀ * x₁ * x₂⁻¹ * x₃⁻¹) *
          (Real.exp (κ₀ * χ (x₀ * u₀)) * Real.exp (κ₁ * χ (x₁ * u₁)) *
            Real.exp (κ₂ * χ (x₂ * u₂)) * Real.exp (κ₃ * χ (x₃ * u₃)))
          ∂(probHaar SU2Group) =
        Real.exp (κ₀ * χ (x₀ * u₀)) * Real.exp (κ₁ * χ (x₁ * u₁)) *
          (spinLevel m κ₃ * tiltZ χ κ₃) *
          (Real.exp (κ₂ * χ (x₂ * u₂)) * spinChar m (x₀ * x₁ * x₂⁻¹ * u₃)) := by
    intro x₀ x₁ x₂
    have h := spinChar_tilted_inv m κ₃ u₃ (x₀ * x₁ * x₂⁻¹) 1
    simp only [mul_one] at h
    have e : ∀ x₃ : SU2Group, spinChar m (x₀ * x₁ * x₂⁻¹ * x₃⁻¹) *
          (Real.exp (κ₀ * χ (x₀ * u₀)) * Real.exp (κ₁ * χ (x₁ * u₁)) *
            Real.exp (κ₂ * χ (x₂ * u₂)) * Real.exp (κ₃ * χ (x₃ * u₃))) =
        Real.exp (κ₀ * χ (x₀ * u₀)) * Real.exp (κ₁ * χ (x₁ * u₁)) *
          Real.exp (κ₂ * χ (x₂ * u₂)) *
          (Real.exp (κ₃ * χ (x₃ * u₃)) * spinChar m (x₀ * x₁ * x₂⁻¹ * x₃⁻¹)) := fun x₃ ↦ by
      ring
    simp only [e]
    rw [integral_const_mul, h]
    ring
  have h2 : ∀ x₀ x₁ : SU2Group,
      ∫ x₂, Real.exp (κ₀ * χ (x₀ * u₀)) * Real.exp (κ₁ * χ (x₁ * u₁)) *
          (spinLevel m κ₃ * tiltZ χ κ₃) *
          (Real.exp (κ₂ * χ (x₂ * u₂)) * spinChar m (x₀ * x₁ * x₂⁻¹ * u₃))
          ∂(probHaar SU2Group) =
        Real.exp (κ₀ * χ (x₀ * u₀)) * (spinLevel m κ₂ * tiltZ χ κ₂) *
          (spinLevel m κ₃ * tiltZ χ κ₃) *
          (Real.exp (κ₁ * χ (x₁ * u₁)) * spinChar m (x₀ * x₁ * (u₂ * u₃))) := by
    intro x₀ x₁
    have h := spinChar_tilted_inv m κ₂ u₂ (x₀ * x₁) u₃
    rw [integral_const_mul, h, show x₀ * x₁ * (u₂ * u₃) = x₀ * x₁ * u₂ * u₃ by group]
    ring
  have h1 : ∀ x₀ : SU2Group,
      ∫ x₁, Real.exp (κ₀ * χ (x₀ * u₀)) * (spinLevel m κ₂ * tiltZ χ κ₂) *
          (spinLevel m κ₃ * tiltZ χ κ₃) *
          (Real.exp (κ₁ * χ (x₁ * u₁)) * spinChar m (x₀ * x₁ * (u₂ * u₃)))
          ∂(probHaar SU2Group) =
        spinLevel m κ₁ * tiltZ χ κ₁ * (spinLevel m κ₂ * tiltZ χ κ₂) *
          (spinLevel m κ₃ * tiltZ χ κ₃) *
          (Real.exp (κ₀ * χ (x₀ * u₀)) * spinChar m (1 * x₀ * (u₁⁻¹ * (u₂ * u₃)))) := by
    intro x₀
    have h := spinChar_tilted m κ₁ u₁ x₀ (u₂ * u₃)
    rw [integral_const_mul, h,
      show 1 * x₀ * (u₁⁻¹ * (u₂ * u₃)) = x₀ * u₁⁻¹ * (u₂ * u₃) by group]
    ring
  have h0 := spinChar_tilted m κ₀ u₀ 1 (u₁⁻¹ * (u₂ * u₃))
  simp only [h3, h2, h1]
  rw [integral_const_mul, h0, show 1 * u₀⁻¹ * (u₁⁻¹ * (u₂ * u₃)) = u₀⁻¹ * u₁⁻¹ * u₂ * u₃ by group]
  ring

end FourLinks

/-! ## Section 4. The chain rule at a square of the slice -/

section Square

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The chain rule at a square of SU(2) on the slice.** On a slice of even sides at least
three at Wilson's weight, for every square `p` and every field: there are four tilts
`0 ≤ κ_i ≤ 3 β` and a member `v`, the same for every spin, with the integral over the four
links of `p` of the character of the spin `m / 2` at the holonomy of `p` against the four outer
factors equal to the product of the four levels and totals times the character at `v`. -/
theorem su2_sqE_spinChar (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette3D M) (V : Link3D M → SU2Group) :
    ∃ (κ : Fin 4 → ℝ) (v : SU2Group), (∀ i, 0 ≤ κ i ∧ κ i ≤ 3 * β) ∧
      ∀ m : ℕ, sqE SU2Group (wilsonP χ β) p (spinChar m) V =
        (∏ i : Fin 4, spinLevel m (κ i) * tiltZ χ (κ i)) * spinChar m v := by
  obtain ⟨r₀, u₀, hr₀, hr₀', ht₀⟩ := su2_exists_outer_tilt hM β p 0 V
  obtain ⟨r₁, u₁, hr₁, hr₁', ht₁⟩ := su2_exists_outer_tilt hM β p 1 V
  obtain ⟨r₂, u₂, hr₂, hr₂', ht₂⟩ := su2_exists_outer_tilt hM β p 2 V
  obtain ⟨r₃, u₃, hr₃, hr₃', ht₃⟩ := su2_exists_outer_tilt hM β p 3 V
  refine ⟨![β * r₀, β * r₁, β * r₂, β * r₃], u₀⁻¹ * u₁⁻¹ * u₂ * u₃, fun i ↦ ?_, fun m ↦ ?_⟩
  · fin_cases i
    · exact ⟨mul_nonneg hβ hr₀, by
        change β * r₀ ≤ 3 * β
        nlinarith [mul_le_mul_of_nonneg_left hr₀' hβ]⟩
    · exact ⟨mul_nonneg hβ hr₁, by
        change β * r₁ ≤ 3 * β
        nlinarith [mul_le_mul_of_nonneg_left hr₁' hβ]⟩
    · exact ⟨mul_nonneg hβ hr₂, by
        change β * r₂ ≤ 3 * β
        nlinarith [mul_le_mul_of_nonneg_left hr₂' hβ]⟩
    · exact ⟨mul_nonneg hβ hr₃, by
        change β * r₃ ≤ 3 * β
        nlinarith [mul_le_mul_of_nonneg_left hr₃' hβ]⟩
  · rw [sqE_eq_iterated SU2Group hM hM3]
    simp only [ht₀, ht₁, ht₂, ht₃]
    rw [four_link_chain m (β * r₀) (β * r₁) (β * r₂) (β * r₃) u₀ u₁ u₂ u₃, Fin.prod_univ_four]
    rfl

end Square

end

end Aperanton.SpinCharactersOfASquare4D
