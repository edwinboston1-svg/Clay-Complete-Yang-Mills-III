/-
  Aperanton/CentreFluxEaterRate4D.lean -- THE RATE: AT EVERY FINITE COUPLING THE EATEN TWIST OF SU(2) COSTS
  AT MOST A POWER OF THE COUPLING, THE TWIST OF `ℤ/2` AT LEAST AN EXPONENTIAL; THE SWAP DEFECT OF SU(2) IS
  AT MOST LOGARITHMIC IN THE COUPLING.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  34.5 (staked before this module, commit 501658de2e).  Seat iii-6f, 2026-11-17.

  SURROUNDING WORK ON A FIXED LATTICE.  Its constants grow with the volume; it gives no cold box.

  The method is that of `SU2HotWitness` (its defect `rho`, `rho_plaquette_le`, `Jint_lower`, the link
  weight `kw`), taken around an eater in place of a flat background, without its tree gauge.
  `P` is the number of plaquettes of the lattice and `γ = 16 β P`.
    RA1 `rho_twisted_hol_le`: around a configuration that eats `ζ`, the defect of a twisted plaquette is
        at most four times the sum of the defects of its four links.
    RA2 `twPartition_lower`, `twPartition_upper`:
        `exp (2 β P) * Jint γ ^ #links ≤ twPartition ζ` for an eaten `ζ`, and `twPartition ζ ≤ exp (2 β P)`.
    RA3 `vortex_le_pow`, `su2_vortex_le_pow`: `Z / Zt ≤ (72 γ √γ) ^ #links` for an eaten twist, `1 ≤ γ`.
    RA4 `su2_swapDefect4D_le_log`: `swapDefect4D ≤ #links * log (72 γ √γ)` on the full box, `1 ≤ γ`.
    RB1 `z2_vortex_ge_exp`: for `Multiplicative (ZMod 2)` with `deltaPlaq`, `c * exp β ≤ Z / Zt`.

  WHAT THIS IS NOT.  The true power of `β` on either side.  A cold box, a small flux ratio, or anything
  that survives the volume.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxEaterFoils4D
import Aperanton.SU2HotWitness

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Filter Topology MeasureTheory

namespace Aperanton.CentreFluxEaterRate4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D
open Aperanton.SU2HotWitness
open Aperanton.FiniteGroupColdControl4D Aperanton.CentreFluxEaterFoils4D
open scoped Aperanton.FiniteGroupColdControl4D

noncomputable section

/-! ## RA1. The plaquette bound around an eater -/

/-- **RA1.** Around a configuration `E` that eats `ζ`, the defect of the twisted plaquette of `U` is at
most four times the sum of the defects of its four links.  No centrality of `ζ` is used. -/
theorem rho_twisted_hol_le {N : Fin 4 → ℕ} {ζ : Plaquette4D N → SU2Group}
    {E : Link4D N → SU2Group} (hE : ∀ p, ζ p * plaquetteHolonomy4D E p = 1)
    (U : Link4D N → SU2Group) (p : Plaquette4D N) :
    rho (ζ p * plaquetteHolonomy4D U p) ≤
      4 * ∑ i : Fin 4, rho (U (pl p i) * (E (pl p i))⁻¹) := by
  have h0 : ζ p * (E (p.1, p.2.1.1) * E (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (E (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (E (p.1, p.2.1.2))⁻¹) = 1 := hE p
  have hflat : (ζ p * E (p.1, p.2.1.1)) * E (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (E (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (E (p.1, p.2.1.2))⁻¹ = 1 := by
    rw [← h0]
    group
  have h := rho_plaquette_le
    (ζ p * (U (p.1, p.2.1.1) * (E (p.1, p.2.1.1))⁻¹) * (ζ p)⁻¹)
    (U (shiftSite4D p.1 p.2.1.1, p.2.1.2) * (E (shiftSite4D p.1 p.2.1.1, p.2.1.2))⁻¹)
    (U (shiftSite4D p.1 p.2.1.2, p.2.1.1) * (E (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
    (U (p.1, p.2.1.2) * (E (p.1, p.2.1.2))⁻¹)
    (ζ p * E (p.1, p.2.1.1)) (E (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (E (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (E (p.1, p.2.1.2)) hflat
  have hc := rho_conj (ζ p) (U (p.1, p.2.1.1) * (E (p.1, p.2.1.1))⁻¹)
  rw [hc] at h
  have hre : (ζ p * (U (p.1, p.2.1.1) * (E (p.1, p.2.1.1))⁻¹) * (ζ p)⁻¹ * (ζ p * E (p.1, p.2.1.1))) *
      (U (shiftSite4D p.1 p.2.1.1, p.2.1.2) * (E (shiftSite4D p.1 p.2.1.1, p.2.1.2))⁻¹ *
        E (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1) * (E (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ *
        E (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ *
      (U (p.1, p.2.1.2) * (E (p.1, p.2.1.2))⁻¹ * E (p.1, p.2.1.2))⁻¹ =
      ζ p * (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹) := by
    group
  rw [hre] at h
  rw [Fin.sum_univ_four]
  exact h

/-! ## RA2. The twisted partition function of an eaten field, from below and from above -/

section SU2

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The product of the link weights of `SU2HotWitness` around a configuration `E`. -/
def linkWeight (γ : ℝ) (E U : Link4D N → SU2Group) : ℝ := ∏ l : Link4D N, kw γ (E l) (U l)

lemma continuous_linkWeight (γ : ℝ) (E : Link4D N → SU2Group) :
    Continuous (linkWeight γ E) := by
  unfold linkWeight
  exact continuous_finsetProd _ fun l _ ↦ (continuous_kw γ (E l)).comp (continuous_apply l)

lemma linkWeight_eq (γ : ℝ) (E U : Link4D N → SU2Group) :
    linkWeight γ E U = Real.exp (-(γ * ∑ l : Link4D N, rho (U l * (E l)⁻¹))) := by
  unfold linkWeight kw
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun l _ ↦ by ring)

theorem integral_linkWeight (γ : ℝ) (E : Link4D N → SU2Group) :
    ∫ U, linkWeight γ E U ∂(linkHaar4D SU2Group N) = Jint γ ^ Fintype.card (Link4D N) := by
  unfold linkWeight linkHaar4D
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (l : Link4D N) (g : SU2Group) ↦ kw γ (E l) g)]
  simp only [int_kw]
  rw [Finset.prod_const, Finset.card_univ]

lemma sum_charPlaq_eq (ζ : Plaquette4D N → SU2Group) (U : Link4D N → SU2Group) :
    ∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep (ζ p * plaquetteHolonomy4D U p) =
      2 * (Fintype.card (Plaquette4D N) : ℝ) -
        ∑ p : Plaquette4D N, rho (ζ p * plaquetteHolonomy4D U p) := by
  rw [Finset.sum_congr rfl
      (fun p _ ↦ charPlaq_eq_two_sub_rho (ζ p * plaquetteHolonomy4D U p)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [∀ μ, NeZero (N μ)] in
lemma weight_le_aux {β P R S : ℝ} (hβ : 0 ≤ β) (hRS : R ≤ 16 * P * S) :
    Real.exp (2 * β * P) * Real.exp (-(16 * β * P * S)) ≤ Real.exp (β * (2 * P - R)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hRS hβ
  nlinarith

/-- The twisted weight from below, around a configuration that eats the twist. -/
theorem twBoltzmann_lower {β : ℝ} (hβ : 0 ≤ β) {ζ : Plaquette4D N → SU2Group}
    {E : Link4D N → SU2Group} (hE : ∀ p, ζ p * plaquetteHolonomy4D E p = 1)
    (U : Link4D N → SU2Group) :
    Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
        linkWeight (16 * β * (Fintype.card (Plaquette4D N) : ℝ)) E U ≤
      twBoltzmann (charPlaq SU2Group su2FundRep) β ζ U := by
  have hS0 : ∀ l : Link4D N,
      rho (U l * (E l)⁻¹) ≤ ∑ l' : Link4D N, rho (U l' * (E l')⁻¹) := fun l ↦
    Finset.single_le_sum (f := fun l' : Link4D N ↦ rho (U l' * (E l')⁻¹))
      (fun i _ ↦ rho_nonneg _) (Finset.mem_univ l)
  have hRS : ∑ p : Plaquette4D N, rho (ζ p * plaquetteHolonomy4D U p) ≤
      16 * (Fintype.card (Plaquette4D N) : ℝ) * ∑ l : Link4D N, rho (U l * (E l)⁻¹) := by
    calc ∑ p : Plaquette4D N, rho (ζ p * plaquetteHolonomy4D U p)
        ≤ ∑ _p : Plaquette4D N, 16 * ∑ l : Link4D N, rho (U l * (E l)⁻¹) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h1 := rho_twisted_hol_le hE U p
          have h2 : ∑ i : Fin 4, rho (U (pl p i) * (E (pl p i))⁻¹) ≤
              4 * ∑ l : Link4D N, rho (U l * (E l)⁻¹) := by
            calc ∑ i : Fin 4, rho (U (pl p i) * (E (pl p i))⁻¹)
                ≤ ∑ _i : Fin 4, ∑ l : Link4D N, rho (U l * (E l)⁻¹) :=
                  Finset.sum_le_sum fun i _ ↦ hS0 (pl p i)
              _ = 4 * ∑ l : Link4D N, rho (U l * (E l)⁻¹) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  norm_num
          linarith
      _ = 16 * (Fintype.card (Plaquette4D N) : ℝ) * ∑ l : Link4D N, rho (U l * (E l)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  unfold twBoltzmann
  rw [sum_charPlaq_eq, linkWeight_eq]
  exact weight_le_aux hβ hRS

/-- **RA2, from below.** The twisted partition function of an eaten field. -/
theorem twPartition_lower {β : ℝ} (hβ : 0 ≤ β) {ζ : Plaquette4D N → SU2Group} (h : Eaten ζ) :
    Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
        Jint (16 * β * (Fintype.card (Plaquette4D N) : ℝ)) ^ Fintype.card (Link4D N) ≤
      twPartition SU2Group (charPlaq SU2Group su2FundRep) β N ζ := by
  obtain ⟨E, hE⟩ := h
  have hint1 : Integrable (fun U : Link4D N → SU2Group ↦
      Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
        linkWeight (16 * β * (Fintype.card (Plaquette4D N) : ℝ)) E U)
      (linkHaar4D SU2Group N) :=
    (integrable_continuous_linkHaar4D SU2Group (continuous_linkWeight _ E)).const_mul _
  have hint2 : Integrable (twBoltzmann (charPlaq SU2Group su2FundRep) β ζ)
      (linkHaar4D SU2Group N) :=
    integrable_continuous_linkHaar4D SU2Group
      (continuous_twBoltzmann SU2Group (continuous_charPlaq SU2Group su2FundRep) β ζ)
  have hmono := integral_mono hint1 hint2 (fun U ↦ twBoltzmann_lower hβ hE U)
  rw [MeasureTheory.integral_const_mul, integral_linkWeight] at hmono
  exact hmono

/-- **RA2, from above.** Every twisted partition function of SU(2). -/
theorem twPartition_upper {β : ℝ} (hβ : 0 ≤ β) (ζ : Plaquette4D N → SU2Group) :
    twPartition SU2Group (charPlaq SU2Group su2FundRep) β N ζ ≤
      Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := by
  have hpt : ∀ U : Link4D N → SU2Group, twBoltzmann (charPlaq SU2Group su2FundRep) β ζ U ≤
      Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := by
    intro U
    unfold twBoltzmann
    rw [sum_charPlaq_eq]
    apply Real.exp_le_exp.mpr
    have hR : 0 ≤ ∑ p : Plaquette4D N, rho (ζ p * plaquetteHolonomy4D U p) :=
      Finset.sum_nonneg fun p _ ↦ rho_nonneg _
    have := mul_le_mul_of_nonneg_left hR hβ
    nlinarith
  have hint : Integrable (twBoltzmann (charPlaq SU2Group su2FundRep) β ζ)
      (linkHaar4D SU2Group N) :=
    integrable_continuous_linkHaar4D SU2Group
      (continuous_twBoltzmann SU2Group (continuous_charPlaq SU2Group su2FundRep) β ζ)
  have hmono := integral_mono hint
    (integrable_const (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)))) hpt
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact hmono

/-! ## RA3. The eaten twist costs at most a power of the coupling -/

omit [∀ μ, NeZero (N μ)] in
lemma coupling_nonneg {β P : ℝ} (hP : 0 ≤ P) (hγ : 1 ≤ 16 * β * P) : 0 ≤ β := by
  by_contra hneg
  have hneg' : β < 0 := not_le.mp hneg
  nlinarith [mul_nonneg hP (le_of_lt (neg_pos.mpr hneg'))]

/-- **RA3.** For an eaten twist and `1 ≤ γ = 16 β P`: `Z / Zt ≤ (72 γ √γ) ^ #links`. -/
theorem vortex_le_pow {β : ℝ} {z : Fin 4 → SU2Group}
    (h : Eaten (timeTwist 0 z : Plaquette4D N → SU2Group))
    (hγ : 1 ≤ 16 * β * (Fintype.card (Plaquette4D N) : ℝ)) :
    wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N /
        Zt SU2Group (charPlaq SU2Group su2FundRep) β N z ≤
      (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
        Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) := by
  have hβ : 0 ≤ β := coupling_nonneg (Nat.cast_nonneg _) hγ
  have hγ0 : (0 : ℝ) < 16 * β * (Fintype.card (Plaquette4D N) : ℝ) := by linarith
  have hK : (0 : ℝ) < 72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
      Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ))) :=
    mul_pos (by norm_num) (mul_pos hγ0 (Real.sqrt_pos.mpr hγ0))
  have hZ : wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := by
    rw [← twPartition_one]
    exact twPartition_upper hβ 1
  have hZt : Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
      Jint (16 * β * (Fintype.card (Plaquette4D N) : ℝ)) ^ Fintype.card (Link4D N) ≤
      Zt SU2Group (charPlaq SU2Group su2FundRep) β N z := twPartition_lower hβ h
  have hJ := Jint_lower hγ
  have hJpow : (1 / (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
      Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ))))) ^ Fintype.card (Link4D N) ≤
      Jint (16 * β * (Fintype.card (Plaquette4D N) : ℝ)) ^ Fintype.card (Link4D N) :=
    pow_le_pow_left₀ (by positivity) hJ _
  have hone : (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
      Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) *
      (1 / (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
        Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ))))) ^ Fintype.card (Link4D N) = 1 := by
    rw [← mul_pow, mul_one_div_cancel hK.ne', one_pow]
  have hZtpos : 0 < Zt SU2Group (charPlaq SU2Group su2FundRep) β N z :=
    Zt_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) β N z
  rw [div_le_iff₀ hZtpos]
  have hexp := Real.exp_pos (2 * β * (Fintype.card (Plaquette4D N) : ℝ))
  have hKn : (0 : ℝ) ≤ (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
      Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) :=
    (pow_pos hK _).le
  calc wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N
      ≤ Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := hZ
    _ = (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
          Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) *
        (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
          (1 / (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
            Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ))))) ^
              Fintype.card (Link4D N)) := by
        rw [mul_left_comm, hone, mul_one]
    _ ≤ (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
          Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) *
        (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
          Jint (16 * β * (Fintype.card (Plaquette4D N) : ℝ)) ^ Fintype.card (Link4D N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJpow hexp.le) hKn
    _ ≤ (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
          Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) *
        Zt SU2Group (charPlaq SU2Group su2FundRep) β N z :=
        mul_le_mul_of_nonneg_left hZt hKn

/-- **RA3, the instance.** Each of the eight temporal centre twists of SU(2). -/
theorem su2_vortex_le_pow (a : SU2Twists) {β : ℝ}
    (hγ : 1 ≤ 16 * β * (Fintype.card (Plaquette4D N) : ℝ)) :
    wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N /
        Zt SU2Group (charPlaq SU2Group su2FundRep) β N (su2Twist a) ≤
      (72 * (16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
        Real.sqrt (16 * β * (Fintype.card (Plaquette4D N) : ℝ)))) ^ Fintype.card (Link4D N) :=
  vortex_le_pow (su2_eaten a) hγ

end SU2

/-! ## RA4. The swap defect of SU(2) is at most logarithmic in the coupling -/

/-- **RA4.** On the full box of side `L`, with `1 ≤ γ = 16 β P`:
`swapDefect4D ≤ #links * log (72 γ √γ)`. -/
theorem su2_swapDefect4D_le_log (L : ℕ) [NeZero L] {β : ℝ}
    (hγ : 1 ≤ 16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ)) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤
      (Fintype.card (Link4D (boxFull4D L)) : ℝ) *
        Real.log (72 * (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) *
          Real.sqrt (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ)))) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hβ : 0 ≤ β := coupling_nonneg (Nat.cast_nonneg _) hγ
  have hγ0 : (0 : ℝ) < 16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) := by linarith
  have hK : (0 : ℝ) < 72 * (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) *
      Real.sqrt (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ))) :=
    mul_pos (by norm_num) (mul_pos hγ0 (Real.sqrt_pos.mpr hγ0))
  have hcont := continuous_charPlaq SU2Group su2FundRep
  -- the half box from above
  have hZh_pos : 0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) := by
    rw [← twPartition_one]
    exact twPartition_pos SU2Group hcont β _ _
  have hZh : wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) ≤
      Real.exp (2 * β * (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ)) := by
    rw [← twPartition_one]
    exact twPartition_upper hβ 1
  have h1 : Real.log (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L)) ≤
      2 * β * (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) := by
    have h := Real.log_le_log hZh_pos hZh
    rwa [Real.log_exp] at h
  -- the full box from below
  have hJpos := Jint_pos (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ))
  have hlow := twPartition_lower (N := boxFull4D L) hβ
    (eaten_one (G := SU2Group) (N := boxFull4D L))
  rw [twPartition_one] at hlow
  have h2 : 2 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) +
      (Fintype.card (Link4D (boxFull4D L)) : ℝ) *
        Real.log (Jint (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ))) ≤
      Real.log (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D L)) := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos hJpos _)) hlow
    rwa [Real.log_mul (Real.exp_pos _).ne' (pow_pos hJpos _).ne', Real.log_exp, Real.log_pow] at h
  have h3 : -Real.log (72 * (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) *
      Real.sqrt (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ)))) ≤
      Real.log (Jint (16 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ))) := by
    have h := Real.log_le_log (one_div_pos.mpr hK) (Jint_lower hγ)
    rwa [one_div, Real.log_inv] at h
  have h4 := mul_le_mul_of_nonneg_left h3
    (Nat.cast_nonneg (Fintype.card (Link4D (boxFull4D L))) : (0 : ℝ) ≤ _)
  have hPP : (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) =
      2 * (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) := by
    rw [card_plaquette4D_full, card_plaquette4D_half]
    push_cast
    ring
  have hPP' : 2 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) =
      4 * β * (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) := by
    rw [hPP]
    ring
  rw [swapDefect4D_of_nonneg SU2Group _ hβ hL]
  linarith

/-! ## RB1. The twist of `ℤ/2` costs at least an exponential -/

/-- **RB1.** For `Multiplicative (ZMod 2)` with `deltaPlaq`, on every lattice and for the twist in a
direction `ν ≠ 0`: `c * exp β ≤ Z / Zt` at every `β ≥ 0`, with one `c > 0`. -/
theorem z2_vortex_ge_exp (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {ν : Fin 4} (hν : (0 : Fin 4) < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 ≤ β →
      c * Real.exp β ≤
        wilsonPartition4D (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N /
          Zt (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N (z2Twist ν) := by
  have hcont : Continuous (deltaPlaq (Multiplicative (ZMod 2))) := continuous_of_discreteTopology
  have hopen := isOpenPosMeasure_linkHaar4D (Multiplicative (ZMod 2)) (N := N)
  have hsing : IsOpen ({1} : Set (Link4D N → Multiplicative (ZMod 2))) := isOpen_discrete _
  have hμ : 0 < (linkHaar4D (Multiplicative (ZMod 2)) N)
      ({1} : Set (Link4D N → Multiplicative (ZMod 2))) :=
    hsing.measure_pos _ ⟨1, rfl⟩
  have hc : 0 < (linkHaar4D (Multiplicative (ZMod 2)) N).real
      ({1} : Set (Link4D N → Multiplicative (ZMod 2))) :=
    ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _)
  refine ⟨_, hc, fun β hβ ↦ ?_⟩
  -- the twisted partition function from above
  have hact : ∀ U : Link4D N → Multiplicative (ZMod 2),
      ∑ p : Plaquette4D N, deltaPlaq (Multiplicative (ZMod 2))
        (timeTwist 0 (z2Twist ν) p * plaquetteHolonomy4D U p) ≤
        (Fintype.card (Plaquette4D N) : ℝ) - 1 := by
    intro U
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Plaquette4D N,
        timeTwist 0 (z2Twist ν) p₀ * plaquetteHolonomy4D U p₀ ≠ 1 := by
      by_contra hall
      exact not_eaten_timeTwist_of_comm (fun a b ↦ mul_comm a b) hν (z2Twist_self_ne_one ν)
        ⟨U, fun p ↦ by
          by_contra hp
          exact hall ⟨p, hp⟩⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
    have h0 : deltaPlaq (Multiplicative (ZMod 2))
        (timeTwist 0 (z2Twist ν) p₀ * plaquetteHolonomy4D U p₀) = 0 := by
      unfold deltaPlaq
      rw [ite_eq_right hp₀]
    have hrest : ∑ p ∈ Finset.univ.erase p₀, deltaPlaq (Multiplicative (ZMod 2))
        (timeTwist 0 (z2Twist ν) p * plaquetteHolonomy4D U p) ≤
        ((Finset.univ.erase p₀).card : ℝ) := by
      calc ∑ p ∈ Finset.univ.erase p₀, deltaPlaq (Multiplicative (ZMod 2))
            (timeTwist 0 (z2Twist ν) p * plaquetteHolonomy4D U p)
          ≤ ∑ _p ∈ Finset.univ.erase p₀, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have h := deltaPlaq_le_one (H := Multiplicative (ZMod 2))
              (timeTwist 0 (z2Twist ν) p * plaquetteHolonomy4D U p)
            rwa [deltaPlaq_one] at h
        _ = ((Finset.univ.erase p₀).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.erase p₀).card : ℝ) = (Fintype.card (Plaquette4D N) : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card (Plaquette4D N) := Fintype.card_pos_iff.mpr ⟨p₀⟩
      rw [Nat.cast_sub hpos]
      norm_num
    linarith
  have hZt : Zt (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N (z2Twist ν) ≤
      Real.exp (β * ((Fintype.card (Plaquette4D N) : ℝ) - 1)) := by
    have hpt : ∀ U : Link4D N → Multiplicative (ZMod 2),
        twBoltzmann (deltaPlaq (Multiplicative (ZMod 2))) β (timeTwist 0 (z2Twist ν)) U ≤
          Real.exp (β * ((Fintype.card (Plaquette4D N) : ℝ) - 1)) := fun U ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hact U) hβ)
    have hint : Integrable
        (twBoltzmann (deltaPlaq (Multiplicative (ZMod 2))) β
          (timeTwist 0 (z2Twist ν) : Plaquette4D N → Multiplicative (ZMod 2)))
        (linkHaar4D (Multiplicative (ZMod 2)) N) :=
      integrable_continuous_linkHaar4D (Multiplicative (ZMod 2))
        (continuous_twBoltzmann (Multiplicative (ZMod 2)) hcont β _)
    have hmono := integral_mono hint
      (integrable_const (Real.exp (β * ((Fintype.card (Plaquette4D N) : ℝ) - 1)))) hpt
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  -- the partition function from below, on the trivial configuration
  have hone : wilsonBoltzmann4D (deltaPlaq (Multiplicative (ZMod 2))) β
      (1 : Link4D N → Multiplicative (ZMod 2)) =
      Real.exp (β * (Fintype.card (Plaquette4D N) : ℝ)) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    have hh : ∀ p : Plaquette4D N,
        plaquetteHolonomy4D (1 : Link4D N → Multiplicative (ZMod 2)) p = 1 := fun p ↦ by
      simp [plaquetteHolonomy4D]
    simp only [hh, deltaPlaq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hintZ : Integrable (wilsonBoltzmann4D (deltaPlaq (Multiplicative (ZMod 2))) β :
      (Link4D N → Multiplicative (ZMod 2)) → ℝ) (linkHaar4D (Multiplicative (ZMod 2)) N) :=
    integrable_continuous_linkHaar4D (Multiplicative (ZMod 2))
      (continuous_wilsonBoltzmann4D (Multiplicative (ZMod 2)) hcont β)
  have hZ : Real.exp (β * (Fintype.card (Plaquette4D N) : ℝ)) *
      (linkHaar4D (Multiplicative (ZMod 2)) N).real
        ({1} : Set (Link4D N → Multiplicative (ZMod 2))) ≤
      wilsonPartition4D (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N := by
    have hset := setIntegral_ge_of_const_le_real
      (μ := linkHaar4D (Multiplicative (ZMod 2)) N)
      (f := wilsonBoltzmann4D (deltaPlaq (Multiplicative (ZMod 2))) β)
      (c := Real.exp (β * (Fintype.card (Plaquette4D N) : ℝ)))
      hsing.measurableSet (measure_ne_top _ _)
      (fun U hU ↦ by
        rw [Set.mem_singleton_iff.mp hU, hone])
      hintZ.integrableOn
    exact hset.trans
      (setIntegral_le_integral hintZ (Eventually.of_forall fun U ↦ (Real.exp_pos _).le))
  have hZtpos : 0 < Zt (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N
      (z2Twist ν) := Zt_pos (Multiplicative (ZMod 2)) hcont β N _
  rw [le_div_iff₀ hZtpos]
  have hsplit : Real.exp (β * (Fintype.card (Plaquette4D N) : ℝ)) =
      Real.exp β * Real.exp (β * ((Fintype.card (Plaquette4D N) : ℝ) - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (linkHaar4D (Multiplicative (ZMod 2)) N).real
          ({1} : Set (Link4D N → Multiplicative (ZMod 2))) * Real.exp β *
        Zt (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N (z2Twist ν)
      ≤ (linkHaar4D (Multiplicative (ZMod 2)) N).real
          ({1} : Set (Link4D N → Multiplicative (ZMod 2))) * Real.exp β *
        Real.exp (β * ((Fintype.card (Plaquette4D N) : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hZt (mul_pos hc (Real.exp_pos _)).le
    _ = Real.exp (β * (Fintype.card (Plaquette4D N) : ℝ)) *
        (linkHaar4D (Multiplicative (ZMod 2)) N).real
          ({1} : Set (Link4D N → Multiplicative (ZMod 2))) := by
        rw [hsplit]
        ring
    _ ≤ _ := hZ

end

end Aperanton.CentreFluxEaterRate4D

#print axioms Aperanton.CentreFluxEaterRate4D.rho_twisted_hol_le
#print axioms Aperanton.CentreFluxEaterRate4D.twPartition_lower
#print axioms Aperanton.CentreFluxEaterRate4D.twPartition_upper
#print axioms Aperanton.CentreFluxEaterRate4D.su2_vortex_le_pow
#print axioms Aperanton.CentreFluxEaterRate4D.su2_swapDefect4D_le_log
#print axioms Aperanton.CentreFluxEaterRate4D.z2_vortex_ge_exp
