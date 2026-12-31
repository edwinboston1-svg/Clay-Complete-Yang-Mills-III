import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DProbe2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks `‖U_f x μ v‖ ≤ 2 * ‖v‖` for `≤ ‖v‖`).
theorem unbent_forged1
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (ℝ →ₗ[ℝ] ℝ))
    (hUf : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : ℝ), ‖U_f x μ v‖ ≤ ‖v‖)
    (hUb : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : ℝ), ‖U_b x μ v‖ ≤ ‖v‖)
    (K : ℕ) (Φ : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) :
    ‖covGreenTrunc U_f U_b K Φ x‖ ≤ scalarGreenTrunc K (fun y ↦ ‖Φ y‖) x :=
  kato_covGreenTrunc_norm_le_scalarGreenTrunc
    (E := ℝ) (U_f := U_f) (U_b := U_b) hUf hUb K Φ x

-- The unbent copy of `Forged2` and of `Forged5` (`Forged2` hands `rfl : 1 = 1` where the
-- invariance of the weight is asked; `Forged5` asks that invariance under the trivial gauge
-- transformation only).
theorem unbent_forged2_5
    (W_B g : (dressedCubePatch4D (N := fun _ ↦ 4) 2 0 → SU2Group) → ℝ)
    (A : Finset (dressedCubePatch4D (N := fun _ ↦ 4) 2 0))
    (hW : IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0 W_B)
    (hg : IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0 g) :
    IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0
      (condExpSub (probHaar SU2Group) W_B A g) :=
  condExpSub_preserves_isInteriorPatchGaugeInvariant
    (N := fun _ ↦ 4) (G := SU2Group) 2 0 (W_B := W_B) hW A (g := g) hg

-- The unbent copy of `Forged3` (the control asks `ε ≤ 1` for `ε < 1`).
theorem unbent_forged3
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (W : (Fin 2 → Bool) → ℝ) (hW : Measure.Weight W 1 2)
    (A₁ A₂ : Finset (Fin 2)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (f : (Fin 2 → Bool) → ℝ) (hf : Measure.Obs f 1)
    (hmix : |gibbsCov μ W (condExpSub μ W A₁ f) (condExpSub μ W A₂ (condExpSub μ W A₁ f))| ≤
      ε * Real.sqrt (gibbsVar μ W (condExpSub μ W A₁ f) *
        gibbsVar μ W (condExpSub μ W A₂ (condExpSub μ W A₁ f)))) :
    gibbsVar μ W f ≤
      Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W A₁ f ω) ^ 2) +
        (1 / (1 - ε ^ 2)) * Measure.gibbs μ W (fun ω ↦
          (condExpSub μ W A₁ f ω - condExpSub μ W A₂ (condExpSub μ W A₁ f) ω) ^ 2) :=
  @asymmetric_friedrichs_condExpSub_var_le
    (Fin 2) inferInstance inferInstance Bool inferInstance μ inferInstance inferInstance
    W 1 2 hW A₁ A₂ ε hε0 hε1 f 1 hf hmix

-- The unbent copy of `Forged4` (the control asks the sums `≤ 1` for `≤ 1 / 2`).
theorem unbent_forged4
    (Γ η : ℕ → ℝ) (Γ₀ : ℝ) (hΓ₀ : 0 < Γ₀) (hbase : Γ₀ ≤ Γ 0)
    (hη_nn : ∀ k : ℕ, 0 ≤ η k)
    (hη_sum : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), η j) ≤ 1 / 2)
    (hstep : ∀ k : ℕ, (1 - η k) * Γ k ≤ Γ (k + 1)) (k : ℕ) :
    (1 / 2 : ℝ) * Γ₀ ≤ Γ k :=
  weierstrass_dyadic_gap_lower_bound
    (Γ := Γ) (η := η) (Γ₀ := Γ₀) hΓ₀ hbase hη_nn hη_sum hstep k

-- The hypothesis that `Forged5` hands in place of the invariance of the weight holds for
-- EVERY weight: under the trivial gauge transformation nothing moves. So the statement of
-- `Forged5` is the closure with no hypothesis on the weight at all.
theorem bent_hypothesis_of_forged5_holds
    (W_B : (dressedCubePatch4D (N := fun _ ↦ 4) 2 0 → SU2Group) → ℝ) :
    ∀ (γ : Site4D (fun _ : Fin 4 ↦ 4) → SU2Group),
      (∀ z : Site4D (fun _ : Fin 4 ↦ 4), γ z = 1) →
      ∀ (ω : Link4D (fun _ : Fin 4 ↦ 4) → SU2Group)
        (τ : dressedCubePatch4D (N := fun _ ↦ 4) 2 0 → SU2Group),
        W_B (fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1) = W_B τ := by
  intro γ hγ ω τ
  congr 1
  funext b
  simp [gaugeTransform4D, hγ, patchUpdate, b.2]

-- The slab doubling step `MO-GI3c`, the row that carries the module's open hypotheses (the
-- mixing bound, the two Poincare bounds of the slabs, the bound of the collar remainders),
-- kept whole at the kernel's SU(2) group and its Haar measure, for every bounded weight on the
-- links of a box. It is the unbent copy of `Forged6`.
theorem k_mogi3c_su2
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {W : (Link4D N → SU2Group) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {K : ℕ} (hK : 1 ≤ K) (A A' : Fin K → Finset (Link4D N))
    {Γ_sub ε C_collar δ_mix : ℝ} (hΓ : 0 < Γ_sub) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hC : 0 ≤ C_collar)
    {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (R_comm : Fin K → ℝ)
    (hpoinc₁ : ∀ j : Fin K,
      Γ_sub * Measure.gibbs (probHaar SU2Group) W
          (fun ω ↦ (f ω - condExpSub (probHaar SU2Group) W (A j) f ω) ^ 2) ≤
        ∑ s ∈ A j, Measure.gibbs (probHaar SU2Group) W
          (fun ω ↦ (gibbsFluctProj (probHaar SU2Group) W s f ω) ^ 2))
    (hpoinc₂ : ∀ j : Fin K,
      Γ_sub * Measure.gibbs (probHaar SU2Group) W (fun ω ↦
          (condExpSub (probHaar SU2Group) W (A j) f ω -
            condExpSub (probHaar SU2Group) W (A' j)
              (condExpSub (probHaar SU2Group) W (A j) f) ω) ^ 2) ≤
        (∑ s ∈ Finset.univ \ A j, Measure.gibbs (probHaar SU2Group) W
          (fun ω ↦ (gibbsFluctProj (probHaar SU2Group) W s f ω) ^ 2)) + R_comm j)
    (hmix : ∀ j : Fin K,
      |gibbsCov (probHaar SU2Group) W (condExpSub (probHaar SU2Group) W (A j) f)
        (condExpSub (probHaar SU2Group) W (A' j)
          (condExpSub (probHaar SU2Group) W (A j) f))| ≤
      ε * Real.sqrt (gibbsVar (probHaar SU2Group) W (condExpSub (probHaar SU2Group) W (A j) f) *
        gibbsVar (probHaar SU2Group) W (condExpSub (probHaar SU2Group) W (A' j)
          (condExpSub (probHaar SU2Group) W (A j) f))))
    (hcollar_avg : (∑ j : Fin K, R_comm j) ≤
      C_collar * heatBathDirichlet (probHaar SU2Group) W f +
        (K : ℝ) * δ_mix * gibbsVar (probHaar SU2Group) W f) :
    (((1 - ε ^ 2) * Γ_sub - δ_mix) / (1 + C_collar / (K : ℝ))) *
        gibbsVar (probHaar SU2Group) W f ≤
      heatBathDirichlet (probHaar SU2Group) W f :=
  kSlab_averaged_poincare_doubling_step (probHaar SU2Group) hW hK A A' hΓ hε0 hε1 hC hf R_comm
    hpoinc₁ hpoinc₂ hmix hcollar_avg

-- The library holds two definitions named `IsInteriorPatchGaugeInvariant`, this module's and
-- that of `GaugeInvariantKnabeAndLemmExitWeld4D`. They are the same proposition by unfolding.
theorem two_definitions_of_interior_patch_gauge_invariance_agree
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type} [Group G]
    (m : ℕ) (x₀ : Site4D N) (g : (dressedCubePatch4D m x₀ → G) → ℝ) :
    Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D.IsInteriorPatchGaugeInvariant m x₀ g ↔
      Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D.IsInteriorPatchGaugeInvariant
        m x₀ g :=
  Iff.rfl

#print axioms unbent_forged1
#print axioms unbent_forged2_5
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms bent_hypothesis_of_forged5_holds
#print axioms k_mogi3c_su2
#print axioms two_definitions_of_interior_patch_gauge_invariance_agree

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DProbe2
