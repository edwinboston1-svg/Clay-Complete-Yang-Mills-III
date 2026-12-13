/-
  Aperanton/OneRotationDistribution4D.lean -- ΜΟΝΟΣΤΡΟΦΙΑ (`monostrophia`):
  Global Schwartz O(4) Continuity, Single-Rotation Rigidity of Tempered Distributions,
  Periodic Rung Slot-Invariance Rigidity, and Two-Sided Controls (Lane B4).

  Serves: `DOCS/III-ONE-ROTATION-DISTRIBUTION-4D-THE-SINGLE-ROTATION-RIGIDITY-OF-TEMPERED-DISTRIBUTIONS-PREREGISTRATION.md`
  (staked at commit 81fab97c17 strictly before this module).

  What is proved here:
    1. `continuous_schwartzO4N` (P1): For every `n : ℕ` and `F : SchwartzMap (SpacetimeN n) ℂ`,
       the orbit map `Q ↦ schwartzO4N n Q F` is continuous from `Matrix.orthogonalGroup (Fin 4) ℝ`
       into `SchwartzMap (SpacetimeN n) ℂ` in the Fréchet seminorm topology.
    2. `o4StabilizerSubmonoid` & `temperedDistribution_o4_of_perm_and_rot01` (P2): For every
       `T : TemperedDistribution (SpacetimeN n) ℂ`, the `O(4)` stabilizer of `T` is a closed
       submonoid of `O(4)`; hence invariance under the 24 coordinate-axis permutations
       `SignedPerm4.ofPerm σ` and the single rational Pythagorean rotation
       `rot01Orthogonal (3 / 5) (4 / 5) _` implies invariance under ALL of `O(4)`.
    3. `periodic_slot_invariant_of_perm_and_rot01` & `rungLimit_slot_invariant_of_rot01` (P3):
       Any axis-periodic `TemperedDistribution (SpacetimeN n) ℂ` invariant under the 24 axis
       permutations and `rot01Orthogonal (3 / 5) (4 / 5) _` is invariant under independent
       spacetime translations of every slot `i : Fin n`; in particular, any fixed-base finite-torus
       `RungSchwingerLimit.rungLimit` invariant under the 24 axis permutations and
       `rot01Orthogonal (3 / 5) (4 / 5) _` is independently slot-translation invariant.
    4. `signedPerm4_range_closed_ne_top` & `taxicabGlobalDist2_signedPerm_and_not_o4` (P4):
       Two-sided controls separating the 384-element hyperoctahedral subgroup `SignedPerm4` and
       the global taxicab 2-point distribution `taxicabGlobalDist2` from full `O(4)` invariance.

  Honest scope boundary: Classical harmonic analysis (`W = 0`). The 4D non-abelian continuum mass
  gap itself is not proved in this module. No sorry, no axiom, no native_decide. -/
import Aperanton.ContinuumO4Restoration4D
import Aperanton.RungSchwingerLimit

set_option linter.style.header false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
-- Higher heartbeat ceiling for Schwartz iteratedFDeriv estimates and 4D orthogonal subgroup checks.
set_option maxHeartbeats 1600000

namespace Aperanton.OneRotationDistribution4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.Peristrophe
open Aperanton.RungSchwingerLimit
open Aperanton.ContinuumO4Restoration4D

noncomputable section

/-! ## Part 1. Operator-norm and multilinear estimates for the diagonal `O(4)` action -/

/-- Every matrix entry of an element of `O(4)` has absolute value at most `1`. -/
lemma abs_orthogonal_entry_le_one (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (μ ν : Fin 4) :
    |Q.1 μ ν| ≤ 1 := by
  have hrow : (Q.1 * star Q.1) μ μ = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ μ :=
    congrFun (congrFun (Unitary.mem_iff.mp Q.2).2 μ) μ
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Matrix.one_apply_eq] at hrow
  have hsq : Q.1 μ ν * Q.1 μ ν ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun κ : Fin 4 ↦ Q.1 μ κ * Q.1 μ κ)
      (fun κ _ ↦ mul_self_nonneg (Q.1 μ κ)) (Finset.mem_univ ν)
  exact abs_le_one_iff_mul_self_le_one.mpr hsq

/-- Pointwise sup-norm bound `‖o4EquivN n Q x‖ ≤ 4 * ‖x‖` uniform in `Q ∈ O(4)`. -/
lemma norm_o4EquivN_apply_le (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n) :
    ‖o4EquivN n Q x‖ ≤ 4 * ‖x‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun μ ↦ ?_
  rw [Real.norm_eq_abs]
  change |∑ ν : Fin 4, Q.1 μ ν * x i ν| ≤ 4 * ‖x‖
  calc |∑ ν : Fin 4, Q.1 μ ν * x i ν|
      ≤ ∑ ν : Fin 4, |Q.1 μ ν * x i ν| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ν : Fin 4, 1 * ‖x‖ := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        rw [abs_mul]
        have hx : |x i ν| ≤ ‖x‖ := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (x i) ν).trans (norm_le_pi_norm x i)
        exact mul_le_mul (abs_orthogonal_entry_le_one Q μ ν) hx (abs_nonneg _) zero_le_one
    _ = 4 * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Uniform operator-norm bound `‖(o4EquivN n Q).toContinuousLinearMap‖ ≤ 4`. -/
lemma norm_o4EquivN_toCLM_le (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ‖(o4EquivN n Q).toContinuousLinearMap‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_o4EquivN_apply_le n Q)

/-- Lower norm bound `‖x‖ ≤ 4 * ‖o4EquivN n Q x‖` uniform in `Q ∈ O(4)`. -/
lemma norm_le_four_mul_o4EquivN (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN n) :
    ‖x‖ ≤ 4 * ‖o4EquivN n Q x‖ := by
  calc ‖x‖ = ‖o4EquivN n (star Q) (o4EquivN n (star (star Q)) x)‖ := by
        rw [o4EquivN_star_cancel]
    _ = ‖o4EquivN n (star Q) (o4EquivN n Q x)‖ := by rw [star_star]
    _ ≤ 4 * ‖o4EquivN n Q x‖ := norm_o4EquivN_apply_le n (star Q) (o4EquivN n Q x)

/-- Entrywise `ℓ¹` distance of `Q ∈ O(4)` from the identity matrix. -/
def matEntryDist1 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, |Q.1 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν|

lemma continuous_matEntryDist1 : Continuous matEntryDist1 := by
  unfold matEntryDist1
  refine continuous_finsetSum _ fun μ _ ↦ continuous_finsetSum _ fun ν _ ↦ ?_
  have hentry : Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ Q.1 μ ν) :=
    (continuous_apply ν).comp ((continuous_apply μ).comp
      (continuous_subtype_val : Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
        (Q.1 : Fin 4 → Fin 4 → ℝ)))
  exact (hentry.sub continuous_const).abs

@[simp] lemma matEntryDist1_one : matEntryDist1 1 = 0 := by
  simp [matEntryDist1]

lemma matEntryDist1_nonneg (Q : Matrix.orthogonalGroup (Fin 4) ℝ) : 0 ≤ matEntryDist1 Q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma norm_o4EquivN_sub_id_le (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ‖(o4EquivN n Q).toContinuousLinearMap - ContinuousLinearMap.id ℝ (SpacetimeN n)‖ ≤
      matEntryDist1 Q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (matEntryDist1_nonneg Q) fun x ↦ ?_
  refine pi_norm_le_iff_of_nonneg (mul_nonneg (matEntryDist1_nonneg Q) (norm_nonneg x)) |>.mpr
    fun i ↦ ?_
  refine pi_norm_le_iff_of_nonneg (mul_nonneg (matEntryDist1_nonneg Q) (norm_nonneg x)) |>.mpr
    fun μ ↦ ?_
  rw [Real.norm_eq_abs]
  have hid : x i μ = ∑ ν : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν * x i ν := by
    simp [Matrix.one_apply]
  have hdiff : ((o4EquivN n Q).toContinuousLinearMap - ContinuousLinearMap.id ℝ (SpacetimeN n))
      x i μ = ∑ ν : Fin 4, (Q.1 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) * x i ν := by
    change (∑ ν : Fin 4, Q.1 μ ν * x i ν) - x i μ = _
    conv_lhs => rw [hid, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hdiff]
  calc |∑ ν : Fin 4, (Q.1 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) * x i ν|
      ≤ ∑ ν : Fin 4, |(Q.1 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν) * x i ν| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ν : Fin 4, |Q.1 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν| * ‖x‖ := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        rw [abs_mul]
        have hx : |x i ν| ≤ ‖x‖ := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (x i) ν).trans (norm_le_pi_norm x i)
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = (∑ ν : Fin 4, |Q.1 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν|) * ‖x‖ := by
        rw [← Finset.sum_mul]
    _ ≤ matEntryDist1 Q * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        unfold matEntryDist1
        exact Finset.single_le_sum
          (f := fun a : Fin 4 ↦ ∑ ν : Fin 4, |Q.1 a ν - (1 : Matrix (Fin 4) (Fin 4) ℝ) a ν|)
          (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ μ)

/-- Telescoping operator-norm bound for precomposing a continuous multilinear map with `L` vs `id`. -/
lemma norm_compCLM_sub_self_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    (L : E →L[ℝ] E) {B : ℝ} (hB1 : 1 ≤ B) (hLB : ‖L‖ ≤ B) :
    ‖M.compContinuousLinearMap (fun _ : Fin m ↦ L) - M‖ ≤
      (m : ℝ) * B ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ E‖ := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  refine (M.compContinuousLinearMap (fun _ : Fin m ↦ L) - M).opNorm_le_bound
    (by positivity) fun v ↦ ?_
  let u : ℕ → Fin m → E := fun j i ↦ if i.val < j then v i else L (v i)
  have hu0 : u 0 = fun i ↦ L (v i) := by
    funext i
    simp [u]
  have hum : u m = v := by
    funext i
    simp [u, i.isLt]
  have htel : M (u 0) - M (u m) = ∑ j ∈ Finset.range m, (M (u j) - M (u (j + 1))) := by
    have h := Finset.sum_range_sub' (fun j ↦ M (u j)) m
    exact h.symm
  change ‖M (fun i ↦ L (v i)) - M v‖ ≤ _
  conv_lhs => rw [← hu0, ← hum, htel]
  calc ‖∑ j ∈ Finset.range m, (M (u j) - M (u (j + 1)))‖
      ≤ ∑ j ∈ Finset.range m, ‖M (u j) - M (u (j + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range m,
        (B ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ E‖ * ∏ i : Fin m, ‖v i‖) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        let k : Fin m := ⟨j, hjm⟩
        have huj : u j = Function.update (u (j + 1)) k (L (v k)) := by
          funext i
          by_cases hik : i = k
          · subst hik
            simp [u, k]
          · have hval : i.val ≠ j := fun he ↦ hik (Fin.ext he)
            rw [Function.update_of_ne hik]
            dsimp [u]
            have hiff : (i.val < j) ↔ (i.val < j + 1) := by omega
            by_cases hlt : i.val < j
            · simp [hlt, hiff.mp hlt]
            · simp [hlt, mt hiff.mpr hlt]
        have huj1 : u (j + 1) = Function.update (u (j + 1)) k (v k) := by
          funext i
          by_cases hik : i = k
          · subst hik
            simp [u, k]
          · rw [Function.update_of_ne hik]
        have hdiff_eq : M (u j) - M (u (j + 1)) =
            M (Function.update (u (j + 1)) k ((L - ContinuousLinearMap.id ℝ E) (v k))) := by
          rw [congrArg M huj, congrArg M huj1, ← M.map_update_sub]
          rfl
        rw [hdiff_eq]
        have hprod_le :
            (∏ i : Fin m, ‖Function.update (u (j + 1)) k
              ((L - ContinuousLinearMap.id ℝ E) (v k)) i‖) ≤
            (∏ i : Fin m, ((if i = k then ‖L - ContinuousLinearMap.id ℝ E‖ else B) * ‖v i‖)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          by_cases hik : i = k
          · subst hik
            simp only [Function.update_self, ↓reduceIte]
            exact (L - ContinuousLinearMap.id ℝ E).le_opNorm (v k)
          · simp only [Function.update_of_ne hik, hik, ↓reduceIte]
            dsimp [u]
            split_ifs
            · calc ‖v i‖ = 1 * ‖v i‖ := (one_mul _).symm
                _ ≤ B * ‖v i‖ := mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)
            · exact (L.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hLB (norm_nonneg _))
        have hconst_prod :
            (∏ i : Fin m, (if i = k then ‖L - ContinuousLinearMap.id ℝ E‖ else B)) ≤
              ‖L - ContinuousLinearMap.id ℝ E‖ * B ^ m := by
          have hflt : Finset.univ.filter (fun i : Fin m ↦ i = k) = {k} := by
            ext i
            simp
          rw [Finset.prod_ite, hflt, Finset.prod_singleton, Finset.prod_const]
          have hcard : (Finset.univ.filter (fun i : Fin m ↦ ¬ i = k)).card = m - 1 := by
            have h1 := Finset.card_erase_of_mem (Finset.mem_univ k)
            rw [Finset.card_univ, Fintype.card_fin] at h1
            convert h1 using 2
            ext i
            simp [Finset.mem_erase, eq_comm]
          rw [hcard]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.sub_le m 1)) (norm_nonneg _)
        calc ‖M (Function.update (u (j + 1)) k ((L - ContinuousLinearMap.id ℝ E) (v k)))‖
            ≤ ‖M‖ * ∏ i : Fin m, ‖Function.update (u (j + 1)) k
                ((L - ContinuousLinearMap.id ℝ E) (v k)) i‖ := M.le_opNorm _
          _ ≤ ‖M‖ * ∏ i : Fin m,
                ((if i = k then ‖L - ContinuousLinearMap.id ℝ E‖ else B) * ‖v i‖) :=
              mul_le_mul_of_nonneg_left hprod_le (norm_nonneg M)
          _ = ‖M‖ * ((∏ i : Fin m, (if i = k then ‖L - ContinuousLinearMap.id ℝ E‖ else B)) *
                ∏ i : Fin m, ‖v i‖) := by rw [Finset.prod_mul_distrib]
          _ ≤ ‖M‖ * ((‖L - ContinuousLinearMap.id ℝ E‖ * B ^ m) * ∏ i : Fin m, ‖v i‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hconst_prod
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
                (norm_nonneg M)
          _ = B ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ E‖ * ∏ i : Fin m, ‖v i‖ := by ring
    _ = (m : ℝ) * B ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ E‖ * ∏ i : Fin m, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ## Part 2. Global Schwartz seminorm continuity of `schwartzO4N` (`P1`) -/

lemma schwartzO4N_one (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    schwartzO4N n 1 F = F := by
  ext x
  simp [schwartzO4N, o4EquivN, o4Equiv4]

lemma schwartzO4N_mul (n : ℕ) (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    schwartzO4N n (Q₁ * Q₂) F = schwartzO4N n Q₂ (schwartzO4N n Q₁ F) := by
  ext x
  simp [schwartzO4N, o4EquivN, o4Equiv4, Matrix.mulVec_mulVec]

lemma continuous_o4EquivN_eval (n : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n ↦ o4EquivN n p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun μ ↦ ?_
  change Continuous (fun p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n ↦
    ∑ ν : Fin 4, p.1.1 μ ν * p.2 i ν)
  refine continuous_finsetSum _ fun ν _ ↦ ?_
  have h1 : Continuous (fun p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n ↦ p.1.1 μ ν) :=
    (continuous_apply ν).comp ((continuous_apply μ).comp
      ((continuous_subtype_val : Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
        (Q.1 : Fin 4 → Fin 4 → ℝ)).comp continuous_fst))
  have h2 : Continuous (fun p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n ↦ p.2 i ν) :=
    (continuous_apply ν).comp ((continuous_apply i).comp
      (continuous_snd : Continuous fun p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n ↦
        (p.2 : Fin n → Fin 4 → ℝ)))
  exact h1.mul h2

/-- Continuity of `Q ↦ schwartzO4N n Q F` at the identity `1 ∈ O(4)` in the Schwartz topology. -/
lemma continuousAt_schwartzO4N_one (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    ContinuousAt (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ schwartzO4N n Q F) 1 := by
  change Tendsto (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ schwartzO4N n Q F)
    (𝓝 1) (𝓝 (schwartzO4N n 1 F))
  rw [schwartzO4N_one]
  rw [(schwartz_withSeminorms ℝ (SpacetimeN n) ℂ).tendsto_nhds
    (fun Q ↦ schwartzO4N n Q F) F]
  intro ⟨k, m⟩ ε hε
  let S₁ : ℝ := SchwartzMap.seminorm ℝ (k + 1) m F
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 m F
  have hS₁_nn : 0 ≤ S₁ := apply_nonneg (SchwartzMap.seminorm ℝ (k + 1) m) F
  have hS₀_nn : 0 ≤ S₀ := apply_nonneg (SchwartzMap.seminorm ℝ 0 m) F
  let C_tail : ℝ := (4 ^ (k + 1 + m) + 1) * S₁ + 1
  have hC_tail_pos : 0 < C_tail := by positivity
  let R : ℝ := max 1 (2 * C_tail / ε)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR_tail : 2 * C_tail / ε ≤ R := le_max_right _ _
  -- Exterior bound: for all `Q ∈ O(4)` and `R < ‖x‖`, the seminorm integrand is `≤ ε / 2`.
  have hext : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n), R < ‖x‖ →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑(schwartzO4N n Q F - F)) x‖ ≤ ε / 2 := by
    intro Q x hxR
    have hx_pos : 0 < ‖x‖ := hR_pos.trans hxR
    let LQ : SpacetimeN n →L[ℝ] SpacetimeN n := (o4EquivN n Q).toContinuousLinearMap
    have hf_sub : (⇑(schwartzO4N n Q F - F) : SpacetimeN n → ℂ) =
        (⇑F ∘ LQ) - ⇑F := rfl
    have hderiv_sub : iteratedFDeriv ℝ m (⇑(schwartzO4N n Q F - F)) x =
        iteratedFDeriv ℝ m (⇑F ∘ LQ) x - iteratedFDeriv ℝ m (⇑F) x := by
      rw [hf_sub]
      exact iteratedFDeriv_sub_apply (((F.smooth m).comp LQ.contDiff).contDiffAt)
        (F.smooth m).contDiffAt
    have hcomp : iteratedFDeriv ℝ m (⇑F ∘ LQ) x =
        (iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap (fun _ : Fin m ↦ LQ) :=
      LQ.iteratedFDeriv_comp_right (F.smooth m) x le_rfl
    rw [hderiv_sub, hcomp]
    have hnorm1 : ‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap
        (fun _ : Fin m ↦ LQ)‖ ≤ ‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m := by
      calc ‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖
          ≤ ‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * ∏ _i : Fin m, ‖LQ‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * ‖LQ‖ ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg LQ) (norm_o4EquivN_toCLM_le n Q) m)
              (norm_nonneg _)
    have hsem_x : ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (⇑F) x‖ ≤ S₁ :=
      SchwartzMap.le_seminorm ℝ (k + 1) m F x
    have hsem_Lx : ‖LQ x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ ≤ S₁ :=
      SchwartzMap.le_seminorm ℝ (k + 1) m F (LQ x)
    have hx_le_Lx : ‖x‖ ^ (k + 1) ≤ 4 ^ (k + 1) * ‖LQ x‖ ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg x) (norm_le_four_mul_o4EquivN n Q x) (k + 1)
    have hterm1 : ‖x‖ ^ (k + 1) * (‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m) ≤
        4 ^ (k + 1 + m) * S₁ := by
      calc ‖x‖ ^ (k + 1) * (‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m)
          ≤ (4 ^ (k + 1) * ‖LQ x‖ ^ (k + 1)) * (‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m) :=
            mul_le_mul_of_nonneg_right hx_le_Lx (by positivity)
        _ = 4 ^ (k + 1 + m) * (‖LQ x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖) := by
            rw [pow_add]
            ring
        _ ≤ 4 ^ (k + 1 + m) * S₁ := mul_le_mul_of_nonneg_left hsem_Lx (by positivity)
    have hsum_x : ‖x‖ ^ (k + 1) * ‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap
        (fun _ : Fin m ↦ LQ) - iteratedFDeriv ℝ m (⇑F) x‖ ≤ C_tail := by
      calc ‖x‖ ^ (k + 1) * ‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap
              (fun _ : Fin m ↦ LQ) - iteratedFDeriv ℝ m (⇑F) x‖
          ≤ ‖x‖ ^ (k + 1) * (‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap
              (fun _ : Fin m ↦ LQ)‖ + ‖iteratedFDeriv ℝ m (⇑F) x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ ‖x‖ ^ (k + 1) * (‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m +
              ‖iteratedFDeriv ℝ m (⇑F) x‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hnorm1 le_rfl) (by positivity)
        _ = ‖x‖ ^ (k + 1) * (‖iteratedFDeriv ℝ m (⇑F) (LQ x)‖ * 4 ^ m) +
              ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (⇑F) x‖ := by ring
        _ ≤ 4 ^ (k + 1 + m) * S₁ + S₁ := add_le_add hterm1 hsem_x
        _ ≤ C_tail := by
            dsimp [C_tail]
            linarith
    have hdiv : C_tail / ‖x‖ ≤ ε / 2 := by
      have h1 : C_tail / R ≤ ε / 2 := by
        rw [div_le_iff₀ hR_pos]
        have h2 := (div_le_iff₀ hε).mp hR_tail
        linarith
      exact (div_le_div_of_nonneg_left hC_tail_pos.le hR_pos hxR.le).trans h1
    calc ‖x‖ ^ k * ‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap
            (fun _ : Fin m ↦ LQ) - iteratedFDeriv ℝ m (⇑F) x‖
        = (‖x‖ ^ (k + 1) * ‖(iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap
            (fun _ : Fin m ↦ LQ) - iteratedFDeriv ℝ m (⇑F) x‖) / ‖x‖ := by
          rw [pow_succ, mul_assoc, mul_comm (‖x‖), ← mul_assoc, mul_div_cancel_right₀ _ hx_pos.ne']
      _ ≤ C_tail / ‖x‖ := div_le_div_of_nonneg_right hsum_x hx_pos.le
      _ ≤ ε / 2 := hdiv
  -- Compact ball `closedBall 0 R`: split into shift of basepoint + multilinear slot telescoping.
  let δ₁ : ℝ := ε / (4 * (R ^ k * 4 ^ m + 1))
  have hδ₁_pos : 0 < δ₁ := by positivity
  let ψ : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n → ℝ :=
    fun p ↦ ‖iteratedFDeriv ℝ m (⇑F) (o4EquivN n p.1 p.2) - iteratedFDeriv ℝ m (⇑F) p.2‖
  have hψ_cont : Continuous ψ := by
    have hD : Continuous (iteratedFDeriv ℝ m (⇑F)) :=
      (F.smooth m).continuous_iteratedFDeriv le_rfl
    exact ((hD.comp (continuous_o4EquivN_eval n)).sub (hD.comp continuous_snd)).norm
  have hopen : IsOpen {p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n | ψ p < δ₁} :=
    isOpen_lt hψ_cont continuous_const
  have hsub_tube : ({1} : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) ×ˢ
      Metric.closedBall (0 : SpacetimeN n) R ⊆
      {p : Matrix.orthogonalGroup (Fin 4) ℝ × SpacetimeN n | ψ p < δ₁} := by
    rintro ⟨Q, x⟩ ⟨hQ, _⟩
    dsimp at hQ
    rw [Set.mem_singleton_iff.mp hQ]
    change ‖iteratedFDeriv ℝ m (⇑F) (o4EquivN n 1 x) - iteratedFDeriv ℝ m (⇑F) x‖ < δ₁
    have h1x : o4EquivN n 1 x = x := by
      ext i μ
      simp [o4EquivN, o4Equiv4]
    rw [h1x, sub_self, norm_zero]
    exact hδ₁_pos
  obtain ⟨U₁, V₁, hU₁_open, _, h1_mem_U₁, hball_sub_V₁, htube⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : SpacetimeN n) R)
      hopen hsub_tube
  let δ₂ : ℝ := ε / (4 * (R ^ k * (m : ℝ) * 4 ^ m * S₀ + 1))
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hU₂_nhds : {Q : Matrix.orthogonalGroup (Fin 4) ℝ | matEntryDist1 Q < δ₂} ∈ 𝓝 1 := by
    refine (isOpen_lt continuous_matEntryDist1 continuous_const).mem_nhds ?_
    simpa [matEntryDist1_one] using hδ₂_pos
  filter_upwards [hU₁_open.mem_nhds (h1_mem_U₁ (Set.mem_singleton 1)), hU₂_nhds] with Q hQU₁ hQδ₂
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k m (schwartzO4N n Q F - F)
    (by positivity : 0 ≤ ε / 2) fun x ↦ ?_) (by linarith)
  rcases lt_or_ge R ‖x‖ with hxR | hxR
  · exact hext Q x hxR
  · have hx_ball : x ∈ Metric.closedBall (0 : SpacetimeN n) R := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hψ_lt : ψ (Q, x) < δ₁ := htube (Set.mk_mem_prod hQU₁ (hball_sub_V₁ hx_ball))
    let LQ : SpacetimeN n →L[ℝ] SpacetimeN n := (o4EquivN n Q).toContinuousLinearMap
    have hf_sub : (⇑(schwartzO4N n Q F - F) : SpacetimeN n → ℂ) =
        (⇑F ∘ LQ) - ⇑F := rfl
    have hderiv_sub : iteratedFDeriv ℝ m (⇑(schwartzO4N n Q F - F)) x =
        (iteratedFDeriv ℝ m (⇑F) (LQ x)).compContinuousLinearMap (fun _ : Fin m ↦ LQ) -
          iteratedFDeriv ℝ m (⇑F) x := by
      rw [hf_sub,
        iteratedFDeriv_sub_apply (((F.smooth m).comp LQ.contDiff).contDiffAt)
          (F.smooth m).contDiffAt,
        LQ.iteratedFDeriv_comp_right (F.smooth m) x le_rfl]
    rw [hderiv_sub]
    let M₁ := iteratedFDeriv ℝ m (⇑F) (LQ x)
    let M₂ := iteratedFDeriv ℝ m (⇑F) x
    have hsplit : M₁.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂ =
        (M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ) +
          (M₂.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂) := by
      ext v
      change M₁ (fun i ↦ LQ (v i)) - M₂ v =
        (M₁ (fun i ↦ LQ (v i)) - M₂ (fun i ↦ LQ (v i))) + (M₂ (fun i ↦ LQ (v i)) - M₂ v)
      abel
    rw [hsplit]
    have hxpow : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg x) hxR k
    have hp1 : ‖x‖ ^ k * ‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖ ≤ ε / 4 := by
      have hcomp_le : ‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖ ≤
          ψ (Q, x) * 4 ^ m := by
        calc ‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖
            ≤ ‖M₁ - M₂‖ * ∏ _i : Fin m, ‖LQ‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ = ‖M₁ - M₂‖ * ‖LQ‖ ^ m := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ψ (Q, x) * 4 ^ m :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg LQ) (norm_o4EquivN_toCLM_le n Q) m)
                (norm_nonneg _)
      calc ‖x‖ ^ k * ‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖
          ≤ R ^ k * (ψ (Q, x) * 4 ^ m) :=
            mul_le_mul hxpow hcomp_le (norm_nonneg _) (by positivity)
        _ = (R ^ k * 4 ^ m) * ψ (Q, x) := by ring
        _ ≤ (R ^ k * 4 ^ m + 1) * δ₁ := by
            have h1 : (R ^ k * 4 ^ m) * ψ (Q, x) ≤ (R ^ k * 4 ^ m) * δ₁ :=
              mul_le_mul_of_nonneg_left hψ_lt.le (by positivity)
            linarith [hδ₁_pos]
        _ = ε / 4 := by
            dsimp [δ₁]
            field_simp
    have hp2 : ‖x‖ ^ k * ‖M₂.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂‖ ≤ ε / 4 := by
      have hM₂_le : ‖M₂‖ ≤ S₀ := by
        simpa [S₀] using SchwartzMap.le_seminorm ℝ 0 m F x
      have htel := norm_compCLM_sub_self_le m M₂ LQ (by norm_num : (1 : ℝ) ≤ 4)
        (norm_o4EquivN_toCLM_le n Q)
      have hLQ_id : ‖LQ - ContinuousLinearMap.id ℝ (SpacetimeN n)‖ ≤ δ₂ :=
        (norm_o4EquivN_sub_id_le n Q).trans (le_of_lt hQδ₂)
      calc ‖x‖ ^ k * ‖M₂.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂‖
          ≤ R ^ k * ((m : ℝ) * 4 ^ m * ‖M₂‖ *
              ‖LQ - ContinuousLinearMap.id ℝ (SpacetimeN n)‖) :=
            mul_le_mul hxpow htel (norm_nonneg _) (by positivity)
        _ ≤ R ^ k * ((m : ℝ) * 4 ^ m * S₀ * δ₂) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hM₂_le (by positivity)) hLQ_id
              (norm_nonneg _) (by positivity)
        _ = (R ^ k * (m : ℝ) * 4 ^ m * S₀) * δ₂ := by ring
        _ ≤ (R ^ k * (m : ℝ) * 4 ^ m * S₀ + 1) * δ₂ := by linarith [hδ₂_pos]
        _ = ε / 4 := by
            dsimp [δ₂]
            field_simp
    calc ‖x‖ ^ k * ‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ) +
            (M₂.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂)‖
        ≤ ‖x‖ ^ k * (‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖ +
            ‖M₂.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖x‖ ^ k * ‖(M₁ - M₂).compContinuousLinearMap (fun _ : Fin m ↦ LQ)‖ +
            ‖x‖ ^ k * ‖M₂.compContinuousLinearMap (fun _ : Fin m ↦ LQ) - M₂‖ := by ring
      _ ≤ ε / 4 + ε / 4 := add_le_add hp1 hp2
      _ = ε / 2 := by ring

/-- **GLOBAL SCHWARTZ `O(4)` ORBIT CONTINUITY (`P1`):**
    For every `n : ℕ` and `F : SchwartzMap (SpacetimeN n) ℂ`, the orbit map
    `Q ↦ schwartzO4N n Q F` is continuous on all of `Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem continuous_schwartzO4N (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ schwartzO4N n Q F) := by
  rw [continuous_iff_continuousAt]
  intro Q₀
  let G := schwartzO4N n Q₀ F
  have h1 : ContinuousAt (fun R : Matrix.orthogonalGroup (Fin 4) ℝ ↦ schwartzO4N n R G) 1 :=
    continuousAt_schwartzO4N_one n G
  have hmul : ContinuousAt (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ Q₀⁻¹ * Q) Q₀ :=
    (continuous_const.mul continuous_id).continuousAt
  have hcomp : ContinuousAt
      (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ schwartzO4N n (Q₀⁻¹ * Q) G) Q₀ := by
    have h1' : ContinuousAt (fun R : Matrix.orthogonalGroup (Fin 4) ℝ ↦ schwartzO4N n R G)
        (Q₀⁻¹ * Q₀) := by
      simpa [inv_mul_cancel] using h1
    exact ContinuousAt.comp h1' hmul
  refine hcomp.congr (Filter.Eventually.of_forall fun Q ↦ ?_)
  dsimp [G]
  rw [← schwartzO4N_mul, mul_inv_cancel_left]

/-! ## Part 3. Closed stabilizer submonoid & single-rotation rigidity (`P2`) -/

/-- The `O(4)` stabilizer submonoid of a tempered distribution `T : TemperedDistribution (SpacetimeN n) ℂ`. -/
def o4StabilizerSubmonoid {n : ℕ} (T : TemperedDistribution (SpacetimeN n) ℂ) :
    Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {Q | ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (schwartzO4N n Q F) = T F}
  one_mem' F := by rw [schwartzO4N_one]
  mul_mem' {Q₁ Q₂} h₁ h₂ F := by rw [schwartzO4N_mul, h₂, h₁]

/-- The `O(4)` stabilizer of any tempered distribution is topologically closed in `O(4)`. -/
theorem isClosed_o4StabilizerSubmonoid {n : ℕ} (T : TemperedDistribution (SpacetimeN n) ℂ) :
    IsClosed (o4StabilizerSubmonoid T : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  have heq : (o4StabilizerSubmonoid T : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
      ⋂ F : SchwartzMap (SpacetimeN n) ℂ,
        {Q : Matrix.orthogonalGroup (Fin 4) ℝ | T (schwartzO4N n Q F) = T F} := by
    ext Q
    simp [o4StabilizerSubmonoid]
  rw [heq]
  have hTcont : Continuous (fun G : SchwartzMap (SpacetimeN n) ℂ ↦ T G) := map_continuous T
  exact isClosed_iInter fun F ↦
    isClosed_eq (hTcont.comp (continuous_schwartzO4N n F)) continuous_const

/-- **SINGLE-ROTATION RIGIDITY FOR GLOBAL TEMPERED DISTRIBUTIONS (`P2`):**
    If `T : TemperedDistribution (SpacetimeN n) ℂ` is invariant under the 24 coordinate-axis
    permutations `SignedPerm4.ofPerm σ` and the single rational Pythagorean rotation
    `rot01Orthogonal (3 / 5) (4 / 5) _`, then `T` is invariant under ALL of `O(4)` (including
    all continuous rotations and all improper reflections). -/
theorem temperedDistribution_o4_of_perm_and_rot01 {n : ℕ}
    (T : TemperedDistribution (SpacetimeN n) ℂ)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n (toOrthogonal (ofPerm σ)) F) = T F)
    (hrot35 : ∀ F : SchwartzMap (SpacetimeN n) ℂ,
      T (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) = T F) :
    ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n Q F) = T F := by
  have htop : o4StabilizerSubmonoid T = ⊤ :=
    closedSubmonoid_perm_and_rot01_eq_top (o4StabilizerSubmonoid T)
      (isClosed_o4StabilizerSubmonoid T) hperm hrot35
  intro Q F
  have hmem : Q ∈ o4StabilizerSubmonoid T := by
    rw [htop]
    trivial
  exact hmem F

/-! ## Part 4. Periodic and finite-torus rung slot-invariance rigidity (`P3`) -/

/-- **PERIODIC SINGLE-ROTATION SLOT-INVARIANCE RIGIDITY (`P3a`):**
    If `T : TemperedDistribution (SpacetimeN n) ℂ` has period `L > 0` along axis `0` in each slot
    (or along every axis) and is invariant under the 24 coordinate-axis permutations plus
    `rot01Orthogonal (3 / 5) (4 / 5) _`, then `T` is invariant under independent translations of
    every slot `i : Fin n` by every vector `w : Spacetime4`. -/
theorem periodic_slot_invariant_of_perm_and_rot01 {n : ℕ}
    (T : TemperedDistribution (SpacetimeN n) ℂ) {L : ℝ} (hL : 0 < L)
    (hper0 : ∀ (i : Fin n) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i (Pi.single 0 L : Spacetime4) F) = T F)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n (toOrthogonal (ofPerm σ)) F) = T F)
    (hrot35 : ∀ F : SchwartzMap (SpacetimeN n) ℂ,
      T (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) = T F) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i w F) = T F := by
  have ho4 := temperedDistribution_o4_of_perm_and_rot01 T hperm hrot35
  have hper_all : ∀ (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i (Pi.single μ L : Spacetime4) F) = T F := by
    intro i μ F
    have hvec : (toOrthogonal (ofPerm (Equiv.swap 0 μ))).1.mulVec (Pi.single 0 L : Spacetime4) =
        (Pi.single μ L : Spacetime4) := by
      funext ν
      fin_cases μ <;> fin_cases ν <;>
        simp [toOrthogonal, toMatrix, ofPerm, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Pi.single_apply, Equiv.swap_apply_def]
    rw [← hvec]
    exact slotShift_rot_invariant (fun G ↦ T G) ho4 i (Pi.single 0 L : Spacetime4) (hper0 i)
      (toOrthogonal (ofPerm (Equiv.swap 0 μ))) F
  exact slot_translation_invariant_of_periodic_of_o4 n (fun G ↦ T G) L hL hper_all ho4

/-- **RUNG-LIMIT SINGLE-ROTATION RIGIDITY (`P3b`):**
    On fixed-physical-side finite tori (`SiteFieldFamily`), if `rungLimit` is
    invariant under the 24 coordinate-axis permutations and the single rotation
    `rot01Orthogonal (3 / 5) (4 / 5) _`, then `rungLimit` is invariant under independent spacetime
    translations of every slot `i : Fin n` — proving rigorously that any non-constant
    `O(4)`-invariant continuum Yang-Mills limit must take diverging physical box size. -/
theorem rungLimit_slot_invariant_of_rot01
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Φ : SiteFieldFamily G) {s : G → ℝ} (hs : Continuous s)
    (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) {a_UV : ℝ} (ha : 0 < a_UV) (n : ℕ)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit s β M hM a_UV (Φ.rung M) n
        (schwartzO4N n (toOrthogonal (ofPerm σ)) F) =
        rungLimit s β M hM a_UV (Φ.rung M) n F)
    (hrot35 : ∀ F : SchwartzMap (SpacetimeN n) ℂ,
      rungLimit s β M hM a_UV (Φ.rung M) n
        (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) =
        rungLimit s β M hM a_UV (Φ.rung M) n F) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit s β M hM a_UV (Φ.rung M) n (slotShift n i w F) =
        rungLimit s β M hM a_UV (Φ.rung M) n F := by
  have ho4 := temperedDistribution_o4_of_perm_and_rot01
    (rungLimit s β M hM a_UV (Φ.rung M) n) hperm hrot35
  exact SiteFieldFamily.rungLimit_slot_invariant_of_o4 Φ hs β M hM ha n ho4

/-! ## Part 5. Two-sided controls (`P4`): `SignedPerm4` range and `taxicabGlobalDist2` -/

/-- **CONTROL A (`signedPerm4_range_closed_ne_top`):**
    The 384-element hyperoctahedral image `Set.range SignedPerm4.toOrthogonal` is a closed proper
    subset of `O(4)` containing all 24 axis permutations and reflections yet missing
    `rot01Orthogonal (3 / 5) (4 / 5) _`. -/
theorem signedPerm4_range_closed_ne_top :
    IsClosed (Set.range toOrthogonal) ∧
      (∀ σ : Equiv.Perm (Fin 4), toOrthogonal (ofPerm σ) ∈ Set.range toOrthogonal) ∧
      rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∉ Set.range toOrthogonal := by
  refine ⟨(Set.finite_range toOrthogonal).isClosed, fun σ ↦ ⟨ofPerm σ, rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h00 : (toOrthogonal g).1 0 0 = (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)).1 0 0 :=
    congrFun (congrFun (congrArg Subtype.val hg) 0) 0
  have hrhs : (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)).1 0 0 = 3 / 5 := by
    simp [rot01Orthogonal, rot01Matrix]
  rw [hrhs] at h00
  have hcases : (toOrthogonal g).1 0 0 = 0 ∨ (toOrthogonal g).1 0 0 = 1 ∨
      (toOrthogonal g).1 0 0 = -1 := by
    change toMatrix g 0 0 = 0 ∨ toMatrix g 0 0 = 1 ∨ toMatrix g 0 0 = -1
    simp only [toMatrix, Matrix.of_apply]
    split_ifs
    · right; right; rfl
    · right; left; rfl
    · left; rfl
  rcases hcases with h | h | h <;> linarith

/-- Global `L^∞` weight `x ↦ exp(-‖x_0 - x_1‖_1)` on `SpacetimeN 2`. -/
def taxicabPairWeight (x : SpacetimeN 2) : ℂ :=
  ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)

lemma memLp_taxicabPairWeight : MemLp taxicabPairWeight ⊤ (volume : Measure (SpacetimeN 2)) := by
  refine memLp_top_of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hcont : Continuous taxicabPairWeight :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (Aperanton.OneRotationRadial.continuous_taxicab.comp
            ((continuous_apply 0).sub (continuous_apply 1))).neg)
    exact hcont.aestronglyMeasurable
  · unfold taxicabPairWeight
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hnn : 0 ≤ Aperanton.OneRotationRadial.taxicab (x 0 - x 1) :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith

/-- **GLOBAL TAXICAB 2-POINT TEMPERED DISTRIBUTION (`taxicabGlobalDist2`):**
    `F ↦ ∫_{ℝ^4 × ℝ^4} F(x_0, x_1) exp(-‖x_0 - x_1‖_1) dx` as a genuine element of
    `TemperedDistribution (SpacetimeN 2) ℂ`. -/
def taxicabGlobalDist2 : TemperedDistribution (SpacetimeN 2) ℂ :=
  MeasureTheory.Lp.toTemperedDistribution (MemLp.toLp taxicabPairWeight memLp_taxicabPairWeight)

lemma taxicabGlobalDist2_apply (F : SchwartzMap (SpacetimeN 2) ℂ) :
    taxicabGlobalDist2 F =
      ∫ x : SpacetimeN 2,
        F x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ) := by
  unfold taxicabGlobalDist2
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp memLp_taxicabPairWeight] with x hx
  rw [hx, smul_eq_mul]
  rfl

lemma taxicab_toOrthogonal_eq (g : SignedPerm4) (v : Spacetime4) :
    Aperanton.OneRotationRadial.taxicab ((toOrthogonal g).1.mulVec v) =
      Aperanton.OneRotationRadial.taxicab v := by
  unfold Aperanton.OneRotationRadial.taxicab
  have hcoord : ∀ μ : Fin 4, |((toOrthogonal g).1.mulVec v) μ| = |v (g.perm μ)| := by
    intro μ
    have hsum : ((toOrthogonal g).1.mulVec v) μ =
        (if g.neg μ then -1 else 1) * v (g.perm μ) := by
      change ∑ ν : Fin 4, toMatrix g μ ν * v ν = _
      rw [Finset.sum_eq_single (g.perm μ)]
      · simp [toMatrix]
      · intro ν _ hν
        have hne : g.perm μ ≠ ν := hν.symm
        simp [toMatrix, hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, abs_mul]
    split_ifs <;> simp
  simp_rw [hcoord]
  exact Equiv.sum_comp g.perm (fun ν : Fin 4 ↦ |v ν|)

/-- **CONTROL B (`taxicabGlobalDist2_signedPerm_and_not_o4`):**
    `taxicabGlobalDist2` is invariant under all 384 hyperoctahedral transformations
    `SignedPerm4` (including all 24 axis permutations and reflections), yet fails invariance
    under `rot01Orthogonal (3 / 5) (4 / 5) _` and therefore fails continuous `O(4)` invariance. -/
theorem taxicabGlobalDist2_signedPerm_and_not_o4 :
    (∀ (g : SignedPerm4) (F : SchwartzMap (SpacetimeN 2) ℂ),
      taxicabGlobalDist2 (schwartzO4N 2 (toOrthogonal g) F) = taxicabGlobalDist2 F) ∧
    (∃ F : SchwartzMap (SpacetimeN 2) ℂ,
      taxicabGlobalDist2 (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
        taxicabGlobalDist2 F) ∧
    (¬ ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN 2) ℂ),
      taxicabGlobalDist2 (schwartzO4N 2 Q F) = taxicabGlobalDist2 F) := by
  have hsp : ∀ (g : SignedPerm4) (F : SchwartzMap (SpacetimeN 2) ℂ),
      taxicabGlobalDist2 (schwartzO4N 2 (toOrthogonal g) F) = taxicabGlobalDist2 F := by
    intro g F
    rw [taxicabGlobalDist2_apply, taxicabGlobalDist2_apply]
    let Q := toOrthogonal g
    have hpoint : ∀ x : SpacetimeN 2,
        schwartzO4N 2 Q F x *
          ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ) =
        F (o4EquivN 2 Q x) *
          ((Real.exp (-Aperanton.OneRotationRadial.taxicab
            ((o4EquivN 2 Q x) 0 - (o4EquivN 2 Q x) 1)) : ℝ) : ℂ) := by
      intro x
      have hsub : (o4EquivN 2 Q x) 0 - (o4EquivN 2 Q x) 1 = Q.1.mulVec (x 0 - x 1) := by
        change Q.1.mulVec (x 0) - Q.1.mulVec (x 1) = Q.1.mulVec (x 0 - x 1)
        exact (Matrix.mulVec_sub Q.1 (x 0) (x 1)).symm
      rw [hsub, taxicab_toOrthogonal_eq g (x 0 - x 1)]
      rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN 2 Q).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN 2 Q)
      (fun y : SpacetimeN 2 ↦
        F y * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (y 0 - y 1)) : ℝ) : ℂ))
  obtain ⟨F_off, hF_off⟩ := taxicabOffDiagTwoPoint_not_o4.2
  have hex : ∃ F : SchwartzMap (SpacetimeN 2) ℂ,
      taxicabGlobalDist2 (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
        taxicabGlobalDist2 F := by
    refine ⟨F_off.1, ?_⟩
    intro heq
    apply hF_off
    have h1 : taxicabOffDiagTwoPoint
        (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_off) =
        taxicabGlobalDist2
          (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_off.1) := by
      rw [taxicabGlobalDist2_apply]
      rfl
    have h2 : taxicabOffDiagTwoPoint F_off = taxicabGlobalDist2 F_off.1 := by
      rw [taxicabGlobalDist2_apply]
      rfl
    rw [h1, h2]
    exact heq
  refine ⟨hsp, hex, ?_⟩
  intro hall
  obtain ⟨F, hF⟩ := hex
  exact hF (hall _ F)

end

end Aperanton.OneRotationDistribution4D

#print axioms Aperanton.OneRotationDistribution4D.continuous_schwartzO4N
#print axioms Aperanton.OneRotationDistribution4D.isClosed_o4StabilizerSubmonoid
#print axioms Aperanton.OneRotationDistribution4D.temperedDistribution_o4_of_perm_and_rot01
#print axioms Aperanton.OneRotationDistribution4D.periodic_slot_invariant_of_perm_and_rot01
#print axioms Aperanton.OneRotationDistribution4D.rungLimit_slot_invariant_of_rot01
#print axioms Aperanton.OneRotationDistribution4D.signedPerm4_range_closed_ne_top
#print axioms Aperanton.OneRotationDistribution4D.taxicabGlobalDist2_signedPerm_and_not_o4
