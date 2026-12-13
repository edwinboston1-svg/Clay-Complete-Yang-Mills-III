/-
  Aperanton/OffDiagTubePolyBoundAndLocality4D.lean -- ΑΛΗΘΕΙΑ (`TubePolyBoundAndLocality`):
    YM Record §5.2 & Audit §§4.1–4.2 (Step 10) —
    Bounded-Imaginary-Part Polynomial Inverse-Cone-Gap Temperedness (`HasBoundedImTubePolyBound`)
    of `WordSystem.cwTube` and `tubeKernel` for Every `OffDiagLimitLaws C₀ S` (`1 ≤ C₀`),
    Unconditional Vladimirov Tempered Boundary Distributions `wightmanOfOffDiag` with
    `hWightman_zero`, `hTube_wightman_boundary`, `hWightman_shift`, and `hWightman_lorentz`,
    Unconditional All-`n` Jost Spacelike Local Commutativity `wightmanOfOffDiag_locality`
    (`n = 0, 1, 2, 3, …`, Zero `hface` Hypothesis!) via Compact Spacelike Cutoffs and `WB8`
    Tilt-Swap Continuation, and Explicit Known-Answer Evaluation on `modelS`.

  Serves: `DOCS/III-OS-OFFDIAG-TUBE-POLYBOUND-AND-NPOINT-LOCALITY-4D-PREREGISTRATION.md`
    (committed FIRST at `6c91605d30`, rows `TL1`–`TL4`).

  Honest Scope Boundary (Law 29 & Law 51):
    Strictly unconditional `W = 0` axiomatic quantum field theory (Vladimirov 1966,
    Bargmann–Hall–Wightman 1957, Osterwalder–Schrader 1973/1975; strict Clay Spec §105 compliance,
    zero conditional open-wall wrappers). Binds `OffDiagLimitLaws C₀ S` and `tubeKernel` directly.
    Does NOT prove `(UNB)`, `hoffB`, `hrot`, or `hUrsell4_lb` on `ymExpect4D` / `swapDefect4D`,
    and does NOT prove the four-dimensional continuum Yang–Mills mass gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTubeKernel4D
import Aperanton.OSGlobalPoincareGroupLaw4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

open Filter Set Topology MeasureTheory Metric Finset
open scoped ComplexConjugate InnerProductSpace SchwartzMap

namespace Aperanton.OffDiagTubePolyBoundAndLocality4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.Peristrophe Aperanton.LorentzForwardTube4D
open Aperanton.OSReconstructionAndJost4D Aperanton.OSRealTime
open Aperanton.OSWightmanBoundaryAndLocality4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.MellinGap (WordSystem ConeDecay halfN tubeSet
  eucl eucl_nonneg abs_le_eucl gw gwc gwc_eq_gw contK contK_nonneg mellinBd cE cE_nonneg
  integral_norm_gw_le gw_decay le_of_pow_step integrable_gw integrable_exp_neg_sum_eucl
  integrable_exp_neg_mul_abs integrable_prod_prod)

noncomputable section

/-! ## Section 1. Bounded-Imaginary-Part Polynomial Temperedness of `WordSystem.cwTube` and `tubeKernel` (`TL1`) -/

/-- **BOUNDED-IMAGINARY-PART POLYNOMIAL INVERSE-CONE-GAP GROWTH ON `ForwardTubeSet m` (`TL1`):**
    On every bounded-imaginary-part slice `{ζ ∈ ForwardTubeSet m | ∀ j, ‖imVec4 (ζ j)‖ ≤ R}`,
    `T` grows at most polynomially in `∏ j, (1 + ‖ζ j‖)` and `∏ j, (coneGap4D (imVec4 (ζ j)))⁻¹`
    with fixed exponents `(M, p)` independent of `ζ`. -/
def HasBoundedImTubePolyBound (m : ℕ) (T : (Fin m → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ (C : ℝ) (M p : ℕ), 0 ≤ C ∧
    ∀ ζ : Fin m → Fin 4 → ℂ, ζ ∈ ForwardTubeSet m →
      (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ)))

private lemma finset_prod_le_prod_nn {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finset_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_pow_two_nat_between :
    ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, k < 2 ^ m ∧ 2 ^ m ≤ 4 * k
  | 0, hk => absurd hk (by omega)
  | 1, _ => ⟨1, by omega, by omega⟩
  | k + 2, _ => by
    obtain ⟨m, hm1, hm2⟩ := exists_pow_two_nat_between (k + 1) (by omega)
    by_cases hlt : k + 2 < 2 ^ m
    · exact ⟨m, hlt, by omega⟩
    · refine ⟨m + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

private lemma exists_pow_two_real_between {X : ℝ} (hX : 1 ≤ X) :
    ∃ m : ℕ, X < ((2 ^ m : ℕ) : ℝ) ∧ ((2 ^ m : ℕ) : ℝ) ≤ 8 * X := by
  let k : ℕ := Nat.floor X + 1
  obtain ⟨m, hm1, hm2⟩ := exists_pow_two_nat_between k (by omega)
  refine ⟨m, ?_, ?_⟩
  · have h1 : X < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one X
    have h2 : (k : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm1
    exact h1.trans h2
  · have h1 : ((2 ^ m : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm2
    have h2 : (k : ℝ) ≤ X + 1 := by
      dsimp [k]; push_cast
      linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ X)]
    linarith

/-- Explicit `N`-th power polynomial bound on `contK c β r o_N` when `o_N ≤ N * (o + 1)` and
    `(N : ℝ) ≤ K * g⁻¹`: the `N` inside `(o_N !)` and `(4 o_N)^{β o_N r}` becomes an outer `^ N`
    power whose base depends polynomially on `c` and `g⁻¹`. -/
private lemma contK_poly_pow_bound (β r o : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    let D : ℕ := (β + 1) * (o + 1) * (r + 1) + 4
    let q_cont : ℕ := β * D + D + D * r
    let A_cont : ℝ := Real.exp (Real.pi * r / 2) * (K * (D : ℝ)) ^ (β * D) *
      (4 * K * (D : ℝ)) ^ D * ((2 * K * (D : ℝ)) ^ D) ^ r
    1 ≤ A_cont ∧
      ∀ {c g : ℝ} {N o_N : ℕ}, 1 ≤ c → 0 < g → g ≤ 1 → 1 ≤ N →
        o_N ≤ N * (o + 1) → (N : ℝ) ≤ K * g⁻¹ →
        contK c β r o_N ≤ (A_cont * c * (g⁻¹) ^ q_cont) ^ N := by
  intro D q_cont A_cont
  have hD4 : 4 ≤ D := by dsimp [D]; omega
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hKD1 : 1 ≤ K * (D : ℝ) := one_le_mul_of_one_le_of_one_le hK hD1
  have h4KD1 : 1 ≤ 4 * K * (D : ℝ) := by linarith
  have h2KD1 : 1 ≤ 2 * K * (D : ℝ) := by linarith
  have hexp1 : 1 ≤ Real.exp (Real.pi * r / 2) := Real.one_le_exp (by positivity)
  have hA1 : 1 ≤ A_cont := by
    dsimp [A_cont]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hexp1 (one_le_pow₀ hKD1))
        (one_le_pow₀ h4KD1))
      (one_le_pow₀ (one_le_pow₀ h2KD1))
  refine ⟨hA1, fun {c g N o_N} hc hg0 hg1 hN1 ho_N hNK ↦ ?_⟩
  have hginv1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
  have hND_ge_o : o_N ≤ N * D := by
    have hle : o + 1 ≤ D := by
      dsimp [D]
      have : 1 * (o + 1) * 1 ≤ (β + 1) * (o + 1) * (r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
      omega
    exact ho_N.trans (Nat.mul_le_mul_left N hle)
  have hND_ge_bor : 1 + β * o_N * r + 3 ≤ N * D := by
    have h1 : β * o_N * r ≤ N * (β * (o + 1) * r) := by
      calc β * o_N * r ≤ β * (N * (o + 1)) * r :=
            Nat.mul_le_mul_right r (Nat.mul_le_mul_left β ho_N)
        _ = N * (β * (o + 1) * r) := by ring
    have h2 : 4 ≤ 4 * N := by omega
    have h3 : β * (o + 1) * r + 4 ≤ D := by
      dsimp [D]
      have : β * (o + 1) * r ≤ (β + 1) * (o + 1) * (r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
      omega
    calc 1 + β * o_N * r + 3 = β * o_N * r + 4 := by omega
      _ ≤ N * (β * (o + 1) * r) + 4 * N := by omega
      _ = N * (β * (o + 1) * r + 4) := by ring
      _ ≤ N * D := Nat.mul_le_mul_left N h3
  have hND_real : ((N * D : ℕ) : ℝ) ≤ (K * (D : ℝ)) * g⁻¹ := by
    push_cast
    calc (N : ℝ) * (D : ℝ) ≤ (K * g⁻¹) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hNK (by positivity)
      _ = (K * (D : ℝ)) * g⁻¹ := by ring
  have hND1 : (1 : ℝ) ≤ ((N * D : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul hN1 (show 1 ≤ D by omega))
  -- Factor 1: `(o_N !)^β ≤ (((K * D) * g⁻¹)^(β * D))^N`
  have hf1 : ((o_N.factorial : ℕ) : ℝ) ^ β ≤ (((K * (D : ℝ)) * g⁻¹) ^ (β * D)) ^ N := by
    have hfac : o_N.factorial ≤ (N * D) ^ (N * D) :=
      (Nat.factorial_le hND_ge_o).trans (Nat.factorial_le_pow (N * D))
    have hfacR : ((o_N.factorial : ℕ) : ℝ) ≤ ((N * D : ℕ) : ℝ) ^ (N * D) := by exact_mod_cast hfac
    calc ((o_N.factorial : ℕ) : ℝ) ^ β
        ≤ (((N * D : ℕ) : ℝ) ^ (N * D)) ^ β := pow_le_pow_left₀ (by positivity) hfacR β
      _ ≤ (((K * (D : ℝ)) * g⁻¹) ^ (N * D)) ^ β :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) hND_real (N * D)) β
      _ = (((K * (D : ℝ)) * g⁻¹) ^ (β * D)) ^ N := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
  -- Factor 2: `(4 * o_N)^(β * o_N * r) ≤ ((4 * K * D * g⁻¹)^D)^N`
  have hf2 : (4 * (o_N : ℝ) * (1 + (0 : ℝ))) ^ (β * o_N * r) ≤
      (((4 * K * (D : ℝ)) * g⁻¹) ^ D) ^ N := by
    rw [add_zero, mul_one]
    have hbor_le : β * o_N * r ≤ N * D := by omega
    have hbase_ge1 : (1 : ℝ) ≤ (4 * K * (D : ℝ)) * g⁻¹ :=
      one_le_mul_of_one_le_of_one_le h4KD1 hginv1
    by_cases ho0 : o_N = 0
    · subst ho0; simp only [Nat.mul_zero, Nat.zero_mul, pow_zero]
      exact one_le_pow₀ (one_le_pow₀ hbase_ge1)
    · have ho1 : (1 : ℝ) ≤ 4 * (o_N : ℝ) := by
        have : (1 : ℝ) ≤ (o_N : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ho0)
        linarith
      have hle_base : 4 * (o_N : ℝ) ≤ (4 * K * (D : ℝ)) * g⁻¹ := by
        have hleN : (o_N : ℝ) ≤ ((N * D : ℕ) : ℝ) := by exact_mod_cast hND_ge_o
        linarith [hND_real]
      calc (4 * (o_N : ℝ)) ^ (β * o_N * r)
          ≤ ((4 * K * (D : ℝ)) * g⁻¹) ^ (β * o_N * r) :=
            pow_le_pow_left₀ (by positivity) hle_base _
        _ ≤ ((4 * K * (D : ℝ)) * g⁻¹) ^ (N * D) :=
            pow_le_pow_right₀ hbase_ge1 hbor_le
        _ = (((4 * K * (D : ℝ)) * g⁻¹) ^ D) ^ N := by
            rw [← pow_mul, mul_comm N D]
  -- Factor 3: `(((1 + β * o_N * r)! * 2^(1 + β * o_N * r + 3)))^r ≤ ((((2 * K * D * g⁻¹)^D)^r))^N`
  have hf3 : ((((1 + β * o_N * r).factorial : ℕ) : ℝ) * 2 ^ (1 + β * o_N * r + 3)) ^ r ≤
      ((((2 * K * (D : ℝ)) * g⁻¹) ^ D) ^ r) ^ N := by
    have hle1 : 1 + β * o_N * r ≤ N * D := by omega
    have hfac : (1 + β * o_N * r).factorial ≤ (N * D) ^ (N * D) :=
      (Nat.factorial_le hle1).trans (Nat.factorial_le_pow (N * D))
    have hfacR : (((1 + β * o_N * r).factorial : ℕ) : ℝ) ≤ ((N * D : ℕ) : ℝ) ^ (N * D) := by
      exact_mod_cast hfac
    have hpow2 : (2 : ℝ) ^ (1 + β * o_N * r + 3) ≤ (2 : ℝ) ^ (N * D) :=
      pow_le_pow_right₀ (by norm_num) hND_ge_bor
    have hprod : (((1 + β * o_N * r).factorial : ℕ) : ℝ) * 2 ^ (1 + β * o_N * r + 3) ≤
        ((2 * K * (D : ℝ)) * g⁻¹) ^ (N * D) := by
      calc (((1 + β * o_N * r).factorial : ℕ) : ℝ) * 2 ^ (1 + β * o_N * r + 3)
          ≤ ((N * D : ℕ) : ℝ) ^ (N * D) * (2 : ℝ) ^ (N * D) :=
            mul_le_mul hfacR hpow2 (by positivity) (by positivity)
        _ ≤ ((K * (D : ℝ)) * g⁻¹) ^ (N * D) * (2 : ℝ) ^ (N * D) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hND_real (N * D)) (by positivity)
        _ = ((2 * K * (D : ℝ)) * g⁻¹) ^ (N * D) := by
            rw [← mul_pow]; congr 1; ring
    calc ((((1 + β * o_N * r).factorial : ℕ) : ℝ) * 2 ^ (1 + β * o_N * r + 3)) ^ r
        ≤ (((2 * K * (D : ℝ)) * g⁻¹) ^ (N * D)) ^ r :=
          pow_le_pow_left₀ (by positivity) hprod r
      _ = ((((2 * K * (D : ℝ)) * g⁻¹) ^ D) ^ r) ^ N := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  -- Factor 0: `c * exp(π r / 2) ≤ (c * exp(π r / 2))^N`
  have hf0 : c * Real.exp (Real.pi * r / 2) * 1 ≤ (c * Real.exp (Real.pi * r / 2)) ^ N := by
    rw [mul_one]
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le hc hexp1) (by omega)
  unfold contK mellinBd
  have hcomb : contK c β r o_N ≤
      (c * Real.exp (Real.pi * r / 2)) ^ N *
        (((K * (D : ℝ)) * g⁻¹) ^ (β * D)) ^ N *
        (((4 * K * (D : ℝ)) * g⁻¹) ^ D) ^ N *
        ((((2 * K * (D : ℝ)) * g⁻¹) ^ D) ^ r) ^ N := by
    unfold contK mellinBd
    have hm1 : c * Real.exp (Real.pi * r / 2) * 1 * ((o_N.factorial : ℕ) : ℝ) ^ β *
        (4 * (o_N : ℝ) * (1 + 0)) ^ (β * o_N * r) ≤
        (c * Real.exp (Real.pi * r / 2)) ^ N *
          (((K * (D : ℝ)) * g⁻¹) ^ (β * D)) ^ N *
          (((4 * K * (D : ℝ)) * g⁻¹) ^ D) ^ N := by
      exact mul_le_mul (mul_le_mul hf0 hf1 (by positivity) (by positivity))
        hf2 (by positivity) (by positivity)
    exact mul_le_mul hm1 hf3 (by positivity) (by positivity)
  refine hcomb.trans (le_of_eq ?_)
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  congr 1
  dsimp [A_cont, q_cont]
  rw [mul_pow (K * (D : ℝ)) g⁻¹, mul_pow (4 * K * (D : ℝ)) g⁻¹,
    mul_pow (2 * K * (D : ℝ)) g⁻¹, mul_pow ((2 * K * (D : ℝ)) ^ D) ((g⁻¹) ^ D),
    ← pow_mul (g⁻¹) D r, pow_add (g⁻¹) (β * D + D) (D * r), pow_add (g⁻¹) (β * D) D]
  ring

/-- Separated-ceiling bound on `cwf` with no cone (`B` bounds `(ζ j).re` and `eucl (b j)`, while
    `W` bounds `‖ζ j‖`): exponential factors depend ONLY on `B`, never on `W`! -/
private lemma norm_cwf_gw_poly_raw
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    {V : (Fin 3 → ℝ) → K →L[ℂ] K} {τ : (Fin 3 → ℝ) → ι → ι} {e : ι}
    (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    {B W g : ℝ} (hB : 1 ≤ B) (hW : 1 ≤ W) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (q u b : Fin r → Fin 3 → ℝ)
    (hbox : ∀ j : Fin r, ‖ζ j‖ ≤ W ∧ (ζ j).re ≤ B ∧ eucl (b j) + g ≤ (ζ j).re) :
    ‖S.cwf τ r a ζ (fun j ↦ gw (q j) (u j) (b j))‖ ≤
      Real.exp ((r : ℝ) * (B ^ 2 / 4 + B) + B * ∑ j : Fin r, eucl (q j)) *
        (contK c β r (∑ j, ord (a j)) *
          (g⁻¹ * (W * g⁻¹) ^ (β * (∑ j, ord (a j)) * r + 2)) ^ r *
          ∏ j, nu (a j)) := by
  have hc0 : 0 ≤ c := by linarith [H.growth.one_le]
  have hnu0 := H.growth.nu_nonneg
  have hζ_half : ζ ∈ halfN r := fun j ↦
    lt_of_lt_of_le hg0 (le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2.2)
  have hbB : ∀ j : Fin r, eucl (b j) ≤ B := fun j ↦ by
    linarith [(hbox j).2.1, (hbox j).2.2, hg0]
  have h0 := H.norm_cwf_le S r a hζ_half (f := fun j ↦ gw (q j) (u j) (b j))
    (fun j ↦ integrable_gw _ _ _)
  have hI : ∏ j : Fin r, ∫ x, ‖gw (q j) (u j) (b j) x‖ ≤
      Real.exp ((r : ℝ) * (B ^ 2 / 4) + B * ∑ j : Fin r, eucl (q j)) := by
    have h : ∏ j : Fin r, ∫ x, ‖gw (q j) (u j) (b j) x‖ ≤
        ∏ j : Fin r, Real.exp (B ^ 2 / 4 + B * eucl (q j)) :=
      finset_prod_le_prod_nn (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun j _ ↦ integral_norm_gw_le (q j) (u j) (b j) (hbB j)
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
    exact h
  have hexp_re : ∏ j : Fin r, Real.exp (ζ j).re ≤ Real.exp ((r : ℝ) * B) := by
    have h : ∏ j : Fin r, Real.exp (ζ j).re ≤ ∏ _j : Fin r, Real.exp B :=
      finset_prod_le_prod_nn (fun _ _ ↦ (Real.exp_pos _).le)
        fun j _ ↦ Real.exp_le_exp.mpr (hbox j).2.1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h
    exact h
  let κ_exp : ℕ := β * (∑ j, ord (a j)) * r + 2
  have hrat : ∏ j : Fin r, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ_exp) ≤
      (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r := by
    have h : ∏ j : Fin r, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ_exp) ≤
        ∏ _j : Fin r, (g⁻¹ * (W * g⁻¹) ^ κ_exp) := by
      refine finset_prod_le_prod_nn (fun j _ ↦ ?_) fun j _ ↦ ?_
      · have hre : g ≤ (ζ j).re := le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2.2
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (pow_nonneg (div_nonneg (norm_nonneg _) (hg0.le.trans hre)) _)
      · have hre : g ≤ (ζ j).re := le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2.2
        have hzn : g ≤ ‖ζ j‖ := hre.trans (Complex.re_le_norm _)
        have hdiv : ‖ζ j‖ / (ζ j).re ≤ W * g⁻¹ := by
          rw [ ← div_eq_mul_inv]
          exact div_le_div₀ (by linarith) (hbox j).1 hg0 hre
        exact mul_le_mul (inv_anti₀ hg0 hzn)
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hg0.le.trans hre)) hdiv _)
          (pow_nonneg (div_nonneg (norm_nonneg _) (hg0.le.trans hre)) _)
          (inv_nonneg.mpr hg0.le)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hK_nn := contK_nonneg hc0 β r (∑ j, ord (a j))
  have hN_nn : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun _ _ ↦ hnu0 _
  have hP2_nn : 0 ≤ ∏ j : Fin r, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ_exp) := by
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hre : g ≤ (ζ j).re := le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2.2
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hg0.le.trans hre)) _)
  have hcwBd : WordSystem.cwBd c β ord nu r a ζ ≤
      Real.exp ((r : ℝ) * B) *
        (contK c β r (∑ j, ord (a j)) * (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r * ∏ j, nu (a j)) := by
    unfold WordSystem.cwBd
    change (∏ j, Real.exp (ζ j).re) *
      (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
        ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ_exp)) ≤ _
    calc (∏ j, Real.exp (ζ j).re) *
          (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
            ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ_exp))
        ≤ Real.exp ((r : ℝ) * B) *
          (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
            (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r) :=
          mul_le_mul hexp_re (mul_le_mul_of_nonneg_left hrat (mul_nonneg hK_nn hN_nn))
            (mul_nonneg (mul_nonneg hK_nn hN_nn) hP2_nn) (Real.exp_pos _).le
      _ = Real.exp ((r : ℝ) * B) *
          (contK c β r (∑ j, ord (a j)) * (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r * ∏ j, nu (a j)) := by
          ring
  have hcw0 : 0 ≤ WordSystem.cwBd c β ord nu r a ζ :=
    (norm_nonneg _).trans (H.norm_cw_le S r a (fun _ ↦ 0) hζ_half)
  refine h0.trans ?_
  calc (∏ j, ∫ x, ‖gw (q j) (u j) (b j) x‖) * WordSystem.cwBd c β ord nu r a ζ
      ≤ Real.exp ((r : ℝ) * (B ^ 2 / 4) + B * ∑ j, eucl (q j)) *
          (Real.exp ((r : ℝ) * B) *
            (contK c β r (∑ j, ord (a j)) * (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r * ∏ j, nu (a j))) :=
        mul_le_mul hI hcwBd hcw0 (Real.exp_pos _).le
    _ = (Real.exp ((r : ℝ) * (B ^ 2 / 4) + B * ∑ j, eucl (q j)) * Real.exp ((r : ℝ) * B)) *
          (contK c β r (∑ j, ord (a j)) * (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r * ∏ j, nu (a j)) := by
        ring
    _ = Real.exp ((r : ℝ) * (B ^ 2 / 4 + B) + B * ∑ j, eucl (q j)) *
          (contK c β r (∑ j, ord (a j)) * (g⁻¹ * (W * g⁻¹) ^ κ_exp) ^ r * ∏ j, nu (a j)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **POLYNOMIAL-IN-`(c, W, g⁻¹)` WINDOW DECAY (`TL1` CORE ENGINE):**
    With imaginary ceiling `B ≥ 1` separated from total norm ceiling `W ≥ 1`, `N`-fold doubling
    (`N ≤ 8 * 4^(r+2) * B * g⁻¹`) cancels `N` out of all `W` and `g⁻¹` exponents under
    `le_of_pow_step`, yielding fixed polynomial degrees `(d_c o, d_W o, d_g o)` and linear
    momentum decay rate `g / 4^(r + 1)`. -/
private theorem cwf_decay_poly {B : ℝ} (hB : 1 ≤ B) (β : ℕ) :
    ∀ r : ℕ, ∃ (K_dec : ℕ → ℝ) (d_c d_W d_g : ℕ → ℕ),
      Monotone K_dec ∧ (∀ o, 1 ≤ K_dec o) ∧
      Monotone d_c ∧ Monotone d_W ∧ Monotone d_g ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ}
        {V : (Fin 3 → ℝ) → K →L[ℂ] K} {τ : (Fin 3 → ℝ) → ι → ι} {e : ι}
        (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e),
        ConeDecay S.T V →
        ∀ {g W : ℝ}, 0 < g → g ≤ 1 → 1 ≤ W →
        ∀ (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) (q u b : Fin r → Fin 3 → ℝ),
          (∀ j : Fin r, ‖ζ j‖ ≤ W ∧ (ζ j).re ≤ B ∧ eucl (b j) + g ≤ (ζ j).re) →
          ‖S.cwf τ r a ζ (fun j ↦ gw (q j) (u j) (b j))‖ ≤
            K_dec (∑ j, ord (a j)) * c ^ d_c (∑ j, ord (a j)) *
              W ^ d_W (∑ j, ord (a j)) * (g⁻¹) ^ d_g (∑ j, ord (a j)) *
              (∏ j, nu (a j)) *
              Real.exp (-((g / (4 : ℝ) ^ (r + 1)) * ∑ j, eucl (q j))) := by
  intro r
  induction r with
  | zero =>
    refine ⟨fun o ↦ 1 + ∑ o' ∈ Finset.range (o + 1), ((o'.factorial : ℕ) : ℝ) ^ β,
      fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, monotone_const, monotone_const, monotone_const, ?_⟩
    · intro o₁ o₂ hle
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hle)) (fun _ _ _ ↦ by positivity))
    · intro o
      have : 0 ≤ ∑ o' ∈ Finset.range (o + 1), ((o'.factorial : ℕ) : ℝ) ^ β :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    · intro K _ _ _ Gen ι ord nu c V τ e S H _ g W hg0 hg1 hW a ζ q u b hbox
      have hraw := norm_cwf_gw_poly_raw S H hB hW hg0 hg1 0 a q u b hbox
      have hsum0 : ∑ j : Fin 0, eucl (q j) = 0 := by simp
      rw [hsum0] at hraw ⊢
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.exp_zero, one_mul,
        pow_zero, pow_one, neg_zero, mul_one] at hraw ⊢
      have hc0 : 0 ≤ c := by linarith [H.growth.one_le]
      have hnu0 := H.growth.nu_nonneg
      have hN_nn : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun _ _ ↦ hnu0 _
      have hcont0 : contK c β 0 (∑ j, ord (a j)) =
          ((∑ j, ord (a j)).factorial : ℝ) ^ β * c := by
        unfold contK mellinBd; simp; ring
      rw [hcont0] at hraw
      have hle_K : (((∑ j, ord (a j)).factorial : ℕ) : ℝ) ^ β ≤
          1 + ∑ o' ∈ Finset.range (∑ j, ord (a j) + 1), ((o'.factorial : ℕ) : ℝ) ^ β := by
        have hmem := Finset.self_mem_range_succ (∑ j, ord (a j))
        have hsing := Finset.single_le_sum (f := fun o' : ℕ ↦ ((o'.factorial : ℕ) : ℝ) ^ β)
          (fun _ _ ↦ by positivity) hmem
        linarith
      exact hraw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle_K hc0) hN_nn)
  | succ r ih =>
    obtain ⟨K', d_c', d_W', d_g', hK'm, hK'1, hdc'm, hdW'm, hdg'm, hih⟩ := ih
    let K_N : ℝ := 8 * (4 : ℝ) ^ (r + 2) * B
    have hK_N1 : 1 ≤ K_N := by
      dsimp [K_N]
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (r + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    let D_fn : ℕ → ℕ := fun o ↦ (β + 1) * (o + 1) * ((r + 1) + 1) + 4
    let q_cont_fn : ℕ → ℕ := fun o ↦ β * D_fn o + D_fn o + D_fn o * (r + 1)
    let A_cont_fn : ℕ → ℝ := fun o ↦
      Real.exp (Real.pi * (r + 1 : ℕ) / 2) * (K_N * (D_fn o : ℝ)) ^ (β * D_fn o) *
        (4 * K_N * (D_fn o : ℝ)) ^ (D_fn o) * ((2 * K_N * (D_fn o : ℝ)) ^ (D_fn o)) ^ (r + 1)
    let Eb : ℝ := 2 * Real.exp B * (10 + 4 * B) * Real.exp 1
    have hEb1 : 1 ≤ Eb := by
      dsimp [Eb]
      have heB : 1 ≤ Real.exp B := Real.one_le_exp (by linarith)
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h1 : 1 ≤ 2 * Real.exp B := by linarith [heB]
      have h2 : 1 ≤ 10 + 4 * B := by linarith [hB]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) he1
    let K_step_raw : ℕ → ℝ := fun o ↦
      (Eb * K' o) * (Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) * A_cont_fn o)
    let dc_raw : ℕ → ℕ := fun o ↦ d_c' o + 1
    let dW_raw : ℕ → ℕ := fun o ↦
      (d_W' o + 1) + (β * (o + 1) * (r + 1) + 2) * (r + 1)
    let dg_raw : ℕ → ℕ := fun o ↦
      (d_g' o + 2) + q_cont_fn o + (1 + (β * (o + 1) * (r + 1) + 2)) * (r + 1)
    let K_dec : ℕ → ℝ := fun o ↦ 1 + ∑ o' ∈ Finset.range (o + 1), K_step_raw o'
    let d_c : ℕ → ℕ := fun o ↦ ∑ o' ∈ Finset.range (o + 1), dc_raw o'
    let d_W : ℕ → ℕ := fun o ↦ ∑ o' ∈ Finset.range (o + 1), dW_raw o'
    let d_g : ℕ → ℕ := fun o ↦ ∑ o' ∈ Finset.range (o + 1), dg_raw o'
    have hKraw_nn : ∀ o, 0 ≤ K_step_raw o := fun o ↦ by
      have hA := (contK_poly_pow_bound β (r + 1) o hK_N1).1
      have hK' := hK'1 o
      dsimp [K_step_raw, A_cont_fn, D_fn] at hA ⊢
      positivity
    refine ⟨K_dec, d_c, d_W, d_g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro o₁ o₂ hle
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hle)) (fun i _ _ ↦ hKraw_nn i))
    · intro o
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (o + 1)) ↦ hKraw_nn i]
    · intro o₁ o₂ hle
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hle))
    · intro o₁ o₂ hle
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hle))
    · intro o₁ o₂ hle
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hle))
    · intro K _ _ _ Gen ι ord nu c V τ e S H hcone g W hg0 hg1 hW a ζ q u b hbox
      have hc1 : 1 ≤ c := H.growth.one_le
      have hnu0 := H.growth.nu_nonneg
      have hginv1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
      let b₀ : ι := a 0
      let a' : Fin (r + 1) → ι := Fin.tail a
      let o' : ℕ := ∑ j, ord (a' j)
      let o : ℕ := ord b₀ + o'
      have ho_eq : ∑ j, ord (a j) = o := by
        dsimp [o, b₀, a', o']
        conv_lhs => rw [← Fin.cons_self_tail a]
        exact Fin.sum_univ_succ (fun j ↦ ord (Fin.cons (a 0) (Fin.tail a) j))
      let Pν : ℝ := ∏ j, nu (a' j)
      have hPν0 : 0 ≤ Pν := Finset.prod_nonneg fun _ _ ↦ hnu0 _
      have hnu_eq : ∏ j, nu (a j) = nu b₀ * Pν := by
        dsimp [b₀, a', Pν]
        conv_lhs => rw [← Fin.cons_self_tail a]
        exact Fin.prod_univ_succ (fun j ↦ nu (Fin.cons (a 0) (Fin.tail a) j))
      let Sq : ℝ := ∑ j : Fin r, eucl (q j.succ)
      have hSq0 : 0 ≤ Sq := Finset.sum_nonneg fun _ _ ↦ eucl_nonneg _
      have hq0_nn := eucl_nonneg (q 0)
      have hq_eq : ∑ j, eucl (q j) = eucl (q 0) + Sq := Fin.sum_univ_succ _
      -- Doubling exponent `N = 2 ^ m` with `X_thr < N ≤ K_N * g⁻¹`
      let X_thr : ℝ := (4 : ℝ) ^ (r + 2) * B * g⁻¹
      have hX_thr1 : 1 ≤ X_thr := by
        dsimp [X_thr]
        have : (1 : ℝ) ≤ (4 : ℝ) ^ (r + 2) := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hB) hginv1
      obtain ⟨m, hm_gt, hm_le⟩ := exists_pow_two_real_between hX_thr1
      let N : ℕ := 2 ^ m
      have hN1 : 1 ≤ N := Nat.one_le_two_pow
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hNK : (N : ℝ) ≤ K_N * g⁻¹ := by
        dsimp [N, K_N, X_thr] at hm_le ⊢
        linarith
      let ρ' : ℝ := g / (4 : ℝ) ^ (r + 1)
      have hρ'0 : 0 < ρ' := by dsimp [ρ']; positivity
      have hrate1 : (B + g / 2) / (N : ℝ) ≤ g / 4 := by
        rw [div_le_iff₀ hNpos]
        have h16 : (6 : ℝ) ≤ (4 : ℝ) ^ (r + 2) := by
          have : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have h1 : 4 * (B + g / 2) * g⁻¹ ≤ X_thr := by
          have hgB : g / 2 ≤ B / 2 := by linarith
          have h2 : 4 * (B + g / 2) ≤ 6 * B := by linarith
          calc 4 * (B + g / 2) * g⁻¹ ≤ (6 * B) * g⁻¹ :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ ((4 : ℝ) ^ (r + 2) * B) * g⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 (by positivity))
                  (by positivity)
            _ = X_thr := rfl
        have hlt : 4 * (B + g / 2) * g⁻¹ < (N : ℝ) := lt_of_le_of_lt h1 hm_gt
        have hmul := mul_lt_mul_of_pos_right hlt hg0
        rw [mul_assoc, inv_mul_cancel₀ hg0.ne', mul_one] at hmul
        linarith
      have hrate2 : (B + ρ') / (N : ℝ) ≤ ρ' / 2 := by
        rw [div_le_iff₀ hNpos]
        have hρ'_le : ρ' ≤ B := by
          have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (r + 1) := by
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have : g / (4 : ℝ) ^ (r + 1) ≤ 1 / 4 :=
            div_le_div₀ zero_le_one hg1 (by norm_num) h4
          dsimp [ρ']; linarith
        have hdiv : 2 * (B + ρ') / ρ' ≤ X_thr := by
          have h1 : 2 * (B + ρ') / ρ' = 2 * (B / ρ') + 2 := by
            field_simp [hρ'0.ne']
          have h2 : B / ρ' = (4 : ℝ) ^ (r + 1) * B * g⁻¹ := by
            dsimp [ρ']; field_simp [hg0.ne']
          have h3 : (1 : ℝ) ≤ B * g⁻¹ := one_le_mul_of_one_le_of_one_le hB hginv1
          have h4 : 2 * (4 : ℝ) ^ (r + 1) + 2 ≤ (4 : ℝ) ^ (r + 2) := by
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [pow_succ (4 : ℝ) (r + 1)]; linarith
          rw [h1, h2]
          dsimp [X_thr]; nlinarith
        have hlt : 2 * (B + ρ') / ρ' < (N : ℝ) := lt_of_le_of_lt hdiv hm_gt
        have hmul := mul_lt_mul_of_pos_right hlt hρ'0
        rw [div_mul_cancel₀ _ hρ'0.ne'] at hmul
        linarith
      -- First gap `s` and `cE(ζ 0 - s)`
      let f : Fin (r + 1) → (Fin 3 → ℝ) → ℂ := fun j ↦ gw (q j) (u j) (b j)
      have hfi : ∀ j, Integrable (f j) := fun _ ↦ integrable_gw _ _ _
      have hζ_half : ζ ∈ halfN (r + 1) := fun j ↦
        lt_of_lt_of_le hg0 (le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2.2)
      let s : ℝ := eucl (b 0) + g / 2
      have hs0 : 0 < s := by dsimp [s]; have := eucl_nonneg (b 0); positivity
      have hsζ : s < (ζ 0).re := by dsimp [s]; linarith [(hbox 0).2.2]
      have hsb : eucl (b 0) ≤ s := by dsimp [s]; linarith
      let κ : ℝ := Real.exp (-((g / 2) * eucl (q 0)) + g ^ 2 / 16)
      have hκp : ∀ p : Fin 3 → ℝ, Real.exp (-(s * eucl p)) * ‖Aperanton.MellinGap.fourierF (f 0) p‖ ≤ κ := by
        intro p
        have h := gw_decay (q 0) (u 0) (b 0) p hsb
        have e1 : -((s - eucl (b 0)) * eucl (q 0)) + (s - eucl (b 0)) ^ 2 / 4 =
            -((g / 2) * eucl (q 0)) + g ^ 2 / 16 := by dsimp [s]; ring
        rw [e1] at h; exact h
      have hone := H.cwf_one_inequality S hcone r b₀ a' hζ_half hfi hs0 hsζ hκp m
      change _ ^ N ≤ _ at hone
      have hzre : g / 2 ≤ (ζ 0 - (s : ℂ)).re := by
        rw [Complex.sub_re, Complex.ofReal_re]; dsimp [s]; linarith [(hbox 0).2.2]
      have hzre0 : 0 < (ζ 0 - (s : ℂ)).re := lt_of_lt_of_le (by positivity) hzre
      have hzreB : (ζ 0 - (s : ℂ)).re ≤ B := by
        rw [Complex.sub_re, Complex.ofReal_re]; linarith [(hbox 0).2.1]
      have hznorm : ‖ζ 0 - (s : ℂ)‖ ≤ (2 + B) * W := by
        have hs_le : s ≤ B + 1 := by
          dsimp [s]; linarith [(hbox 0).2.1, (hbox 0).2.2, hg1]
        calc ‖ζ 0 - (s : ℂ)‖ ≤ ‖ζ 0‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
          _ = ‖ζ 0‖ + s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
          _ ≤ W + (B + 1) := add_le_add (hbox 0).1 hs_le
          _ ≤ (2 + B) * W := by nlinarith
      have hcE_exp : cE (ζ 0 - (s : ℂ)) * Real.exp (g ^ 2 / 16) ≤ Eb * W * (g⁻¹) ^ 2 := by
        unfold cE
        have hexpB : Real.exp (ζ 0 - (s : ℂ)).re ≤ Real.exp B := Real.exp_le_exp.mpr hzreB
        have hexp_g : Real.exp (g ^ 2 / 16) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by nlinarith [hg0, hg1])
        have h1 : 1 / (ζ 0 - (s : ℂ)).re ≤ 2 * W * (g⁻¹) ^ 2 := by
          have ha : 1 / (ζ 0 - (s : ℂ)).re ≤ 2 * g⁻¹ := by
            rw [one_div]; exact (inv_anti₀ (by positivity) hzre).trans (le_of_eq (by field_simp))
          have hb : 1 ≤ W * g⁻¹ := one_le_mul_of_one_le_of_one_le hW hginv1
          calc 1 / (ζ 0 - (s : ℂ)).re ≤ (2 * g⁻¹) * 1 := by linarith
            _ ≤ (2 * g⁻¹) * (W * g⁻¹) := mul_le_mul_of_nonneg_left hb (by positivity)
            _ = 2 * W * (g⁻¹) ^ 2 := by ring
        have h2 : ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2 ≤ (8 + 4 * B) * W * (g⁻¹) ^ 2 := by
          have hsq : (g / 2) ^ 2 ≤ (ζ 0 - (s : ℂ)).re ^ 2 :=
            pow_le_pow_left₀ (by positivity) hzre 2
          calc ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2
              ≤ ((2 + B) * W) / (g / 2) ^ 2 :=
                div_le_div₀ (by positivity) hznorm (by positivity) hsq
            _ = (8 + 4 * B) * W * (g⁻¹) ^ 2 := by field_simp [hg0.ne']; ring
        have hsum : 1 / (ζ 0 - (s : ℂ)).re + ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2 ≤
            (10 + 4 * B) * W * (g⁻¹) ^ 2 := by linarith
        calc (2 * Real.exp (ζ 0 - (s : ℂ)).re *
              (1 / (ζ 0 - (s : ℂ)).re + ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2)) *
              Real.exp (g ^ 2 / 16)
            ≤ (2 * Real.exp B * ((10 + 4 * B) * W * (g⁻¹) ^ 2)) * Real.exp 1 := by
              refine mul_le_mul ?_ hexp_g (Real.exp_pos _).le (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hexpB zero_le_two) hsum
                (by positivity) (by positivity)
          _ = Eb * W * (g⁻¹) ^ 2 := by dsimp [Eb]; ring
      -- Tail induction bound
      have hboxt : ∀ j : Fin r, ‖Fin.tail ζ j‖ ≤ W ∧ (Fin.tail ζ j).re ≤ B ∧
          eucl (Fin.tail b j) + g ≤ (Fin.tail ζ j).re := fun j ↦ hbox j.succ
      have hrest := hih S H hcone hg0 hg1 hW a' (Fin.tail ζ) (Fin.tail q) (Fin.tail u)
        (Fin.tail b) hboxt
      have ho'o : o' ≤ o := by dsimp [o]; omega
      have hmono_tail : K' o' * c ^ d_c' o' * W ^ d_W' o' * (g⁻¹) ^ d_g' o' ≤
          K' o * c ^ d_c' o * W ^ d_W' o * (g⁻¹) ^ d_g' o := by
        have m1 := hK'm ho'o
        have m2 : c ^ d_c' o' ≤ c ^ d_c' o := pow_le_pow_right₀ hc1 (hdc'm ho'o)
        have m3 : W ^ d_W' o' ≤ W ^ d_W' o := pow_le_pow_right₀ hW (hdW'm ho'o)
        have m4 : (g⁻¹) ^ d_g' o' ≤ (g⁻¹) ^ d_g' o := pow_le_pow_right₀ hginv1 (hdg'm ho'o)
        have hc0 : 0 ≤ c := by linarith
        have hW0 : 0 ≤ W := by linarith
        have hKo0 : 0 ≤ K' o := by linarith [hK'1 o]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul m1 m2 (pow_nonneg hc0 _) hKo0) m3 (pow_nonneg hW0 _) (by positivity))
          m4 (by positivity) (by positivity)
      let A_pre : ℝ := (Eb * K' o) * c ^ d_c' o * W ^ (d_W' o + 1) * (g⁻¹) ^ (d_g' o + 2)
      have hA_pre1 : 1 ≤ A_pre := by
        dsimp [A_pre]
        have := hK'1 o
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hEb1 this)
              (one_le_pow₀ hc1))
            (one_le_pow₀ hW))
          (one_le_pow₀ hginv1)
      let A : ℝ := A_pre * Pν * Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq)
      have hA0 : 0 ≤ A :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hA_pre1) hPν0) (Real.exp_pos _).le
      have hX0 : 0 ≤ cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ := by
        have := cE_nonneg hzre0
        have : 0 ≤ κ := (Real.exp_pos _).le
        positivity
      have hXA : cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ ≤ A := by
        have htail_eq : Fin.tail f = fun j ↦ gw (Fin.tail q j) (Fin.tail u j) (Fin.tail b j) := rfl
        rw [htail_eq]
        have hrest' : ‖S.cwf τ r a' (Fin.tail ζ) (fun j ↦ gw (Fin.tail q j) (Fin.tail u j) (Fin.tail b j))‖ ≤
            (K' o * c ^ d_c' o * W ^ d_W' o * (g⁻¹) ^ d_g' o) * Pν * Real.exp (-(ρ' * Sq)) := by
          refine hrest.trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono_tail hPν0)
            (Real.exp_pos _).le
        have hκ_split : κ = Real.exp (-((g / 2) * eucl (q 0))) * Real.exp (g ^ 2 / 16) := by
          dsimp [κ]; rw [← Real.exp_add]
        rw [hκ_split]
        calc cE (ζ 0 - (s : ℂ)) * (Real.exp (-((g / 2) * eucl (q 0))) * Real.exp (g ^ 2 / 16)) *
              ‖S.cwf τ r a' (Fin.tail ζ) (fun j ↦ gw (Fin.tail q j) (Fin.tail u j) (Fin.tail b j))‖
            = (cE (ζ 0 - (s : ℂ)) * Real.exp (g ^ 2 / 16)) * Real.exp (-((g / 2) * eucl (q 0))) *
              ‖S.cwf τ r a' (Fin.tail ζ) (fun j ↦ gw (Fin.tail q j) (Fin.tail u j) (Fin.tail b j))‖ := by ring
          _ ≤ (Eb * W * (g⁻¹) ^ 2) * Real.exp (-((g / 2) * eucl (q 0))) *
              ((K' o * c ^ d_c' o * W ^ d_W' o * (g⁻¹) ^ d_g' o) * Pν * Real.exp (-(ρ' * Sq))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right hcE_exp (Real.exp_pos _).le) hrest'
                (norm_nonneg _) (by positivity)
          _ = A := by
              dsimp [A, A_pre]
              have hexp_add : Real.exp (-((g / 2) * eucl (q 0))) * Real.exp (-(ρ' * Sq)) =
                  Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) := by
                rw [sub_eq_add_neg, Real.exp_add]
              rw [pow_add W (d_W' o) 1, pow_one, pow_add (g⁻¹) (d_g' o) 2]
              linear_combination ((Eb * K' o) * c ^ d_c' o * W ^ d_W' o * W *
                (g⁻¹) ^ d_g' o * (g⁻¹) ^ 2 * Pν) * hexp_add
      -- Doubled word `Fin.cons (S.doubled b₀ m) a'`
      let a_dbl : Fin (r + 2) → ι := Fin.cons (S.doubled b₀ m) a'
      have hcr := norm_cwf_gw_poly_raw S H hB hW hg0 hg1 (r + 1) a_dbl q u b hbox
      let o_N : ℕ := ∑ j, ord (a_dbl j)
      have ho_N_eq : o_N = N * ord b₀ + o' := by
        dsimp [o_N, a_dbl, N, o']
        exact (Aperanton.MellinGap.sum_cons_apply ord (S.doubled b₀ m) a').trans
          (by rw [H.growth.ord_doubled b₀ m])
      have ho_N_le : o_N ≤ N * (o + 1) := by
        rw [ho_N_eq]; dsimp [o]
        have : o' ≤ N * o' := Nat.le_mul_of_pos_left o' hN1
        have : N * ord b₀ + N * o' ≤ N * (ord b₀ + o' + 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left N (by omega)
        omega
      have hcont_N := (contK_poly_pow_bound β (r + 1) o hK_N1).2 hc1 hg0 hg1 hN1 ho_N_le hNK
      let κ_o : ℕ := β * (o + 1) * (r + 1) + 2
      have hrat_N : (g⁻¹ * (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)) ^ (r + 1) ≤
          ((W ^ (κ_o * (r + 1)) * (g⁻¹) ^ ((1 + κ_o) * (r + 1)))) ^ N := by
        have hexp_le : β * o_N * (r + 1) + 2 ≤ N * κ_o := by
          have h1 : β * o_N * (r + 1) ≤ N * (β * (o + 1) * (r + 1)) := by
            calc β * o_N * (r + 1) ≤ β * (N * (o + 1)) * (r + 1) :=
                  Nat.mul_le_mul_right (r + 1) (Nat.mul_le_mul_left β ho_N_le)
              _ = N * (β * (o + 1) * (r + 1)) := by ring
          have h2 : 2 ≤ N * 2 := by omega
          calc β * o_N * (r + 1) + 2 ≤ N * (β * (o + 1) * (r + 1)) + N * 2 := add_le_add h1 h2
            _ = N * κ_o := by dsimp [κ_o]; ring
        have hWg1 : 1 ≤ W * g⁻¹ := one_le_mul_of_one_le_of_one_le hW hginv1
        have hpow_le : (W * g⁻¹) ^ (β * o_N * (r + 1) + 2) ≤ ((W * g⁻¹) ^ κ_o) ^ N := by
          calc (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)
              ≤ (W * g⁻¹) ^ (N * κ_o) := pow_le_pow_right₀ hWg1 hexp_le
            _ = ((W * g⁻¹) ^ κ_o) ^ N := by rw [mul_comm N κ_o, pow_mul]
        have hg_pow : g⁻¹ ≤ (g⁻¹) ^ N := le_self_pow₀ hginv1 (by omega)
        calc (g⁻¹ * (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)) ^ (r + 1)
            ≤ ((g⁻¹) ^ N * ((W * g⁻¹) ^ κ_o) ^ N) ^ (r + 1) :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul hg_pow hpow_le (by positivity) (by positivity)) (r + 1)
          _ = ((W ^ (κ_o * (r + 1)) * (g⁻¹) ^ ((1 + κ_o) * (r + 1)))) ^ N := by
              rw [← mul_pow, ← pow_mul, mul_comm N (r + 1), pow_mul]
              congr 1
              calc (g⁻¹ * (W * g⁻¹) ^ κ_o) ^ (r + 1)
                  = (W ^ κ_o * (g⁻¹) ^ (1 + κ_o)) ^ (r + 1) := by
                      congr 1; rw [mul_pow, pow_add (g⁻¹) 1 κ_o, pow_one]; ring
                _ = W ^ (κ_o * (r + 1)) * (g⁻¹) ^ ((1 + κ_o) * (r + 1)) := by
                      rw [mul_pow, ← pow_mul, ← pow_mul]
      let E : ℝ := (B + g / 2) * eucl (q 0) + (B + ρ') * Sq
      let B_base : ℝ := Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) * A_cont_fn o *
        c * W ^ (κ_o * (r + 1)) * (g⁻¹) ^ (q_cont_fn o + (1 + κ_o) * (r + 1))
      let B_step : ℝ := nu b₀ * B_base * Real.exp (E / (N : ℝ))
      have hB_step0 : 0 ≤ B_step := by
        have hA := (contK_poly_pow_bound β (r + 1) o hK_N1).1
        have := hnu0 b₀
        dsimp [B_step, B_base, A_cont_fn, D_fn] at hA ⊢
        positivity
      have hfN : ‖S.cwf τ (r + 1) (Fin.cons (S.doubled b₀ m) a') ζ f‖ ≤ A * B_step ^ N := by
        have hnu_cons : ∏ j, nu (a_dbl j) =
            nu (S.doubled b₀ m) * Pν :=
          Aperanton.MellinGap.prod_cons_apply nu (S.doubled b₀ m) a'
        have hνd : nu (S.doubled b₀ m) ≤ nu b₀ ^ N := H.growth.nu_doubled b₀ m
        have hexp_B : Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) ≤
            (Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B))) ^ N :=
          le_self_pow₀ (Real.one_le_exp (by positivity)) (by omega)
        have hexp_split : Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B) + B * ∑ j, eucl (q j)) =
            Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) *
              (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E) := by
          rw [hq_eq, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp [E]; ring
        have hBN_eq : B_step ^ N = nu b₀ ^ N * B_base ^ N * Real.exp E := by
          dsimp [B_step]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          congr 2
          field_simp [hNpos.ne']
        have hBbase_N : (Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B))) ^ N *
            (A_cont_fn o * c * (g⁻¹) ^ q_cont_fn o) ^ N *
            (W ^ (κ_o * (r + 1)) * (g⁻¹) ^ ((1 + κ_o) * (r + 1))) ^ N = B_base ^ N := by
          rw [← mul_pow, ← mul_pow]
          congr 1; dsimp [B_base]; rw [pow_add]; ring
        change ‖S.cwf τ (r + 1) a_dbl ζ (fun j ↦ gw (q j) (u j) (b j))‖ ≤ _
        refine hcr.trans ?_
        change Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B) + B * ∑ j, eucl (q j)) *
          (contK c β (r + 1) o_N * (g⁻¹ * (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)) ^ (r + 1) *
            ∏ j, nu (a_dbl j)) ≤ _
        rw [hexp_split, hnu_cons]
        have h1 : Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) *
            (contK c β (r + 1) o_N * (g⁻¹ * (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)) ^ (r + 1)) ≤
            B_base ^ N := by
          rw [← hBbase_N]
          have hc0 : 0 ≤ c := by linarith
          have hW0 : 0 ≤ W := by linarith
          have hA_nn := (contK_poly_pow_bound β (r + 1) o hK_N1).1
          dsimp [A_cont_fn, D_fn] at hA_nn ⊢
          have hcK_nn := contK_nonneg hc0 β (r + 1) o_N
          have hm1 := mul_le_mul hcont_N hrat_N (by positivity) (by positivity)
          have hm2 := mul_le_mul hexp_B hm1 (mul_nonneg hcK_nn (by positivity)) (by positivity)
          linarith
        have h2 : nu (S.doubled b₀ m) * Pν ≤ nu b₀ ^ N * Pν :=
          mul_le_mul_of_nonneg_right hνd hPν0
        have hBbase_nn : 0 ≤ B_base ^ N := by
          have hA := (contK_poly_pow_bound β (r + 1) o hK_N1).1
          dsimp [B_base, A_cont_fn, D_fn] at hA ⊢; positivity
        calc Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) *
              (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E) *
              (contK c β (r + 1) o_N *
                (g⁻¹ * (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)) ^ (r + 1) *
                (nu (S.doubled b₀ m) * Pν))
            = (Real.exp (((r + 1 : ℕ) : ℝ) * (B ^ 2 / 4 + B)) *
                (contK c β (r + 1) o_N *
                  (g⁻¹ * (W * g⁻¹) ^ (β * o_N * (r + 1) + 2)) ^ (r + 1))) *
              ((nu (S.doubled b₀ m) * Pν) *
                (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E)) := by ring
          _ ≤ B_base ^ N * ((nu b₀ ^ N * Pν) *
              (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E)) := by
              refine mul_le_mul h1
                (mul_le_mul_of_nonneg_right h2 (by positivity))
                (mul_nonneg (mul_nonneg (hnu0 _) hPν0) (by positivity)) hBbase_nn
          _ = 1 * Pν * Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) *
              (nu b₀ ^ N * B_base ^ N * Real.exp E) := by ring
          _ ≤ A_pre * Pν * Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) *
              (nu b₀ ^ N * B_base ^ N * Real.exp E) := by
              have := hnu0 b₀
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hA_pre1 hPν0) (by positivity))
                (by positivity)
          _ = A * B_step ^ N := by rw [hBN_eq]
      -- Apply `le_of_pow_step` to `Fin.cons b₀ a' = a`
      have hcons_a : Fin.cons b₀ a' = a := Fin.cons_self_tail a
      rw [hcons_a] at hone
      have hfin := le_of_pow_step hN1 (norm_nonneg _) hX0 (norm_nonneg _) hA0 hB_step0
        hone hXA hfN
      -- Combine exponents and decay rate
      have hrate_sum : -((g / 2) * eucl (q 0)) - ρ' * Sq + E / (N : ℝ) ≤
          -((g / (4 : ℝ) ^ ((r + 1) + 1)) * (eucl (q 0) + Sq)) := by
        have hE2 : E / (N : ℝ) = (B + g / 2) / (N : ℝ) * eucl (q 0) + (B + ρ') / (N : ℝ) * Sq := by
          dsimp [E]; ring
        have h1 : (B + g / 2) / (N : ℝ) * eucl (q 0) ≤ (g / 4) * eucl (q 0) :=
          mul_le_mul_of_nonneg_right hrate1 hq0_nn
        have h2 : (B + ρ') / (N : ℝ) * Sq ≤ (ρ' / 2) * Sq :=
          mul_le_mul_of_nonneg_right hrate2 hSq0
        have hr_q0 : (g / (4 : ℝ) ^ ((r + 1) + 1)) * eucl (q 0) ≤ (g / 4) * eucl (q 0) := by
          refine mul_le_mul_of_nonneg_right ?_ hq0_nn
          have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ ((r + 1) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact div_le_div₀ hg0.le le_rfl (by norm_num) (by linarith)
        have hr_Sq : (g / (4 : ℝ) ^ ((r + 1) + 1)) * Sq ≤ (ρ' / 2) * Sq := by
          refine mul_le_mul_of_nonneg_right ?_ hSq0
          dsimp [ρ']
          rw [pow_succ (4 : ℝ) (r + 1)]
          have : g / ((4 : ℝ) ^ (r + 1) * 4) ≤ (g / (4 : ℝ) ^ (r + 1)) / 2 := by
            rw [div_div]
            have hp4 : 0 < (4 : ℝ) ^ (r + 1) := by positivity
            exact div_le_div₀ hg0.le le_rfl (by positivity) (by linarith)
          exact this
        rw [hE2]; linarith
      have hexp_le : Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp (E / (N : ℝ)) ≤
          Real.exp (-((g / (4 : ℝ) ^ ((r + 1) + 1)) * ∑ j, eucl (q j))) := by
        rw [hq_eq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hrate_sum
      have hAB_eq : A * B_step =
          (K_step_raw o * c ^ dc_raw o * W ^ dW_raw o * (g⁻¹) ^ dg_raw o) *
            (∏ j, nu (a j)) *
            (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp (E / (N : ℝ))) := by
        rw [hnu_eq]
        dsimp [A, A_pre, B_step, B_base, K_step_raw, dc_raw, dW_raw, dg_raw, κ_o]
        rw [pow_add c (d_c' o) 1, pow_one,
          pow_add W (d_W' o + 1) ((β * (o + 1) * (r + 1) + 2) * (r + 1)),
          pow_add (g⁻¹) (d_g' o + 2 + q_cont_fn o) ((1 + (β * (o + 1) * (r + 1) + 2)) * (r + 1)),
          pow_add (g⁻¹) (d_g' o + 2) (q_cont_fn o)]
        ring
      have hK_le : K_step_raw o ≤ K_dec o := by
        dsimp [K_dec]
        have := Finset.single_le_sum (f := K_step_raw) (fun i _ ↦ hKraw_nn i)
          (Finset.self_mem_range_succ o)
        linarith
      have hdc_le : dc_raw o ≤ d_c o :=
        Finset.single_le_sum (f := dc_raw) (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ o)
      have hdW_le : dW_raw o ≤ d_W o :=
        Finset.single_le_sum (f := dW_raw) (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ o)
      have hdg_le : dg_raw o ≤ d_g o :=
        Finset.single_le_sum (f := dg_raw) (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ o)
      have hc0 : 0 ≤ c := by linarith
      have hW0 : 0 ≤ W := by linarith
      have hKs0 : 0 ≤ K_step_raw o := hKraw_nn o
      have hKd0 : 0 ≤ K_dec o := hKs0.trans hK_le
      have hcoef_le : K_step_raw o * c ^ dc_raw o * W ^ dW_raw o * (g⁻¹) ^ dg_raw o ≤
          K_dec o * c ^ d_c o * W ^ d_W o * (g⁻¹) ^ d_g o := by
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul hK_le (pow_le_pow_right₀ hc1 hdc_le) (by positivity) (by positivity))
            (pow_le_pow_right₀ hW hdW_le) (by positivity) (by positivity))
          (pow_le_pow_right₀ hginv1 hdg_le) (by positivity) (by positivity)
      rw [ho_eq]
      change ‖S.cwf τ (r + 1) a ζ f‖ ≤ _
      refine hfin.trans ?_
      rw [hAB_eq]
      have hnu_prod_nn : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun _ _ ↦ hnu0 _
      have hcoef_nn : 0 ≤ K_dec o * c ^ d_c o * W ^ d_W o * (g⁻¹) ^ d_g o := by positivity
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hcoef_le hnu_prod_nn)
        hexp_le (by positivity)
        (mul_nonneg hcoef_nn hnu_prod_nn)

/-- Explicit polynomial-in-`ρ⁻¹` bound on the momentum integral `∫ q, exp(-ρ ∑ eucl(q_j))`. -/
private lemma integral_exp_neg_sum_eucl_poly (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ q : Fin r → Fin 3 → ℝ, Real.exp (-(ρ * ∑ j : Fin r, eucl (q j))) ≤
      ((4 * ∫ u : ℝ, Real.exp (-|u|)) ^ (3 * r)) * (ρ⁻¹) ^ (3 * r) := by
  let κ : ℝ := ρ / 4
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hdom : Integrable (fun q : Fin r → Fin 3 → ℝ ↦
      ∏ j : Fin r, ∏ k : Fin 3, Real.exp (-(κ * |q j k|))) :=
    Aperanton.MellinGap.integrable_prod_prod fun _ _ ↦ integrable_exp_neg_mul_abs hκ0
  have hpt : ∀ q : Fin r → Fin 3 → ℝ,
      Real.exp (-(ρ * ∑ j : Fin r, eucl (q j))) ≤
        ∏ j : Fin r, ∏ k : Fin 3, Real.exp (-(κ * |q j k|)) := by
    intro q
    have h1 : ∏ j : Fin r, ∏ k : Fin 3, Real.exp (-(κ * |q j k|)) =
        Real.exp (∑ j : Fin r, ∑ k : Fin 3, -(κ * |q j k|)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun _ _ ↦ (Real.exp_sum _ _).symm
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have h2 : ∀ j : Fin r, ∑ k : Fin 3, κ * |q j k| ≤ ρ * eucl (q j) := by
      intro j
      calc ∑ k : Fin 3, κ * |q j k|
          ≤ ∑ _k : Fin 3, κ * eucl (q j) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (abs_le_eucl (q j) k) hκ0.le
        _ = 3 * (κ * eucl (q j)) := by simp
        _ ≤ ρ * eucl (q j) := by
            dsimp [κ]; nlinarith [eucl_nonneg (q j), hρ]
    simp only [Finset.sum_neg_distrib, Finset.mul_sum]
    exact neg_le_neg (Finset.sum_le_sum fun j _ ↦ h2 j)
  have hint_le : ∫ q : Fin r → Fin 3 → ℝ, Real.exp (-(ρ * ∑ j : Fin r, eucl (q j))) ≤
      ∫ q : Fin r → Fin 3 → ℝ, ∏ j : Fin r, ∏ k : Fin 3, Real.exp (-(κ * |q j k|)) :=
    integral_mono (integrable_exp_neg_sum_eucl hρ) hdom hpt
  have h1D : ∫ t : ℝ, Real.exp (-(κ * |t|)) = (4 * ∫ u : ℝ, Real.exp (-|u|)) * ρ⁻¹ := by
    have heq : (fun t : ℝ ↦ Real.exp (-(κ * |t|))) =
        fun t : ℝ ↦ (fun u : ℝ ↦ Real.exp (-|u|)) (κ * t) := by
      funext t; dsimp only; rw [abs_mul, abs_of_pos hκ0]
    rw [heq, MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-|u|)) κ,
      abs_of_pos (inv_pos.mpr hκ0), smul_eq_mul]
    dsimp [κ]; field_simp [hρ.ne']
  have hprod_j : ∫ q : Fin r → Fin 3 → ℝ, ∏ j : Fin r, ∏ k : Fin 3, Real.exp (-(κ * |q j k|)) =
      ∏ _j : Fin r, ∫ x : Fin 3 → ℝ, ∏ k : Fin 3, Real.exp (-(κ * |x k|)) :=
    integral_fintype_prod_eq_prod
      (fun (_ : Fin r) (x : Fin 3 → ℝ) ↦ ∏ k : Fin 3, Real.exp (-(κ * |x k|)))
  have hprod_k : ∫ x : Fin 3 → ℝ, ∏ k : Fin 3, Real.exp (-(κ * |x k|)) =
      ∏ _k : Fin 3, ∫ t : ℝ, Real.exp (-(κ * |t|)) :=
    integral_fintype_prod_eq_prod
      (fun (_ : Fin 3) (t : ℝ) ↦ Real.exp (-(κ * |t|)))
  rw [hprod_j, hprod_k, h1D, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow] at hint_le
  exact hint_le

/-- **POLYNOMIAL INVERSE-GAP BOUND ON `WordSystem.cwTube` (`TL1` COROLLARY FOR HILBERT KERNEL):** -/
theorem norm_cwTube_poly_le {B : ℝ} (hB : 1 ≤ B) (β r o : ℕ) :
    ∃ (C_tube : ℝ) (d_c d_W d_g : ℕ), 0 ≤ C_tube ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ}
        {V : (Fin 3 → ℝ) → K →L[ℂ] K} {τ : (Fin 3 → ℝ) → ι → ι} {e : ι}
        (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e),
        ConeDecay S.T V →
        ∀ {g W : ℝ}, 0 < g → g ≤ 1 → 1 ≤ W →
        ∀ (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) (w : Fin r → Fin 3 → ℂ),
          ∑ j, ord (a j) = o →
          (∀ j : Fin r, ‖ζ j‖ ≤ W ∧ (ζ j).re ≤ B ∧ eucl (fun k ↦ (w j k).im) + g ≤ (ζ j).re) →
          ‖S.cwTube τ r a ζ w‖ ≤
            C_tube * c ^ d_c * W ^ d_W * (g⁻¹) ^ d_g * ∏ j, nu (a j) := by
  obtain ⟨K_dec, d_c, d_W, d_g, _, hK1, _, _, _, hdec⟩ := cwf_decay_poly hB β r
  let I₁ : ℝ := 4 * ∫ u : ℝ, Real.exp (-|u|)
  have hI₁_nn : 0 ≤ I₁ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  let C_tube : ℝ := WordSystem.tubeC r 3 * K_dec o * (I₁ * (4 : ℝ) ^ (r + 1)) ^ (3 * r)
  have hC_nn : 0 ≤ C_tube := by
    have := hK1 o; have := WordSystem.tubeC_nonneg r 3; dsimp [C_tube]; positivity
  refine ⟨C_tube, d_c o, d_W o, d_g o + 3 * r, hC_nn, ?_⟩
  intro K _ _ _ Gen ι ord nu c V τ e S H hcone g W hg0 hg1 hW a ζ w ho hbox
  let ρ : ℝ := g / (4 : ℝ) ^ (r + 1)
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  let coef : ℝ := K_dec o * c ^ d_c o * W ^ d_W o * (g⁻¹) ^ d_g o * ∏ j, nu (a j)
  have hpt : ∀ q : Fin r → Fin 3 → ℝ,
      ‖S.cwq τ r a ζ w q‖ ≤ coef * Real.exp (-(ρ * ∑ j, eucl (q j))) := by
    intro q
    have hd := hdec S H hcone hg0 hg1 hW a ζ q (fun j k ↦ (w j k).re) (fun j k ↦ (w j k).im) hbox
    rw [ho] at hd
    exact (congrArg norm (S.cwq_eq τ r a ζ w q)).trans_le hd
  have hint : ‖∫ q : Fin r → Fin 3 → ℝ, S.cwq τ r a ζ w q‖ ≤
      coef * ∫ q : Fin r → Fin 3 → ℝ, Real.exp (-(ρ * ∑ j, eucl (q j))) := by
    calc ‖∫ q : Fin r → Fin 3 → ℝ, S.cwq τ r a ζ w q‖
        ≤ ∫ q : Fin r → Fin 3 → ℝ, coef * Real.exp (-(ρ * ∑ j, eucl (q j))) :=
          norm_integral_le_of_norm_le ((integrable_exp_neg_sum_eucl hρ0).const_mul coef)
            (Eventually.of_forall hpt)
      _ = coef * ∫ q : Fin r → Fin 3 → ℝ, Real.exp (-(ρ * ∑ j, eucl (q j))) :=
          integral_const_mul _ _
  have hI_bd : ∫ q : Fin r → Fin 3 → ℝ, Real.exp (-(ρ * ∑ j, eucl (q j))) ≤
      I₁ ^ (3 * r) * ρ⁻¹ ^ (3 * r) :=
    integral_exp_neg_sum_eucl_poly r hρ0
  have hρ_inv : ρ⁻¹ = (4 : ℝ) ^ (r + 1) * g⁻¹ := by
    dsimp [ρ]; field_simp [hg0.ne']
  have hI_bd' : ∫ q : Fin r → Fin 3 → ℝ, Real.exp (-(ρ * ∑ j, eucl (q j))) ≤
      (I₁ ^ (3 * r) * ((4 : ℝ) ^ (r + 1)) ^ (3 * r)) * (g⁻¹) ^ (3 * r) := by
    refine hI_bd.trans (le_of_eq ?_)
    rw [hρ_inv, mul_pow ((4 : ℝ) ^ (r + 1)) (g⁻¹) (3 * r), ← mul_assoc]
  have hcoef_nn : 0 ≤ coef := by
    have := hK1 o; have hc1 := H.growth.one_le; have hnu0 := H.growth.nu_nonneg
    have : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun _ _ ↦ hnu0 _
    have hc0 : 0 ≤ c := by linarith
    have hW0 : 0 ≤ W := by linarith
    dsimp [coef]; positivity
  unfold WordSystem.cwTube
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (WordSystem.tubeC_nonneg r 3)]
  calc WordSystem.tubeC r 3 * ‖∫ q : Fin r → Fin 3 → ℝ, S.cwq τ r a ζ w q‖
      ≤ WordSystem.tubeC r 3 * (coef * ((I₁ ^ (3 * r) * ((4 : ℝ) ^ (r + 1)) ^ (3 * r)) * (g⁻¹) ^ (3 * r))) :=
        mul_le_mul_of_nonneg_left
          (hint.trans (mul_le_mul_of_nonneg_left hI_bd' hcoef_nn))
          (WordSystem.tubeC_nonneg r 3)
    _ = C_tube * c ^ d_c o * W ^ d_W o * (g⁻¹) ^ (d_g o + 3 * r) * ∏ j, nu (a j) := by
        dsimp [C_tube, coef]
        rw [mul_pow I₁ ((4 : ℝ) ^ (r + 1)) (3 * r), pow_add (g⁻¹) (d_g o) (3 * r)]
        ring

/-- **TL1 (`tubeKernel_hasBoundedImTubePolyBound` — UNCONDITIONAL POLYNOMIAL TEMPEREDNESS OF `tubeKernel`):**
    For EVERY family `S` satisfying `1 ≤ C₀`, `OffDiagLimitLaws C₀ S`, `O(4)` invariance `ho4`,
    and reality `hreal`, and EVERY `m : ℕ`, `tubeKernel hC₀ hlaws ho4 hreal m` satisfies
    `HasBoundedImTubePolyBound m` unconditionally. -/
theorem tubeKernel_hasBoundedImTubePolyBound
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (m : ℕ) :
    HasBoundedImTubePolyBound m (tubeKernel hC₀ hlaws ho4 hreal m) := by
  intro R hR
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨‖tubeKernel hC₀ hlaws ho4 hreal 0 0‖, 0, 0, norm_nonneg _, fun ζ _ _ ↦ ?_⟩
    have hζ0 : ζ = 0 := Subsingleton.elim ζ 0
    rw [hζ0]; simp
  · haveI : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    let B : ℝ := 3 * R + 1
    have hB : 1 ≤ B := by dsimp [B]; linarith
    obtain ⟨C_tube, d_c, d_W, d_g, hCt_nn, htube_bd⟩ := norm_cwTube_poly_le hB 2 m (m + 1)
    let p_tot : ℕ := 2 * d_c + d_g + 4 * (m + 1)
    let R₁ : ℝ := max 1 R
    have hR₁_1 : 1 ≤ R₁ := le_max_left 1 R
    let C_tot : ℝ := C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1) *
      (2 : ℝ) ^ d_W * ((2 : ℝ) ^ p_tot * R₁ ^ (m * p_tot))
    have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
    refine ⟨C_tot, d_W, p_tot, hCtot_nn, fun ζ hζ hζ_im ↦ ?_⟩
    -- Adaptive gap floor `g_min := min 1 (inf'_j coneGap4D (imVec4 (ζ j)))`
    let g_min : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j))))
    have hg_min_pos : 0 < g_min := by
      dsimp [g_min]; refine lt_min one_pos ?_
      rw [Finset.lt_inf'_iff]; intro j _; exact coneGap4D_pos (hζ j)
    have hg_min_le1 : g_min ≤ 1 := min_le_left _ _
    have hg_min_le_j : ∀ j : Fin m, g_min ≤ coneGap4D (imVec4 (ζ j)) := fun j ↦
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    let g : ℝ := g_min / 2
    let s₀ : ℝ := g_min / 4
    let μ : ℝ := s₀ / 2
    have hg0 : 0 < g := half_pos hg_min_pos
    have hg1 : g ≤ 1 := by dsimp [g]; linarith
    have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
    have hμ : 0 < μ := by dsimp [μ]; positivity
    -- Total real+imag norm ceiling `W := 2 * (1 + sup'_j ‖ζ j‖)`
    let W_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ‖ζ j‖)
    let W : ℝ := 2 * (1 + W_sup)
    have hW_sup_nn : 0 ≤ W_sup :=
      (norm_nonneg (ζ ⟨0, hm_pos⟩)).trans (Finset.le_sup' (fun j : Fin m ↦ ‖ζ j‖) (Finset.mem_univ _))
    have hW1 : 1 ≤ W := by dsimp [W]; linarith
    -- Express `tubeKernel` via `Ts0` at `s₀ = g_min / 4`
    have hz_s₀ : ∀ j : Fin m, eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (ζ j 0).im := by
      intro j
      have hgap : coneGap4D (imVec4 (ζ j)) = (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
        unfold coneGap4D eucl imVec4
        rw [Fin.sum_univ_three]
        rfl
      have hgj := hg_min_le_j j
      dsimp [s₀]; linarith
    rw [tubeKernel_eq_Ts0 hC₀ hlaws ho4 hreal hs₀ m hz_s₀]
    let p_pt : TP m := shiftGap s₀ (tubeCoord m ζ)
    have hp_mem : p_pt ∈ tubeSet m 3 := by
      intro j
      show eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) < (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re
      rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
      linarith [hz_s₀ j]
    have htend := (Ts0_tendsto hC₀ hlaws ho4 hreal hs₀ m hp_mem).norm
    -- Verify separated box conditions for `p_pt` with `(W, B, g)`
    have hbox_p : ∀ j : Fin m, ‖p_pt.1 j‖ ≤ W ∧ (p_pt.1 j).re ≤ B ∧
        eucl (fun k : Fin 3 ↦ (p_pt.2 j k).im) + g ≤ (p_pt.1 j).re := by
      intro j
      have hj_sup : ‖ζ j‖ ≤ W_sup :=
        Finset.le_sup' (fun l : Fin m ↦ ‖ζ l‖) (Finset.mem_univ j)
      refine ⟨?_, ?_, ?_⟩
      · show ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ ‖ζ j 0‖ + 2 * s₀ := by
          calc ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖
              ≤ ‖-Complex.I * ζ j 0‖ + ‖((2 * s₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = ‖ζ j 0‖ + 2 * s₀ := by
                rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h2 : ‖ζ j 0‖ ≤ W_sup := (norm_le_pi_norm (ζ j) 0).trans hj_sup
        have hs₀_le : 2 * s₀ ≤ 1 / 2 := by dsimp [s₀]; linarith [hg_min_le1]
        dsimp [W]; linarith
      · show (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re ≤ B
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have him0 : (ζ j 0).im ≤ ‖imVec4 (ζ j)‖ :=
          (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ j)) 0)
        have hs₀_nn : 0 ≤ 2 * s₀ := by positivity
        dsimp [B]; linarith [hζ_im j]
      · show eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + g ≤
          (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgap : coneGap4D (imVec4 (ζ j)) = (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgj := hg_min_le_j j
        dsimp [g, s₀]; linarith
    -- Uniform bound on `‖Gn ... n p_pt‖` for every `n : ℕ`
    let B_Gn : ℝ := C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1) *
      W ^ d_W * (g⁻¹) ^ p_tot
    have hGn_le : ∀ n : ℕ, ‖Gn (hlaws.osHyp hC₀) hs₀ m n p_pt‖ ≤ B_Gn := by
      intro n
      let Λ_n : LetterM μ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
      have hH := wordSys_tubeHyp hC₀ hlaws hμ
      have hcone := datum_coneDecay (hlaws.osHyp hC₀) ho4
      have ho_len : ∑ _j : Fin (m + 1), ([Λ_n] : List (LetterM μ)).length = m + 1 := by simp
      have hcw := htube_bd (wordSys (hlaws.osHyp hC₀) μ) hH hcone hg0 hg1 hW1
        (fun _ ↦ [Λ_n]) p_pt.1 p_pt.2 ho_len hbox_p
      have hnu_eq : ∏ _j : Fin (m + 1), nuL (growA C₀ μ) (lettersOf ([Λ_n] : List (LetterM μ))) =
          growA C₀ μ ^ (m + 1) := by
        have hl1 : l1n Λ_n.1.g = 1 := l1n_bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
        have e : nuL (growA C₀ μ) (lettersOf ([Λ_n] : List (LetterM μ))) = growA C₀ μ := by
          show nuL (growA C₀ μ) [Λ_n.1] = growA C₀ μ
          rw [nuL_cons, nuL_nil, hl1, mul_one, mul_one]
        rw [Finset.prod_const, e, Finset.card_univ, Fintype.card_fin]
      rw [hnu_eq] at hcw
      have hginv1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
      have h2μ : (2 * μ)⁻¹ = 2 * g⁻¹ := by
        dsimp [μ, s₀, g]; field_simp [hg_min_pos.ne']; ring
      have hgrowC : growC μ ≤ 25 * (g⁻¹) ^ 2 := by
        unfold growC; rw [h2μ]
        have : 1 + 2 * g⁻¹ ≤ 5 * g⁻¹ := by linarith
        calc (1 + 2 * g⁻¹) ^ 2 ≤ (5 * g⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = 25 * (g⁻¹) ^ 2 := by ring
      have hgrowA : growA C₀ μ ≤ (4 * C₀ * 625) * (g⁻¹) ^ 4 := by
        unfold growA; rw [h2μ]
        have : 1 + 2 * g⁻¹ ≤ 5 * g⁻¹ := by linarith
        calc 4 * C₀ * (1 + 2 * g⁻¹) ^ 4
            ≤ 4 * C₀ * (5 * g⁻¹) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 4) (by positivity)
          _ = (4 * C₀ * 625) * (g⁻¹) ^ 4 := by ring
      have hc_pow : (growC μ) ^ d_c ≤ (25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c) := by
        calc (growC μ) ^ d_c ≤ (25 * (g⁻¹) ^ 2) ^ d_c :=
              pow_le_pow_left₀ (by unfold growC; positivity) hgrowC d_c
          _ = (25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c) := by rw [mul_pow, ← pow_mul]
      have hA_pow : (growA C₀ μ) ^ (m + 1) ≤
          (4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1)) := by
        calc (growA C₀ μ) ^ (m + 1) ≤ ((4 * C₀ * 625) * (g⁻¹) ^ 4) ^ (m + 1) :=
              pow_le_pow_left₀ (by unfold growA; positivity) hgrowA (m + 1)
          _ = (4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1)) := by rw [mul_pow, ← pow_mul]
      have hnorm_G : ‖Gn (hlaws.osHyp hC₀) hs₀ m n p_pt‖ ≤
          ‖(wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ_n]) p_pt.1 p_pt.2‖ := by
        change ‖inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))) _‖ ≤ _
        have h := norm_inner_le_norm (𝕜 := ℂ) (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))
          ((wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ_n]) p_pt.1 p_pt.2)
        rwa [norm_osVacuumC, one_mul] at h
      refine hnorm_G.trans (hcw.trans ?_)
      calc C_tube * growC μ ^ d_c * W ^ d_W * (g⁻¹) ^ d_g * growA C₀ μ ^ (m + 1)
          ≤ C_tube * ((25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c)) * W ^ d_W * (g⁻¹) ^ d_g *
              ((4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1))) := by
            refine mul_le_mul ?_ hA_pow (by unfold growA; positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc_pow hCt_nn) (by positivity)) (by positivity)
        _ = B_Gn := by
            dsimp [B_Gn, p_tot]
            rw [pow_add (g⁻¹) (2 * d_c + d_g) (4 * (m + 1)), pow_add (g⁻¹) (2 * d_c) d_g]
            ring
    have hTs0_le : ‖Ts0 hC₀ hlaws ho4 hreal hs₀ m p_pt‖ ≤ B_Gn :=
      le_of_tendsto htend (Eventually.of_forall hGn_le)
    -- Bound `W ^ d_W` by `(2 : ℝ) ^ d_W * ∏ j, (1 + ‖ζ j‖) ^ d_W`
    have hW_prod : W ^ d_W ≤ (2 : ℝ) ^ d_W * ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W := by
      obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin m ↦ ‖ζ j‖)
      have h1 : 1 + W_sup = 1 + ‖ζ j_max‖ := by dsimp [W_sup]; rw [hj_max]
      have hle_prod : 1 + ‖ζ j_max‖ ≤ ∏ j : Fin m, (1 + ‖ζ j‖) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ 1 + ‖ζ j‖) (Finset.mem_univ j_max)]
        exact le_mul_of_one_le_right (by positivity)
          (finset_one_le_prod fun j _ ↦ by linarith [norm_nonneg (ζ j)])
      calc W ^ d_W = (2 : ℝ) ^ d_W * (1 + W_sup) ^ d_W := by dsimp [W]; rw [mul_pow]
        _ = (2 : ℝ) ^ d_W * (1 + ‖ζ j_max‖) ^ d_W := by rw [h1]
        _ ≤ (2 : ℝ) ^ d_W * (∏ j : Fin m, (1 + ‖ζ j‖)) ^ d_W :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_prod d_W) (by positivity)
        _ = (2 : ℝ) ^ d_W * ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W := by rw [← Finset.prod_pow]
    -- Bound `(g⁻¹) ^ p_tot` by `(2 : ℝ) ^ p_tot * R₁ ^ (m * p_tot) * ∏ j, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))`
    have hg_prod : (g⁻¹) ^ p_tot ≤
        ((2 : ℝ) ^ p_tot * R₁ ^ (m * p_tot)) *
          ∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) := by
      have hgap_le_R₁ : ∀ j : Fin m, 1 ≤ R₁ * (coneGap4D (imVec4 (ζ j)))⁻¹ := by
        intro j
        have hpos := coneGap4D_pos (hζ j)
        have hle_R : coneGap4D (imVec4 (ζ j)) ≤ R₁ := by
          have h0 : coneGap4D (imVec4 (ζ j)) ≤ (imVec4 (ζ j)) 0 := by
            unfold coneGap4D; linarith [Real.sqrt_nonneg
              (((imVec4 (ζ j)) 1) ^ 2 + ((imVec4 (ζ j)) 2) ^ 2 + ((imVec4 (ζ j)) 3) ^ 2)]
          have h1 : (imVec4 (ζ j)) 0 ≤ ‖imVec4 (ζ j)‖ :=
            (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ j)) 0)
          exact (h0.trans (h1.trans (hζ_im j))).trans (le_max_right 1 R)
        rwa [← div_eq_mul_inv, one_le_div hpos]
      have hgmin_inv : g_min⁻¹ ≤ R₁ ^ m * ∏ j : Fin m, (coneGap4D (imVec4 (ζ j)))⁻¹ := by
        by_cases h1 : 1 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
        · have hg1' : g_min = 1 := min_eq_left h1
          have hR_prod : R₁ ^ m * ∏ j : Fin m, (coneGap4D (imVec4 (ζ j)))⁻¹ =
              ∏ j : Fin m, (R₁ * (coneGap4D (imVec4 (ζ j)))⁻¹) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hg1', inv_one, hR_prod]
          exact finset_one_le_prod fun j _ ↦ hgap_le_R₁ j
        · replace h1 : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j))) < 1 :=
            not_le.mp h1
          have hg_eq : g_min = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j))) :=
            min_eq_right h1.le
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
          rw [hg_eq, hj₀]
          have hpos₀ := coneGap4D_pos (hζ j₀)
          have herase : 1 ≤ ∏ j ∈ Finset.univ.erase j₀, (R₁ * (coneGap4D (imVec4 (ζ j)))⁻¹) :=
            finset_one_le_prod fun j _ ↦ hgap_le_R₁ j
          calc (coneGap4D (imVec4 (ζ j₀)))⁻¹
              ≤ (coneGap4D (imVec4 (ζ j₀)))⁻¹ *
                  ∏ j ∈ Finset.univ.erase j₀, (R₁ * (coneGap4D (imVec4 (ζ j)))⁻¹) :=
                le_mul_of_one_le_right (inv_nonneg.mpr hpos₀.le) herase
            _ = R₁ ^ (Finset.univ.erase j₀).card *
                  ((coneGap4D (imVec4 (ζ j₀)))⁻¹ *
                    ∏ j ∈ Finset.univ.erase j₀, (coneGap4D (imVec4 (ζ j)))⁻¹) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
            _ ≤ R₁ ^ m * ∏ j : Fin m, (coneGap4D (imVec4 (ζ j)))⁻¹ := by
                rw [Finset.mul_prod_erase Finset.univ
                  (fun j : Fin m ↦ (coneGap4D (imVec4 (ζ j)))⁻¹) (Finset.mem_univ j₀)]
                have hcard : (Finset.univ.erase j₀).card ≤ m := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
                  omega
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR₁_1 hcard)
                  (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (coneGap4D_pos (hζ j)).le)
      have hginv_eq : g⁻¹ = 2 * g_min⁻¹ := by dsimp [g]; ring
      have hzpow_eq : (∏ j : Fin m, (coneGap4D (imVec4 (ζ j)))⁻¹) ^ p_tot =
          ∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hginv_eq, mul_pow, ← hzpow_eq]
      calc (2 : ℝ) ^ p_tot * (g_min⁻¹) ^ p_tot
          ≤ (2 : ℝ) ^ p_tot * (R₁ ^ m * ∏ j : Fin m, (coneGap4D (imVec4 (ζ j)))⁻¹) ^ p_tot :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (inv_nonneg.mpr hg_min_pos.le) hgmin_inv p_tot) (by positivity)
        _ = ((2 : ℝ) ^ p_tot * R₁ ^ (m * p_tot)) *
              (∏ j : Fin m, (coneGap4D (imVec4 (ζ j)))⁻¹) ^ p_tot := by
            rw [mul_pow, ← pow_mul]; ring
    refine hTs0_le.trans ?_
    calc B_Gn
        = C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * 625) ^ (m + 1) * W ^ d_W * (g⁻¹) ^ p_tot := rfl
      _ ≤ C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * 625) ^ (m + 1) *
            ((2 : ℝ) ^ d_W * ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W) *
            (((2 : ℝ) ^ p_tot * R₁ ^ (m * p_tot)) *
              ∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
          have hm1 := mul_le_mul hW_prod hg_prod (by positivity) (by positivity)
          have hpre_nn : 0 ≤ C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * 625) ^ (m + 1) := by positivity
          linarith [mul_le_mul_of_nonneg_left hm1 hpre_nn]
      _ = C_tot * (∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
          dsimp [C_tot]; ring

/-! ## Section 2. Vladimirov Tempered Boundary Distributions & 2-Parameter Ray Convergence from `HasBoundedImTubePolyBound` (`TL2`) -/

/-- Canonical future-timelike unit direction `e_0 = ![1, 0, 0, 0] ∈ ForwardCone4D`. -/
def timeAxisEta : Spacetime4 := ![1, 0, 0, 0]

lemma timeAxisEta_mem_forwardCone4D : timeAxisEta ∈ ForwardCone4D :=
  ⟨by simp [timeAxisEta], by simp [timeAxisEta, minkowskiSq4]⟩

lemma coneGap4D_timeAxisEta : coneGap4D timeAxisEta = 1 := by
  simp [coneGap4D, timeAxisEta]

lemma norm_timeAxisEta : ‖timeAxisEta‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro μ; fin_cases μ <;> simp [timeAxisEta]
  · simpa [timeAxisEta] using norm_le_pi_norm timeAxisEta 0

private lemma pow_zpow_neg_cancel {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    s ^ k * s ^ (-(k : ℤ)) = 1 := by
  rw [← zpow_natCast s k, ← zpow_add₀ hs, add_neg_cancel, zpow_zero]

private lemma continuous_sup_schwartz_seminorm {n : ℕ} (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty, Seminorm.coe_bot]; exact continuous_const
  | @insert a s _ ih =>
    have heq : ⇑((insert a s).sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) =
        fun F ↦ max (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ a F)
          (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F) := by
      funext F; simp [Finset.sup_insert]
    rw [heq]
    exact ((schwartz_withSeminorms ℂ (SpacetimeN n) ℂ).continuous_seminorm a).max ih

private lemma integrable_one_add_norm_spN (n : ℕ) :
    Integrable (fun x : SpacetimeN n ↦ (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)))
      (volume : Measure (SpacetimeN n)) := by
  refine integrable_one_add_norm ?_
  have hfr : Module.finrank ℝ (SpacetimeN n) = 4 * n := by
    simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]; ring
  rw [hfr]; push_cast; linarith

private lemma schwartz_one_add_pow_mul_le {n : ℕ} (k : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    (1 + ‖x‖) ^ k * ‖F x‖ ≤
      (2 : ℝ) ^ k * (Finset.Iic ((k, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl F x
  rwa [norm_iteratedFDeriv_zero] at h

private lemma aestronglyMeasurable_of_deriv_at {n : ℕ} {f : ℝ → SpacetimeN n → ℂ}
    {f' : SpacetimeN n → ℂ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hcont : ∀ t, |t - t₀| < δ → Continuous (f t))
    (hd : ∀ x, HasDerivAt (fun t ↦ f t x) (f' x) t₀) :
    AEStronglyMeasurable f' (volume : Measure (SpacetimeN n)) := by
  let seq : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
  have hseq_pos : ∀ k, 0 < seq k := fun k ↦ div_pos hδ (by positivity)
  have hseq_lt : ∀ k, seq k < δ := fun k ↦ by
    dsimp [seq]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x ↦ ((seq k : ℝ) : ℂ)⁻¹ * (f (t₀ + seq k) x - f t₀ x))
      (volume : Measure (SpacetimeN n)) := fun k ↦ by
    have hc1 : Continuous (f (t₀ + seq k)) := hcont (t₀ + seq k) (by
      rw [add_sub_cancel_left, abs_of_pos (hseq_pos k)]; exact hseq_lt k)
    have hc0 : Continuous (f t₀) := hcont t₀ (by simpa using hδ)
    exact (continuous_const.mul (hc1.sub hc0)).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall fun x ↦ ?_)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd x)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hseq_tend.const_add t₀)
      (Eventually.of_forall fun k ↦ Set.mem_compl_singleton_iff.mpr (by linarith [hseq_pos k])))
  refine hslope.congr fun k ↦ ?_
  dsimp [slope, Function.comp_apply, Complex.real_smul, vsub_eq_sub]
  rw [add_sub_cancel_left, Complex.ofReal_inv]

/-- Abstract 1D ODE Taylor expansion around `t = 1` for any ladder `f : ℕ → ℝ → ℂ` satisfying
    `d/dt f r t = -i * f (r + 1) t` on `(0, 3/2)`. -/
private lemma ode_taylor_at_one (f : ℕ → ℝ → ℂ)
    (hf_deriv : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 3 / 2 →
      HasDerivAt (f r) (-Complex.I * f (r + 1) t) t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (K : ℕ) :
    f 0 ε =
      (∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r * f r 1) +
      (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
        ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K * f (K + 1) s := by
  have hf_cont : ∀ r : ℕ, ContinuousOn (f r) (Set.Icc ε 1) := by
    intro r t ht
    exact (hf_deriv r (lt_of_lt_of_le hε0 ht.1) (by linarith [ht.2])).continuousAt.continuousWithinAt
  induction K with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, pow_one, zero_add]
    have hd : ∀ s ∈ Set.uIcc ε 1, HasDerivAt (f 0) (-Complex.I * f 1 s) s := by
      intro s hs; rw [Set.uIcc_of_le hε1] at hs
      exact hf_deriv 0 (lt_of_lt_of_le hε0 hs.1) (by linarith [hs.2])
    have hint : IntervalIntegrable (fun s ↦ -Complex.I * f 1 s) volume ε 1 :=
      (continuousOn_const.mul (hf_cont 1)).intervalIntegrable_of_Icc hε1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    have hpull : (∫ s in ε..1, -Complex.I * f 1 s) = -Complex.I * ∫ s in ε..1, f 1 s :=
      intervalIntegral.integral_const_mul (-Complex.I) _
    rw [hpull] at hftc
    linear_combination hftc
  | succ K ih =>
    let Φ : ℝ → ℂ := fun s ↦
      (((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * f (K + 1) s
    let Φ' : ℝ → ℂ := fun s ↦
      ((s - ε : ℝ) : ℂ) ^ K * f (K + 1) s +
        (((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * (-Complex.I * f (K + 2) s)
    have hK1_ne : ((K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    have hdΦ : ∀ s ∈ Set.uIcc ε 1, HasDerivAt Φ (Φ' s) s := by
      intro s hs; rw [Set.uIcc_of_le hε1] at hs
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ)) 1 s := by
        simpa [Function.comp_def] using (Complex.ofRealCLM.hasDerivAt (x := s - ε)).scomp s
          ((hasDerivAt_id' s).sub_const ε)
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ))
          (((s - ε : ℝ) : ℂ) ^ K) s := by
        have hp := (h1.pow (K + 1)).div_const ((K + 1 : ℕ) : ℂ)
        have hsimp : (((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K * 1) / ((K + 1 : ℕ) : ℂ) =
            ((s - ε : ℝ) : ℂ) ^ K := by field_simp [hK1_ne]
        rwa [Nat.add_sub_cancel, hsimp] at hp
      exact h2.mul (hf_deriv (K + 1) (lt_of_lt_of_le hε0 hs.1) (by linarith [hs.2]))
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K * f (K + 1) s) volume ε 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul (hf_cont (K + 1))).intervalIntegrable_of_Icc hε1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦
        (((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * (-Complex.I * f (K + 2) s)) volume ε 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_const.mul (hf_cont (K + 2)))).intervalIntegrable_of_Icc hε1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdΦ (hint1.add hint2)
    dsimp only [Φ'] at hftc
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hΦε : Φ ε = 0 := by simp [Φ, zero_pow (Nat.succ_ne_zero K)]
    rw [hΦε, sub_zero] at hftc
    have hpull2 : (∫ s in ε..1, (((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * (-Complex.I * f (K + 2) s)) =
        (-Complex.I / ((K + 1 : ℕ) : ℂ)) * ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) * f (K + 2) s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
    rw [hpull2] at hftc
    have hfac_succ : (Nat.factorial (K + 1) : ℂ) = ((K + 1 : ℕ) : ℂ) * (Nat.factorial K : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hfac_ne : (Nat.factorial K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos K).ne'
    dsimp only [Φ] at hftc
    have hrem : (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
        (∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K * f (K + 1) s) =
        (Complex.I ^ (K + 1) / (Nat.factorial (K + 1) : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ (K + 1) * f (K + 1) 1 +
        (Complex.I ^ (K + 2) / (Nat.factorial (K + 1) : ℂ)) *
          (∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) * f (K + 2) s) := by
      have hsub_int : (∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K * f (K + 1) s) =
          (((1 - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * f (K + 1) 1 -
          (-Complex.I / ((K + 1 : ℕ) : ℂ)) * ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) * f (K + 2) s :=
        eq_sub_of_add_eq hftc
      rw [hsub_int, hfac_succ, pow_succ Complex.I (K + 1)]
      field_simp [hK1_ne, hfac_ne]
      ring
    rw [ih, hrem]
    conv_rhs => rw [Finset.sum_range_succ]
    ring

/-- General multi-slot complex tube configuration `(x_{j+1} - x_j) + i Y_j` (`Y : Fin m → Spacetime4`). -/
def genTubeDiff (m : ℕ) (Y : Fin m → Spacetime4) (x : SpacetimeN (m + 1)) :
    Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * (Y j μ : ℂ)

/-- General multi-slot Schwartz pairing `∫ x, F x * T (genTubeDiff m Y x)`. -/
def genTubePairing (m : ℕ) (T : (Fin m → Fin 4 → ℂ) → ℂ) (Y : Fin m → Spacetime4)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) : ℂ :=
  ∫ x : SpacetimeN (m + 1), F x * T (genTubeDiff m Y x)

/-- Cumulative site vector `cumShiftVec m V` whose consecutive differences equal `V j` in every slot `j`. -/
def cumShiftVec (m : ℕ) (V : Fin m → Spacetime4) : SpacetimeN (m + 1) :=
  fun k μ ↦ ∑ j : Fin m, if j.1 < k.1 then V j μ else 0

lemma cumShiftVec_diff (m : ℕ) (V : Fin m → Spacetime4) (x : SpacetimeN (m + 1))
    (s : ℝ) (j : Fin m) (μ : Fin 4) :
    (x + s • cumShiftVec m V) j.succ μ - (x + s • cumShiftVec m V) j.castSucc μ =
      (x j.succ μ - x j.castSucc μ) + s * V j μ := by
  dsimp [cumShiftVec]
  have hsum : (∑ l : Fin m, if l.1 < j.1 + 1 then V l μ else 0) -
      (∑ l : Fin m, if l.1 < j.1 then V l μ else 0) = V j μ := by
    rw [← Finset.sum_sub_distrib]
    trans (∑ l : Fin m, if l = j then V l μ else 0)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlj : l = j
      · subst hlj; simp
      · have hne : l.1 ≠ j.1 := Fin.val_ne_of_ne hlj
        by_cases hlt : l.1 < j.1
        · have h1 : l.1 < j.1 + 1 := by omega
          simp [hlt, h1, hlj]
        · have h1 : ¬ l.1 < j.1 + 1 := by omega
          simp [hlt, h1, hlj]
    · simp
  change (x j.succ μ + s * ∑ l : Fin m, if l.1 < j.1 + 1 then V l μ else 0) -
      (x j.castSucc μ + s * ∑ l : Fin m, if l.1 < j.1 then V l μ else 0) = _
  linear_combination s * hsum

/-- Continuous linear directional derivative along `cumShiftVec m V` on `SchwartzMap (SpacetimeN (m + 1)) ℂ`. -/
def cumDerivCLM (m : ℕ) (V : Fin m → Spacetime4) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
  (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ (cumShiftVec m V)).comp
    (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)

@[simp]
lemma cumDerivCLM_apply (m : ℕ) (V : Fin m → Spacetime4)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) (x : SpacetimeN (m + 1)) :
    cumDerivCLM m V F x = fderiv ℝ F x (cumShiftVec m V) := rfl

lemma cumDerivCLM_smul (m : ℕ) (c : ℝ) (V : Fin m → Spacetime4)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    cumDerivCLM m (fun j ↦ c • V j) F = (c : ℂ) • cumDerivCLM m V F := by
  ext x
  have hvec : cumShiftVec m (fun j ↦ c • V j) = c • cumShiftVec m V := by
    ext k μ; dsimp [cumShiftVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  simp [cumDerivCLM_apply, hvec, map_smul, Complex.real_smul]

lemma genTubeDiff_const_eq (m : ℕ) (η : Spacetime4) (ε : ℝ) (x : SpacetimeN (m + 1)) :
    genTubeDiff m (fun _ ↦ ε • η) x = minkowskiTubeDiff m η ε x := by
  ext j μ; simp [genTubeDiff, minkowskiTubeDiff]

lemma genTubePairing_const_eq (m : ℕ) (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (η : Spacetime4) (ε : ℝ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    genTubePairing m T (fun _ ↦ ε • η) F = tubePairing m T η ε F := by
  unfold genTubePairing tubePairing
  simp_rw [genTubeDiff_const_eq]

private lemma imVec4_genTubeDiff (m : ℕ) (Y : Fin m → Spacetime4) (x : SpacetimeN (m + 1))
    (j : Fin m) :
    imVec4 (genTubeDiff m Y x j) = Y j := by
  ext μ; simp [imVec4, genTubeDiff]

private lemma one_add_norm_genTubeDiff_le {m : ℕ} {Y : Fin m → Spacetime4} {R : ℝ}
    (hR : 0 ≤ R) (hY : ∀ j : Fin m, ‖Y j‖ ≤ R) (x : SpacetimeN (m + 1)) (j : Fin m) :
    1 + ‖genTubeDiff m Y x j‖ ≤ (2 + R) * (1 + ‖x‖) := by
  have hle : ‖genTubeDiff m Y x j‖ ≤ 2 * ‖x‖ + R := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ
    dsimp [genTubeDiff]
    have hx1 : |x j.succ μ| ≤ ‖x‖ := (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
    have hx2 : |x j.castSucc μ| ≤ ‖x‖ := (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
    have hYμ : |Y j μ| ≤ R := (norm_le_pi_norm (Y j) μ).trans (hY j)
    calc ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * (Y j μ : ℂ)‖
        ≤ ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ + ‖Complex.I * (Y j μ : ℂ)‖ := norm_add_le _ _
      _ = |x j.succ μ - x j.castSucc μ| + |Y j μ| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * ‖x‖ + R := by linarith [abs_sub (x j.succ μ) (x j.castSucc μ)]
  nlinarith [norm_nonneg x]

/-- Integrability and explicit Schwartz seminorm bound for `genTubePairing m T Y F` whenever
    `∀ j, Y j ∈ ForwardCone4D ∧ ‖Y j‖ ≤ R`. -/
private lemma integrable_and_norm_genTubePairing_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {Y : Fin m → Spacetime4} (hY_cone : ∀ j : Fin m, Y j ∈ ForwardCone4D)
    (hY_norm : ∀ j : Fin m, ‖Y j‖ ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    let deg : ℕ := 4 * (m + 1) + 1
    let N_sem : ℕ := deg + m * M
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    Integrable (fun x : SpacetimeN (m + 1) ↦ F x * T (genTubeDiff m Y x)) volume ∧
      ‖genTubePairing m T Y F‖ ≤
        (C * (2 + R) ^ (m * M) * (2 : ℝ) ^ N_sem * I_deg) *
          (∏ j : Fin m, (coneGap4D (Y j)) ^ (-(p : ℤ))) *
          (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
  intro deg N_sem I_deg
  let P_gap : ℝ := ∏ j : Fin m, (coneGap4D (Y j)) ^ (-(p : ℤ))
  have hP_nn : 0 ≤ P_gap := Finset.prod_nonneg fun j _ ↦ by
    have := coneGap4D_pos (hY_cone j); positivity
  let S_F : ℝ := (2 : ℝ) ^ N_sem * (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let A : ℝ := C * (2 + R) ^ (m * M) * P_gap
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hpt : ∀ x : SpacetimeN (m + 1),
      ‖F x * T (genTubeDiff m Y x)‖ ≤ (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
    intro x
    have hmem : genTubeDiff m Y x ∈ ForwardTubeSet m := fun j ↦ by
      rw [imVec4_genTubeDiff]; exact hY_cone j
    have him_le : ∀ j : Fin m, ‖imVec4 (genTubeDiff m Y x j)‖ ≤ R := fun j ↦ by
      rw [imVec4_genTubeDiff]; exact hY_norm j
    have h0 := hB _ hmem him_le
    simp_rw [imVec4_genTubeDiff] at h0
    have hpn : (∏ j : Fin m, (1 + ‖genTubeDiff m Y x j‖) ^ M) ≤
        (2 + R) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
      calc (∏ j : Fin m, (1 + ‖genTubeDiff m Y x j‖) ^ M)
          ≤ ∏ _j : Fin m, ((2 + R) * (1 + ‖x‖)) ^ M :=
            finset_prod_le_prod_nn (fun _ _ ↦ by positivity) fun j _ ↦
              pow_le_pow_left₀ (by positivity) (one_add_norm_genTubeDiff_le hR.le hY_norm x j) M
        _ = (2 + R) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m, mul_pow]
    have hT_le : ‖T (genTubeDiff m Y x)‖ ≤ A * (1 + ‖x‖) ^ (m * M) := by
      calc ‖T (genTubeDiff m Y x)‖
          ≤ C * ((2 + R) ^ (m * M) * (1 + ‖x‖) ^ (m * M)) * P_gap :=
            h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn hC) hP_nn)
        _ = A * (1 + ‖x‖) ^ (m * M) := by dsimp [A]; ring
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hSF := schwartz_one_add_pow_mul_le N_sem F x
    have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
      have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
        have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
            (1 + ‖x‖) ^ N_sem * ‖F x‖ := by dsimp [N_sem]; rw [pow_add]; ring
        rw [heq]; exact hSF
      rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
      linarith
    rw [norm_mul]
    calc ‖F x‖ * ‖T (genTubeDiff m Y x)‖
        ≤ ‖F x‖ * (A * (1 + ‖x‖) ^ (m * M)) := mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
      _ = A * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
      _ ≤ A * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hA_nn
      _ = (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
  have hcont : Continuous (fun x : SpacetimeN (m + 1) ↦ F x * T (genTubeDiff m Y x)) := by
    have hmap : Continuous (genTubeDiff m Y) := by
      refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; unfold genTubeDiff; fun_prop
    exact F.continuous.mul (hT_cont.comp_continuous hmap fun x j ↦ by
      rw [imVec4_genTubeDiff]; exact hY_cone j)
  have hdom : Integrable (fun x : SpacetimeN (m + 1) ↦ (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))) volume :=
    (integrable_one_add_norm_spN (m + 1)).const_mul _
  refine ⟨hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt), ?_⟩
  calc ‖genTubePairing m T Y F‖
      ≤ ∫ x : SpacetimeN (m + 1), ‖F x * T (genTubeDiff m Y x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN (m + 1), (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
          (Eventually.of_forall hpt)
    _ = (A * S_F) * I_deg := integral_const_mul _ _
    _ = (C * (2 + R) ^ (m * M) * (2 : ℝ) ^ N_sem * I_deg) * P_gap *
          (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
        dsimp [A, S_F]; ring

/-- **MASTER MULTI-SLOT DIRECTIONAL DERIVATIVE THEOREM (`TL2` UNIFIED ODE ENGINE):**
    For ANY `Y : Fin m → Spacetime4` (`∀ j, Y j ∈ ForwardCone4D ∧ ‖Y j‖ + 1 ≤ R`) and ANY
    `V : Fin m → Spacetime4`, `t ↦ genTubePairing m T (fun j ↦ Y j + t • V j) F` has derivative
    `-i * genTubePairing m T Y (cumDerivCLM m V F)` at `t = 0`. -/
private theorem hasDerivAt_genTubePairing {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {Y : Fin m → Spacetime4} (hY_cone : ∀ j : Fin m, Y j ∈ ForwardCone4D)
    (hY_norm : ∀ j : Fin m, ‖Y j‖ + 1 ≤ R)
    (V : Fin m → Spacetime4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun t : ℝ ↦ genTubePairing m T (fun j ↦ Y j + t • V j) F)
      (-Complex.I * genTubePairing m T Y (cumDerivCLM m V F)) 0 := by
  have hT_cont : ContinuousOn T (ForwardTubeSet m) := hT_holo.continuousOn
  have hY_le_R : ∀ j : Fin m, ‖Y j‖ ≤ R := fun j ↦ by linarith [hY_norm j]
  let g_min : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image (fun j : Fin m ↦ coneGap4D (Y j))))
    (Finset.insert_nonempty _ _) id
  have hg_pos : 0 < g_min := by
    dsimp [g_min]; rw [Finset.lt_inf'_iff]; intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact one_pos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact coneGap4D_pos (hY_cone j)
  have hg_le : ∀ j : Fin m, g_min ≤ coneGap4D (Y j) := fun j ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let V_scale : ℝ := 1 + 4 * ∑ j : Fin m, ‖V j‖
  have hVs_pos : 0 < V_scale := by
    have : 0 ≤ ∑ j : Fin m, ‖V j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [V_scale]; positivity
  let ρ : ℝ := g_min / (4 * V_scale)
  have hρ_pos : 0 < ρ := div_pos hg_pos (by positivity)
  have h2ρV_le1 : ∀ j : Fin m, 2 * ρ * ‖V j‖ ≤ 1 := by
    intro j
    have hVj : ‖V j‖ ≤ ∑ l : Fin m, ‖V l‖ :=
      Finset.single_le_sum (fun l _ ↦ norm_nonneg (V l)) (Finset.mem_univ j)
    have h4V : 2 * ‖V j‖ ≤ V_scale := by dsimp [V_scale]; linarith
    have hg1 : g_min ≤ 1 := Finset.inf'_le id (Finset.mem_insert_self 1 _)
    dsimp [ρ]
    calc 2 * (g_min / (4 * V_scale)) * ‖V j‖
        = (g_min * (2 * ‖V j‖)) / (4 * V_scale) := by ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [hg_pos, hVs_pos, norm_nonneg (V j)]
  let slice : SpacetimeN (m + 1) → ℂ → Fin m → Fin 4 → ℂ :=
    fun x w j μ ↦ ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
      Complex.I * (Y j μ : ℂ) + w * (V j μ : ℂ)
  have hgap_im : ∀ (w : ℂ), |w.im| ≤ 2 * ρ → ∀ j : Fin m,
      g_min / 2 ≤ coneGap4D (Y j + w.im • V j) ∧ ‖Y j + w.im • V j‖ ≤ R := by
    intro w hw j
    have hVj : ‖V j‖ ≤ ∑ l : Fin m, ‖V l‖ :=
      Finset.single_le_sum (fun l _ ↦ norm_nonneg (V l)) (Finset.mem_univ j)
    have hnorm : ‖Y j + w.im • V j‖ ≤ R := by
      calc ‖Y j + w.im • V j‖ ≤ ‖Y j‖ + |w.im| * ‖V j‖ := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖Y j‖ + (2 * ρ) * ‖V j‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
        _ ≤ ‖Y j‖ + 1 := add_le_add le_rfl (h2ρV_le1 j)
        _ ≤ R := hY_norm j
    refine ⟨?_, hnorm⟩
    have hv_sp : Real.sqrt ((w.im * V j 1) ^ 2 + (w.im * V j 2) ^ 2 + (w.im * V j 3) ^ 2) ≤
        2 * ‖V j‖ * |w.im| := by
      have hc1 : (V j 1) ^ 2 ≤ ‖V j‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact norm_le_pi_norm (V j) 1)
      have hc2 : (V j 2) ^ 2 ≤ ‖V j‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact norm_le_pi_norm (V j) 2)
      have hc3 : (V j 3) ^ 2 ≤ ‖V j‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact norm_le_pi_norm (V j) 3)
      have hw2 : w.im ^ 2 = |w.im| ^ 2 := (sq_abs w.im).symm
      have hsq : (w.im * V j 1) ^ 2 + (w.im * V j 2) ^ 2 + (w.im * V j 3) ^ 2 ≤
          (2 * ‖V j‖ * |w.im|) ^ 2 := by nlinarith [sq_nonneg ‖V j‖, sq_nonneg |w.im|]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    have htri : Real.sqrt ((Y j 1 + w.im * V j 1) ^ 2 + (Y j 2 + w.im * V j 2) ^ 2 +
          (Y j 3 + w.im * V j 3) ^ 2) ≤
        Real.sqrt ((Y j 1) ^ 2 + (Y j 2) ^ 2 + (Y j 3) ^ 2) +
          Real.sqrt ((w.im * V j 1) ^ 2 + (w.im * V j 2) ^ 2 + (w.im * V j 3) ^ 2) := by
      have h := Aperanton.MellinGap.eucl_le_add (fun k : Fin 3 ↦ Y j k.succ)
        (fun k : Fin 3 ↦ Y j k.succ + w.im * V j k.succ)
      have he_sub : (fun k : Fin 3 ↦ Y j k.succ - (Y j k.succ + w.im * V j k.succ)) =
          fun k : Fin 3 ↦ -(w.im * V j k.succ) := by funext k; ring
      rw [he_sub] at h
      have he_neg : eucl (fun k : Fin 3 ↦ -(w.im * V j k.succ)) =
          eucl (fun k : Fin 3 ↦ w.im * V j k.succ) := by unfold eucl; simp
      rw [he_neg] at h
      have he1 : eucl (fun k : Fin 3 ↦ Y j k.succ + w.im * V j k.succ) =
          Real.sqrt ((Y j 1 + w.im * V j 1) ^ 2 + (Y j 2 + w.im * V j 2) ^ 2 +
            (Y j 3 + w.im * V j 3) ^ 2) := by unfold eucl; rw [Fin.sum_univ_three]; rfl
      have he2 : eucl (fun k : Fin 3 ↦ Y j k.succ) =
          Real.sqrt ((Y j 1) ^ 2 + (Y j 2) ^ 2 + (Y j 3) ^ 2) := by
        unfold eucl; rw [Fin.sum_univ_three]; rfl
      have he3 : eucl (fun k : Fin 3 ↦ w.im * V j k.succ) =
          Real.sqrt ((w.im * V j 1) ^ 2 + (w.im * V j 2) ^ 2 + (w.im * V j 3) ^ 2) := by
        unfold eucl; rw [Fin.sum_univ_three]; rfl
      rwa [he1, he2, he3] at h
    have h0_bd : -(‖V j‖ * |w.im|) ≤ w.im * V j 0 := by
      have h1 : |w.im * V j 0| ≤ ‖V j‖ * |w.im| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (V j) 0) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    have h3v : 3 * ‖V j‖ * |w.im| ≤ g_min / 2 := by
      have h1 : 3 * ‖V j‖ ≤ V_scale := by dsimp [V_scale]; linarith
      have h2 : 3 * ‖V j‖ * |w.im| ≤ V_scale * (2 * ρ) :=
        mul_le_mul h1 hw (abs_nonneg _) hVs_pos.le
      have h3 : V_scale * (2 * ρ) = g_min / 2 := by
        dsimp [ρ]; field_simp [hVs_pos.ne']; ring
      linarith
    have hgapY : g_min ≤ Y j 0 - Real.sqrt ((Y j 1) ^ 2 + (Y j 2) ^ 2 + (Y j 3) ^ 2) := hg_le j
    unfold coneGap4D
    change g_min / 2 ≤ (Y j 0 + w.im * V j 0) -
      Real.sqrt ((Y j 1 + w.im * V j 1) ^ 2 + (Y j 2 + w.im * V j 2) ^ 2 + (Y j 3 + w.im * V j 3) ^ 2)
    linarith
  have hmem_slice : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), |w.im| ≤ 2 * ρ →
      slice x w ∈ ForwardTubeSet m ∧ ∀ j : Fin m, ‖imVec4 (slice x w j)‖ ≤ R := by
    intro x w hw
    have him : ∀ j : Fin m, imVec4 (slice x w j) = Y j + w.im • V j := fun j ↦ by
      ext μ; dsimp [imVec4, slice]; simp [Complex.mul_im]
    refine ⟨fun j ↦ ?_, fun j ↦ by rw [him j]; exact (hgap_im w hw j).2⟩
    rw [him j]
    have hg := (hgap_im w hw j).1
    have hpos : 0 < coneGap4D (Y j + w.im • V j) := lt_of_lt_of_le (half_pos hg_pos) hg
    unfold coneGap4D at hpos
    have hnn := Real.sqrt_nonneg (((Y j + w.im • V j) 1) ^ 2 + ((Y j + w.im • V j) 2) ^ 2 + ((Y j + w.im • V j) 3) ^ 2)
    have h0 : 0 < (Y j + w.im • V j) 0 := by linarith
    refine ⟨h0, ?_⟩
    have hsq := Real.sq_sqrt (show 0 ≤ ((Y j + w.im • V j) 1) ^ 2 +
      ((Y j + w.im • V j) 2) ^ 2 + ((Y j + w.im • V j) 3) ^ 2 by positivity)
    unfold minkowskiSq4
    nlinarith
  have hd_slice : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), |w.im| ≤ 2 * ρ →
      HasDerivAt (fun z : ℂ ↦ T (slice x z))
        (fderiv ℂ T (slice x w) (fun j μ ↦ (V j μ : ℂ))) w := by
    intro x w hw
    have hdT : DifferentiableAt ℂ T (slice x w) :=
      hT_holo.differentiableAt ((isOpen_forwardTubeSet m).mem_nhds (hmem_slice x w hw).1)
    have hd_arg : HasDerivAt (slice x) (fun j μ ↦ (V j μ : ℂ)) w := by
      rw [hasDerivAt_pi]; intro j; rw [hasDerivAt_pi]; intro μ
      simpa [slice] using ((hasDerivAt_id w).mul_const (V j μ : ℂ)).const_add
        (((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * (Y j μ : ℂ))
    exact hdT.hasFDerivAt.comp_hasDerivAt w hd_arg
  -- Cauchy bound on `‖w‖ ≤ ρ`
  let R_c : ℝ := 3 + R
  let A_c : ℝ := (1 / ρ) * C * R_c ^ (m * M) * (g_min / 2) ^ (-(m * p : ℤ))
  have hcauchy : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), ‖w‖ ≤ ρ →
      ‖deriv (fun z : ℂ ↦ T (slice x z)) w‖ ≤ A_c * (1 + ‖x‖) ^ (m * M) := by
    intro x w hw
    let f : ℂ → ℂ := fun u ↦ T (slice x (w + u))
    have hdc : DiffContOnCl ℂ f (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl fun u hu ↦ ?_
      rw [closure_ball (0 : ℂ) hρ_pos.ne', Metric.mem_closedBall, dist_zero_right] at hu
      have him : |(w + u).im| ≤ 2 * ρ :=
        (Complex.abs_im_le_norm _).trans ((norm_add_le w u).trans (by linarith))
      exact ((hd_slice x (w + u) him).comp u ((hasDerivAt_id u).const_add w)).differentiableAt.differentiableWithinAt
    have hM_sph : ∀ u ∈ Metric.sphere (0 : ℂ) ρ,
        ‖f u‖ ≤ C * R_c ^ (m * M) * (g_min / 2) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      have hwu : ‖w + u‖ ≤ 2 * ρ := (norm_add_le w u).trans (by rw [hu]; linarith)
      have him : |(w + u).im| ≤ 2 * ρ := (Complex.abs_im_le_norm _).trans hwu
      have hm_sl := hmem_slice x (w + u) him
      have h0 := hB _ hm_sl.1 hm_sl.2
      have hpg : (∏ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ))) ≤
          (g_min / 2) ^ (-(m * p : ℤ)) := by
        have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ)) ≤
            (g_min / 2) ^ (-(p : ℤ)) := fun j ↦ by
          have himj : imVec4 (slice x (w + u) j) = Y j + (w + u).im • V j := by
            ext μ; dsimp [imVec4, slice]; simp [Complex.mul_im]
          rw [himj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos (half_pos hg_pos) p)
            (pow_le_pow_left₀ (half_pos hg_pos).le (hgap_im (w + u) him j).1 p)
        calc (∏ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ)))
            ≤ ∏ _j : Fin m, (g_min / 2) ^ (-(p : ℤ)) :=
              finset_prod_le_prod_nn (fun j _ ↦ by
                have := coneGap4D_pos (hm_sl.1 j); positivity) (fun j _ ↦ h1 j)
          _ = (g_min / 2) ^ (-(m * p : ℤ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
              congr 1; ring
      have hslot : ∀ j : Fin m, 1 + ‖slice x (w + u) j‖ ≤ R_c * (1 + ‖x‖) := by
        intro j
        have hle : ‖slice x (w + u) j‖ ≤ 2 * ‖x‖ + R + 1 := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro μ; dsimp [slice]
          have hx1 : |x j.succ μ| ≤ ‖x‖ := (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
          have hx2 : |x j.castSucc μ| ≤ ‖x‖ := (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
          have hYμ : |Y j μ| ≤ R := (norm_le_pi_norm (Y j) μ).trans (hY_le_R j)
          have hVμ : ‖(w + u) * (V j μ : ℂ)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖w + u‖ * |V j μ| ≤ (2 * ρ) * ‖V j‖ :=
                  mul_le_mul hwu (norm_le_pi_norm (V j) μ) (abs_nonneg _) (by positivity)
              _ ≤ 1 := h2ρV_le1 j
          have htri1 := norm_add_le (((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * (Y j μ : ℂ))
            ((w + u) * (V j μ : ℂ))
          have htri2 := norm_add_le ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) (Complex.I * (Y j μ : ℂ))
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs] at htri2
          linarith [abs_sub (x j.succ μ) (x j.castSucc μ)]
        dsimp [R_c]; nlinarith [norm_nonneg x]
      have hpn : (∏ j : Fin m, (1 + ‖slice x (w + u) j‖) ^ M) ≤ R_c ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
        calc (∏ j : Fin m, (1 + ‖slice x (w + u) j‖) ^ M)
            ≤ ∏ _j : Fin m, (R_c * (1 + ‖x‖)) ^ M :=
              finset_prod_le_prod_nn (fun _ _ ↦ by positivity) fun j _ ↦
                pow_le_pow_left₀ (by positivity) (hslot j) M
          _ = R_c ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m, mul_pow]
      calc ‖f u‖
          ≤ C * (R_c ^ (m * M) * (1 + ‖x‖) ^ (m * M)) * (g_min / 2) ^ (-(m * p : ℤ)) :=
            h0.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpn hC) hpg
              (Finset.prod_nonneg fun j _ ↦ by have := coneGap4D_pos (hm_sl.1 j); positivity)
              (by positivity))
        _ = C * R_c ^ (m * M) * (g_min / 2) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by ring
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdc hM_sph
    have hdeq : deriv f 0 = deriv (fun z : ℂ ↦ T (slice x z)) w := by
      have himw : |w.im| ≤ 2 * ρ := (Complex.abs_im_le_norm w).trans (by linarith)
      have hd1 := hd_slice x w himw
      have hd1' : HasDerivAt (fun z : ℂ ↦ T (slice x z))
          (fderiv ℂ T (slice x w) (fun j μ ↦ (V j μ : ℂ))) (w + 0) := by simpa [add_zero] using hd1
      have hd2 := hd1'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add w)
      rw [mul_one] at hd2
      have hd2' : HasDerivAt f (fderiv ℂ T (slice x w) (fun j μ ↦ (V j μ : ℂ))) 0 := hd2
      rw [hd2'.deriv, hd1.deriv]
    rw [hdeq] at hc
    calc ‖deriv (fun z : ℂ ↦ T (slice x z)) w‖
        ≤ (C * R_c ^ (m * M) * (g_min / 2) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M)) / ρ := hc
      _ = A_c * (1 + ‖x‖) ^ (m * M) := by dsimp [A_c]; ring
  -- Differentiate `t ↦ ∫ F x * T(slice x (I * t))` vs `s ↦ ∫ F x * T(slice x s)` at `0`
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let S_F : ℝ := (2 : ℝ) ^ N_sem * (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let bound_x : SpacetimeN (m + 1) → ℝ := fun x ↦ (A_c * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))
  have hb_int : Integrable bound_x volume := (integrable_one_add_norm_spN (m + 1)).const_mul _
  have hAc_nn : 0 ≤ A_c := by dsimp [A_c, R_c]; positivity
  have hdom_deriv : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), ‖w‖ ≤ ρ →
      ‖F x‖ * ‖deriv (fun z : ℂ ↦ T (slice x z)) w‖ ≤ bound_x x := by
    intro x w hw
    have hc := hcauchy x w hw
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hSF := schwartz_one_add_pow_mul_le N_sem F x
    have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
      have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
        have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) = (1 + ‖x‖) ^ N_sem * ‖F x‖ := by
          dsimp [N_sem]; rw [pow_add]; ring
        rw [heq]; exact hSF
      rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
      linarith
    dsimp [bound_x]
    calc ‖F x‖ * ‖deriv (fun z : ℂ ↦ T (slice x z)) w‖
        ≤ ‖F x‖ * (A_c * (1 + ‖x‖) ^ (m * M)) := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = A_c * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
      _ ≤ A_c * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hAc_nn
      _ = (A_c * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
  -- 1. `t ↦ genTubePairing m T (Y + t • V) F`
  have h1 : HasDerivAt (fun t : ℝ ↦ genTubePairing m T (fun j ↦ Y j + t • V j) F)
      (∫ x : SpacetimeN (m + 1), F x * (Complex.I * deriv (fun z : ℂ ↦ T (slice x z)) 0)) 0 := by
    have heq_t : (fun t : ℝ ↦ genTubePairing m T (fun j ↦ Y j + t • V j) F) =
        fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (Complex.I * (t : ℂ))) := by
      funext t; unfold genTubePairing
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; congr 2; ext j μ; dsimp [genTubeDiff, slice]; push_cast; ring
    rw [heq_t]
    let F_t : ℝ → SpacetimeN (m + 1) → ℂ :=
      fun t x ↦ F x * T (slice x (Complex.I * (t : ℂ)))
    let F_t' : ℝ → SpacetimeN (m + 1) → ℂ :=
      fun t x ↦ F x * (Complex.I * deriv (fun z : ℂ ↦ T (slice x z)) (Complex.I * (t : ℂ)))
    have hball_t : Metric.ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hρ_pos
    suffices h : HasDerivAt (fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), F_t t x)
        (∫ x : SpacetimeN (m + 1), F_t' 0 x) 0 by
      simpa [F_t, F_t'] using h
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F_t) (F' := F_t') (bound := bound_x) hball_t ?_ ?_ ?_ ?_ hb_int ?_).2
    · refine eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hρ_pos) fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have him : |(Complex.I * (t : ℂ)).im| ≤ 2 * ρ := by simp; linarith
      have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (Complex.I * (t : ℂ))) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; dsimp [slice]; fun_prop
      exact (F.continuous.mul (hT_cont.comp_continuous hcomp (fun x ↦ (hmem_slice x _ him).1))).aestronglyMeasurable
    · dsimp only [F_t]
      have h0 : (fun x : SpacetimeN (m + 1) ↦ F x * T (slice x (Complex.I * ((0 : ℝ) : ℂ)))) =
          fun x ↦ F x * T (genTubeDiff m Y x) := by
        funext x; congr 2; ext j μ; simp [slice, genTubeDiff]
      rw [h0]
      exact (integrable_and_norm_genTubePairing_le hT_cont hR hC hB hY_cone hY_le_R F).1
    · refine aestronglyMeasurable_of_deriv_at (f := F_t) (f' := F_t' 0)
        (t₀ := 0) (δ := ρ) hρ_pos (fun t ht ↦ ?_) (fun x ↦ ?_)
      · rw [sub_zero] at ht
        have him : |(Complex.I * (t : ℂ)).im| ≤ 2 * ρ := by simp; linarith
        have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (Complex.I * (t : ℂ))) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; dsimp [slice]; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp (fun x ↦ (hmem_slice x _ him).1))
      · have hd1 := hd_slice x (Complex.I * ((0 : ℝ) : ℂ)) (by simp [hρ_pos.le])
        have hd_map : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
        have hcomp := hd1.scomp (0 : ℝ) hd_map
        rw [← hd1.deriv, smul_eq_mul] at hcomp
        exact hcomp.const_mul (F x)
    · refine Eventually.of_forall fun x t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hw : ‖Complex.I * (t : ℂ)‖ ≤ ρ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact ht.le
      dsimp only [F_t']
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact hdom_deriv x _ hw
    · refine Eventually.of_forall fun x t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have him : |(Complex.I * (t : ℂ)).im| ≤ 2 * ρ := by simp; linarith
      have hd1 := hd_slice x _ him
      have hd_map : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      have hcomp := hd1.scomp t hd_map
      rw [← hd1.deriv, smul_eq_mul] at hcomp
      exact hcomp.const_mul (F x)
  -- 2A. `s ↦ ∫ F x * T (slice x s)` directly under the integral
  have h2A : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (s : ℂ)))
      (∫ x : SpacetimeN (m + 1), F x * deriv (fun z : ℂ ↦ T (slice x z)) 0) 0 := by
    let F_s : ℝ → SpacetimeN (m + 1) → ℂ :=
      fun s x ↦ F x * T (slice x (s : ℂ))
    let F_s' : ℝ → SpacetimeN (m + 1) → ℂ :=
      fun s x ↦ F x * deriv (fun z : ℂ ↦ T (slice x z)) (s : ℂ)
    have hball_s : Metric.ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hρ_pos
    suffices h : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F_s s x)
        (∫ x : SpacetimeN (m + 1), F_s' 0 x) 0 by
      simpa [F_s, F_s'] using h
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F_s) (F' := F_s') (bound := bound_x) hball_s ?_ ?_ ?_ ?_ hb_int ?_).2
    · refine Eventually.of_forall fun s ↦ ?_
      have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (s : ℂ)) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; dsimp [slice]; fun_prop
      exact (F.continuous.mul (hT_cont.comp_continuous hcomp
        (fun x ↦ (hmem_slice x (s : ℂ) (by simp [hρ_pos.le])).1))).aestronglyMeasurable
    · dsimp only [F_s]
      have h0 : (fun x : SpacetimeN (m + 1) ↦ F x * T (slice x ((0 : ℝ) : ℂ))) =
          fun x ↦ F x * T (genTubeDiff m Y x) := by
        funext x; congr 2; ext j μ; simp [slice, genTubeDiff]
      rw [h0]
      exact (integrable_and_norm_genTubePairing_le hT_cont hR hC hB hY_cone hY_le_R F).1
    · refine aestronglyMeasurable_of_deriv_at (f := F_s) (f' := F_s' 0)
        (t₀ := 0) (δ := ρ) hρ_pos (fun s _ ↦ ?_) (fun x ↦ ?_)
      · have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (s : ℂ)) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; dsimp [slice]; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp
          (fun x ↦ (hmem_slice x (s : ℂ) (by simp [hρ_pos.le])).1))
      · have hd1 := hd_slice x ((0 : ℝ) : ℂ) (by simp [hρ_pos.le])
        have hcomp := hd1.scomp (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
        simp only [← hd1.deriv, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hcomp
        exact hcomp.const_mul (F x)
    · refine Eventually.of_forall fun x s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hw : ‖(s : ℂ)‖ ≤ ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs.le
      dsimp only [F_s']
      rw [norm_mul]
      exact hdom_deriv x (s : ℂ) hw
    · refine Eventually.of_forall fun x s _ ↦ ?_
      have hd1 := hd_slice x (s : ℂ) (by simp [hρ_pos.le])
      have hcomp := hd1.scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
      simp only [← hd1.deriv, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hcomp
      exact hcomp.const_mul (F x)
  -- 2B. `s ↦ ∫ F x * T (slice x s)` via translation `y = x + s • cumShiftVec m V`
  let v_shift : SpacetimeN (m + 1) := cumShiftVec m V
  have hchg : (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (s : ℂ))) =
      fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), F (y - s • v_shift) * T (genTubeDiff m Y y) := by
    funext s
    have hc := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
      (fun y : SpacetimeN (m + 1) ↦ F (y - s • v_shift) * T (genTubeDiff m Y y)) (s • v_shift)
    rw [← hc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right]
    congr 2; ext j μ
    change ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * (Y j μ : ℂ) + (s : ℂ) * (V j μ : ℂ) =
      (((x + s • cumShiftVec m V) j.succ μ - (x + s • cumShiftVec m V) j.castSucc μ : ℝ) : ℂ) +
        Complex.I * (Y j μ : ℂ)
    rw [cumShiftVec_diff m V x s j μ]
    push_cast; ring
  let DF : SchwartzMap (SpacetimeN (m + 1)) ℂ := cumDerivCLM m V F
  let S_DF : ℝ := (2 : ℝ) ^ N_sem * (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) DF
  let P_gap : ℝ := ∏ j : Fin m, (coneGap4D (Y j)) ^ (-(p : ℤ))
  let C_T : ℝ := C * (2 + R) ^ (m * M) * P_gap
  let R_v : ℝ := 1 + ‖v_shift‖
  let bound_y : SpacetimeN (m + 1) → ℝ := fun y ↦
    (C_T * R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))
  have hby_int : Integrable bound_y volume := (integrable_one_add_norm_spN (m + 1)).const_mul _
  have h2B : HasDerivAt (fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), F (y - s • v_shift) * T (genTubeDiff m Y y))
      (∫ y : SpacetimeN (m + 1), -(DF y) * T (genTubeDiff m Y y)) 0 := by
    let F_y : ℝ → SpacetimeN (m + 1) → ℂ :=
      fun s y ↦ F (y - s • v_shift) * T (genTubeDiff m Y y)
    let F_y' : ℝ → SpacetimeN (m + 1) → ℂ :=
      fun s y ↦ -(DF (y - s • v_shift)) * T (genTubeDiff m Y y)
    have hball1 : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
    suffices h : HasDerivAt (fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), F_y s y)
        (∫ y : SpacetimeN (m + 1), F_y' 0 y) 0 by
      simpa [F_y, F_y'] using h
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F_y) (F' := F_y') (bound := bound_y) hball1 ?_ ?_ ?_ ?_ hby_int ?_).2
    · refine Eventually.of_forall fun s ↦ ?_
      have hmap : Continuous (genTubeDiff m Y) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; unfold genTubeDiff; fun_prop
      exact ((F.continuous.comp (continuous_id.sub continuous_const)).mul
        (hT_cont.comp_continuous hmap fun y j ↦ by
          rw [imVec4_genTubeDiff]; exact hY_cone j)).aestronglyMeasurable
    · dsimp only [F_y]
      have h0 : (fun y : SpacetimeN (m + 1) ↦ F (y - (0 : ℝ) • v_shift) * T (genTubeDiff m Y y)) =
          fun y ↦ F y * T (genTubeDiff m Y y) := by funext y; simp
      rw [h0]
      exact (integrable_and_norm_genTubePairing_le hT_cont hR hC hB hY_cone hY_le_R F).1
    · have hmap : Continuous (genTubeDiff m Y) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; unfold genTubeDiff; fun_prop
      have hc : Continuous (fun y : SpacetimeN (m + 1) ↦ -(DF (y - (0 : ℝ) • v_shift)) * T (genTubeDiff m Y y)) :=
        ((DF.continuous.comp (continuous_id.sub continuous_const)).neg).mul
          (hT_cont.comp_continuous hmap fun y j ↦ by rw [imVec4_genTubeDiff]; exact hY_cone j)
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun y s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hmem : genTubeDiff m Y y ∈ ForwardTubeSet m := fun j ↦ by
        rw [imVec4_genTubeDiff]; exact hY_cone j
      have him_le : ∀ j : Fin m, ‖imVec4 (genTubeDiff m Y y j)‖ ≤ R := fun j ↦ by
        rw [imVec4_genTubeDiff]; exact hY_le_R j
      have h0 := hB _ hmem him_le
      simp_rw [imVec4_genTubeDiff] at h0
      have hP_nn : 0 ≤ P_gap := Finset.prod_nonneg fun j _ ↦ by
        have := coneGap4D_pos (hY_cone j); positivity
      have hpn : (∏ j : Fin m, (1 + ‖genTubeDiff m Y y j‖) ^ M) ≤
          (2 + R) ^ (m * M) * (1 + ‖y‖) ^ (m * M) := by
        calc (∏ j : Fin m, (1 + ‖genTubeDiff m Y y j‖) ^ M)
            ≤ ∏ _j : Fin m, ((2 + R) * (1 + ‖y‖)) ^ M :=
              finset_prod_le_prod_nn (fun _ _ ↦ by positivity) fun j _ ↦
                pow_le_pow_left₀ (by positivity) (one_add_norm_genTubeDiff_le hR.le hY_le_R y j) M
          _ = (2 + R) ^ (m * M) * (1 + ‖y‖) ^ (m * M) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m, mul_pow]
      have hT_le : ‖T (genTubeDiff m Y y)‖ ≤ C_T * (1 + ‖y‖) ^ (m * M) := by
        calc ‖T (genTubeDiff m Y y)‖
            ≤ C * ((2 + R) ^ (m * M) * (1 + ‖y‖) ^ (m * M)) * P_gap :=
              h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn hC) hP_nn)
          _ = C_T * (1 + ‖y‖) ^ (m * M) := by dsimp [C_T]; ring
      have hnorm_sh : 1 + ‖y‖ ≤ R_v * (1 + ‖y - s • v_shift‖) := by
        have htri : ‖y‖ ≤ ‖y - s • v_shift‖ + ‖s • v_shift‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - s • v_shift) (s • v_shift)
        have hs_le : ‖s • v_shift‖ ≤ ‖v_shift‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hs.le
        dsimp [R_v]; nlinarith [norm_nonneg (y - s • v_shift), norm_nonneg v_shift]
      have hDF_bd : (1 + ‖y‖) ^ N_sem * ‖DF (y - s • v_shift)‖ ≤ R_v ^ N_sem * S_DF := by
        have h1 := schwartz_one_add_pow_mul_le N_sem DF (y - s • v_shift)
        have hpow : (1 + ‖y‖) ^ N_sem ≤ R_v ^ N_sem * (1 + ‖y - s • v_shift‖) ^ N_sem := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnorm_sh N_sem
        calc (1 + ‖y‖) ^ N_sem * ‖DF (y - s • v_shift)‖
            ≤ (R_v ^ N_sem * (1 + ‖y - s • v_shift‖) ^ N_sem) * ‖DF (y - s • v_shift)‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = R_v ^ N_sem * ((1 + ‖y - s • v_shift‖) ^ N_sem * ‖DF (y - s • v_shift)‖) := by ring
          _ ≤ R_v ^ N_sem * S_DF := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h1y : 0 < 1 + ‖y‖ := by positivity
      have hDF_le : ‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ (m * M) ≤
          (R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖y‖) ^ deg * (‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ (m * M)) ≤
            R_v ^ N_sem * S_DF := by
          have heq : (1 + ‖y‖) ^ deg * (‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ (m * M)) =
              (1 + ‖y‖) ^ N_sem * ‖DF (y - s • v_shift)‖ := by dsimp [N_sem]; rw [pow_add]; ring
          rw [heq]; exact hDF_bd
        rw [Real.rpow_neg h1y.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1y deg)]
        linarith
      have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
      dsimp [bound_y]; rw [norm_mul, norm_neg]
      calc ‖DF (y - s • v_shift)‖ * ‖T (genTubeDiff m Y y)‖
          ≤ ‖DF (y - s • v_shift)‖ * (C_T * (1 + ‖y‖) ^ (m * M)) :=
            mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
        _ = C_T * (‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ (m * M)) := by ring
        _ ≤ C_T * ((R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))) :=
            mul_le_mul_of_nonneg_left hDF_le hCT_nn
        _ = (C_T * R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by ring
    · refine Eventually.of_forall fun y s _ ↦ ?_
      have hd_sub : HasDerivAt (fun t : ℝ ↦ y - t • v_shift) (-v_shift) s := by
        simpa using ((hasDerivAt_id s).smul_const v_shift).const_sub y
      have hcomp := (F.differentiableAt (x := y - s • v_shift)).hasFDerivAt.comp_hasDerivAt s hd_sub
      have hval : (fderiv ℝ (⇑F) (y - s • v_shift)) (-v_shift) = -(DF (y - s • v_shift)) := by
        simp [DF, cumDerivCLM_apply, v_shift]
      rw [hval] at hcomp
      exact hcomp.mul_const (T (genTubeDiff m Y y))
  rw [hchg] at h2A
  have hAB := h2A.unique h2B
  have hpull1 : (∫ x : SpacetimeN (m + 1), F x * (Complex.I * deriv (fun z : ℂ ↦ T (slice x z)) 0)) =
      Complex.I * ∫ x : SpacetimeN (m + 1), F x * deriv (fun z : ℂ ↦ T (slice x z)) 0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); ring
  have hpull2 : (∫ y : SpacetimeN (m + 1), -(DF y) * T (genTubeDiff m Y y)) =
      -genTubePairing m T Y DF := by
    unfold genTubePairing; rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ring
  rw [hpull1, hAB, hpull2, mul_neg, ← neg_mul] at h1
  exact h1


lemma cumShiftVec_const_eq_rampShiftVec (m : ℕ) (η : Spacetime4) :
    cumShiftVec m (fun _ ↦ η) = rampShiftVec m η := by
  ext k μ
  dsimp [cumShiftVec, rampShiftVec]
  have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1)).card = k.1 := by
    have hlt : k.1 ≤ m := Nat.le_of_lt_succ k.2
    have heq : (Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1)).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range k.1 := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, hja⟩ ↦ hja ▸ hj, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hlt⟩, ha, rfl⟩⟩
    have hc := congrArg Finset.card heq
    rwa [Finset.card_map, Finset.card_range] at hc
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]

lemma cumDerivCLM_const_eq_rampDerivCLM (m : ℕ) (η : Spacetime4) :
    cumDerivCLM m (fun _ ↦ η) = rampDerivCLM m η := by
  ext F x
  simp [cumDerivCLM_apply, rampDerivCLM_apply, cumShiftVec_const_eq_rampShiftVec]

private lemma coneGap4D_pos_smul {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    coneGap4D (c • y) = c * coneGap4D y := by
  unfold coneGap4D
  have hsq : (c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 =
      c ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by ring
  change c * y 0 - Real.sqrt ((c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2) = _
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

private lemma hasDerivAt_tubePairing_boundedIm {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε * ‖η‖ + 1 ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun t : ℝ ↦ tubePairing m T η t F)
      (-Complex.I * tubePairing m T η ε (rampDerivCLM m η F)) ε := by
  have hd0 := hasDerivAt_genTubePairing hT_holo hR hC hB
    (Y := fun _ ↦ ε • η)
    (fun _ ↦ ⟨mul_pos hε0 hη.1, by
      have : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; dsimp; ring
      rw [this]; exact mul_pos (sq_pos_of_pos hε0) hη.2⟩)
    (fun _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; exact hεR)
    (fun _ ↦ η) F
  rw [cumDerivCLM_const_eq_rampDerivCLM, genTubePairing_const_eq] at hd0
  have heq : (fun t : ℝ ↦ tubePairing m T η t F) =
      fun t : ℝ ↦ genTubePairing m T (fun _ ↦ ε • η + (t - ε) • η) F := by
    funext t
    rw [← genTubePairing_const_eq]
    congr 2; ext j μ; dsimp; ring
  rw [heq]
  have hd0' : HasDerivAt (fun s : ℝ ↦ genTubePairing m T (fun _ ↦ ε • η + s • η) F)
      (-Complex.I * tubePairing m T η ε (rampDerivCLM m η F)) (ε - ε) := by
    simpa [sub_self] using hd0
  have hsub_ε : HasDerivAt (fun t : ℝ ↦ t - ε) 1 ε := (hasDerivAt_id' ε).sub_const ε
  have hcomp := HasDerivAt.scomp
    (g₁ := fun s : ℝ ↦ genTubePairing m T (fun _ ↦ ε • η + s • η) F)
    (h := fun t : ℝ ↦ t - ε) ε hd0' hsub_ε
  dsimp only [Function.comp_def] at hcomp
  rwa [one_smul] at hcomp

private lemma hasDerivAt_tubePairing_dir_boundedIm {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) (v : Spacetime4)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε * ‖η‖ + 1 ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun t : ℝ ↦ tubePairing m T (η + t • v) ε F)
      (-Complex.I * (ε : ℂ) * tubePairing m T η ε (rampDerivCLM m v F)) 0 := by
  have hd0 := hasDerivAt_genTubePairing hT_holo hR hC hB
    (Y := fun _ ↦ ε • η)
    (fun _ ↦ ⟨mul_pos hε0 hη.1, by
      have : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; dsimp; ring
      rw [this]; exact mul_pos (sq_pos_of_pos hε0) hη.2⟩)
    (fun _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; exact hεR)
    (fun _ ↦ ε • v) F
  rw [cumDerivCLM_smul, cumDerivCLM_const_eq_rampDerivCLM] at hd0
  have hsmul_pair : genTubePairing m T (fun _ ↦ ε • η) ((ε : ℂ) • rampDerivCLM m v F) =
      (ε : ℂ) * tubePairing m T η ε (rampDerivCLM m v F) := by
    rw [genTubePairing_const_eq]; unfold tubePairing
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_assoc]
  rw [hsmul_pair, ← mul_assoc] at hd0
  have heq : (fun t : ℝ ↦ tubePairing m T (η + t • v) ε F) =
      fun t : ℝ ↦ genTubePairing m T (fun _ ↦ ε • η + t • (ε • v)) F := by
    funext t; rw [← genTubePairing_const_eq]; congr 2; ext j μ; dsimp; ring
  rwa [heq]

private lemma norm_tubePairing_boundedIm_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε * ‖η‖ ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    let deg : ℕ := 4 * (m + 1) + 1
    let N_sem : ℕ := deg + m * M
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    Integrable (fun x : SpacetimeN (m + 1) ↦ F x * T (minkowskiTubeDiff m η ε x)) volume ∧
      ‖tubePairing m T η ε F‖ ≤
        (C * (2 + R) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ N_sem * I_deg) *
          ε ^ (-(m * p : ℤ)) *
          (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
  intro deg N_sem I_deg
  have h := integrable_and_norm_genTubePairing_le hT_cont hR hC hB
    (Y := fun _ ↦ ε • η)
    (fun _ ↦ ⟨mul_pos hε0 hη.1, by
      have : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; dsimp; ring
      rw [this]; exact mul_pos (sq_pos_of_pos hε0) hη.2⟩)
    (fun _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; exact hεR) F
  simp_rw [genTubeDiff_const_eq] at h
  rw [genTubePairing_const_eq] at h
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  have hpg : (∏ _j : Fin m, (coneGap4D (ε • η)) ^ (-(p : ℤ))) =
      (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by
    rw [coneGap4D_pos_smul hε0.le, mul_comm ε (coneGap4D η), mul_zpow, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_pow, ← zpow_natCast ((coneGap4D η) ^ _),
      ← zpow_natCast (ε ^ _), ← zpow_mul, ← zpow_mul]
    congr 1 <;> congr 1 <;> ring
  rw [hpg]; ring

/-- **VLADIMIROV BOUNDARY TEMPERED DISTRIBUTION FROM `HasBoundedImTubePolyBound` (`TL2a`):** -/
def boundedImBoundaryWightman {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasBoundedImTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D) :
    TemperedDistribution (SpacetimeN (m + 1)) ℂ := by
  let R_η : ℝ := 4 * (1 + ‖η‖)
  have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
  let hP := hT_poly R_η hR_pos
  let C : ℝ := Classical.choose hP
  let M : ℕ := Classical.choose (Classical.choose_spec hP)
  let p : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec hP))
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  have hC : 0 ≤ C := hSpec.1
  have hB := hSpec.2
  let K : ℕ := m * p
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  let C_η : ℝ := C * (2 + R_η) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
      (2 : ℝ) ^ N_sem * I_deg
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCη_nn : 0 ≤ C_η := by dsimp [C_η]; positivity
  have hs_le_R : ∀ {s : ℝ}, s < 3 / 2 → s * ‖η‖ + 1 ≤ R_η := fun {s} hs ↦ by
    dsimp [R_η]; nlinarith [norm_nonneg η]
  have hint_rem : ∀ G : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      IntegrableOn (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ K * tubePairing m T η s G)
        (Set.Ioc (0 : ℝ) 1) volume := by
    intro G
    let S_G : ℝ := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
    have hcont_on : ContinuousOn (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ K * tubePairing m T η s G)
        (Set.Ioc (0 : ℝ) 1) := by
      intro s hs
      have hc1 : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ K) s := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ ↦ tubePairing m T η t G) s :=
        (hasDerivAt_tubePairing_boundedIm hT_holo hR_pos hC hB hη hs.1
          (hs_le_R (by linarith [hs.2])) G).continuousAt
      exact (hc1.mul hc2).continuousWithinAt
    have hdom : IntegrableOn (fun _ : ℝ ↦ C_η * S_G) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    have hpb := (norm_tubePairing_boundedIm_le hT_holo.continuousOn hR_pos hC hB hη hs.1
      (by linarith [hs_le_R (show s < 3 / 2 by linarith [hs.2])]) G).2
    have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 := pow_zpow_neg_cancel hs.1.ne' (m * p)
    calc s ^ K * ‖tubePairing m T η s G‖
        ≤ s ^ K * (C_η * s ^ (-(m * p : ℤ)) * S_G) :=
          mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
      _ = C_η * (s ^ K * s ^ (-(m * p : ℤ))) * S_G := by ring
      _ = C_η * S_G := by rw [hcancel, mul_one]
  let linFun : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℂ := fun F ↦
    (∑ r ∈ Finset.range (K + 1),
      (Complex.I ^ r / (Nat.factorial r : ℂ)) *
        tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
    (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
      ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
        tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)
  have hpair_add : ∀ {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
      (F G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      tubePairing m T η s (F + G) = tubePairing m T η s F + tubePairing m T η s G := by
    intro s hs0 hs1 F G
    have hsR : s * ‖η‖ ≤ R_η := by linarith [hs_le_R (show s < 3 / 2 by linarith)]
    unfold tubePairing
    rw [← integral_add
      (norm_tubePairing_boundedIm_le hT_holo.continuousOn hR_pos hC hB hη hs0 hsR F).1
      (norm_tubePairing_boundedIm_le hT_holo.continuousOn hR_pos hC hB hη hs0 hsR G).1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); simp [add_mul]
  have hpair_smul : ∀ (s : ℝ) (c : ℂ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      tubePairing m T η s (c • F) = c * tubePairing m T η s F := by
    intro s c F; unfold tubePairing; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); simp [mul_assoc]
  let L : SchwartzMap (SpacetimeN (m + 1)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := linFun
      map_add' := fun F G ↦ by
        dsimp [linFun]
        have hsum : (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) (F + G))) =
            (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
            (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) G)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_add, hpair_add one_pos le_rfl, mul_add]
        have hint : (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) (F + G))) =
            (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)) +
            (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) G)) := by
          rw [← integral_add (hint_rem _) (hint_rem _)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [map_add, hpair_add hs.1 hs.2, mul_add]
        rw [hsum, hint]; ring
      map_smul' := fun c F ↦ by
        dsimp [linFun]
        have hsum : (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) (c • F))) =
            c * ∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, hpair_smul]; ring
        have hint : (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) (c • F))) =
            c * ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [map_smul, hpair_smul]; ring
        rw [hsum, hint]; ring }
  let q_sup : Seminorm ℂ (SchwartzMap (SpacetimeN (m + 1)) ℂ) :=
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
  have hq_cont : Continuous q_sup := continuous_sup_schwartz_seminorm _
  let domFun : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℝ := fun F ↦
    C_η * ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m η) ^ r) F)
  have hdom_cont : Continuous domFun :=
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦ hq_cont.comp ((rampDerivCLM m η) ^ r).continuous)
  have hnorm_le : ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ, ‖L F‖ ≤ domFun F := by
    intro F; change ‖linFun F‖ ≤ domFun F; dsimp [linFun, domFun]
    have h1 : ‖∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) *
            tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)‖ ≤
        ∑ r ∈ Finset.range (K + 1), C_η * q_sup (((rampDerivCLM m η) ^ r) F) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr (Nat.one_le_cast.mpr (Nat.factorial_pos r))
      have hpb := (norm_tubePairing_boundedIm_le hT_holo.continuousOn hR_pos hC hB hη one_pos
        (by linarith [hs_le_R (show (1 : ℝ) < 3 / 2 by norm_num)]) (((rampDerivCLM m η) ^ r) F)).2
      rw [one_zpow, mul_one] at hpb
      exact (mul_le_mul hfac1 hpb (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h2 : ‖(Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
            tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖ ≤
        C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial K : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K))).mpr (Nat.one_le_cast.mpr (Nat.factorial_pos K))
      have hint_le : ‖∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
            tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖ ≤
          C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_c : IntegrableOn (fun _ : ℝ ↦ C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F))
            (Set.Ioc (0 : ℝ) 1) volume := integrableOn_const (by simp)
        calc ∫ s in Set.Ioc (0 : ℝ) 1, ‖((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖
            ≤ ∫ _s in Set.Ioc (0 : ℝ) 1, C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_c
                ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
              dsimp only
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
              have hpb := (norm_tubePairing_boundedIm_le hT_holo.continuousOn hR_pos hC hB hη hs.1
                (by linarith [hs_le_R (show s < 3 / 2 by linarith [hs.2])])
                (((rampDerivCLM m η) ^ (K + 1)) F)).2
              have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 := pow_zpow_neg_cancel hs.1.ne' (m * p)
              calc s ^ K * ‖tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖
                  ≤ s ^ K * (C_η * s ^ (-(m * p : ℤ)) * q_sup (((rampDerivCLM m η) ^ (K + 1)) F)) :=
                    mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
                _ = C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
                    linear_combination C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) * hcancel
          _ = C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
      exact (mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    unfold ContinuousAt; rw [map_zero]
    have hlim : Tendsto domFun (𝓝 0) (𝓝 0) := by
      have h := hdom_cont.tendsto 0; simpa [domFun] using h
    exact squeeze_zero_norm hnorm_le hlim
  let L_clm : SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] ℂ :=
    { toLinearMap := L, cont := hcont }
  exact ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (SpacetimeN (m + 1)) ℂ) ℂ L_clm

/-- Single-parameter boundary convergence `tubePairing m T η ε F → boundedImBoundaryWightman ... F`. -/
theorem tendsto_boundedIm_boundary {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasBoundedImTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Tendsto (fun ε : ℝ ↦ tubePairing m T η ε F)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (boundedImBoundaryWightman T hT_holo hT_poly η hη F)) := by
  let R_η : ℝ := 4 * (1 + ‖η‖)
  have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
  let hP := hT_poly R_η hR_pos
  let C : ℝ := Classical.choose hP
  let M : ℕ := Classical.choose (Classical.choose_spec hP)
  let p : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec hP))
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  have hC : 0 ≤ C := hSpec.1
  have hB := hSpec.2
  let K : ℕ := m * p
  let G : SchwartzMap (SpacetimeN (m + 1)) ℂ := ((rampDerivCLM m η) ^ (K + 1)) F
  have hs_le_R : ∀ {s : ℝ}, s < 3 / 2 → s * ‖η‖ + 1 ≤ R_η := fun {s} hs ↦ by
    dsimp [R_η]; nlinarith [norm_nonneg η]
  have hf_ode : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 3 / 2 →
      HasDerivAt (fun u : ℝ ↦ tubePairing m T η u (((rampDerivCLM m η) ^ r) F))
        (-Complex.I * tubePairing m T η t (((rampDerivCLM m η) ^ (r + 1)) F)) t := by
    intro r t ht0 ht32
    rw [pow_succ']
    exact hasDerivAt_tubePairing_boundedIm hT_holo hR_pos hC hB hη ht0 (hs_le_R ht32) _
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      tubePairing m T η ε F =
        (∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
        (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          ∫ s in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc ε 1)
              (fun s ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) s := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
        fun x hx ↦ ⟨hx.2, hx.1⟩
    refine eventually_of_mem hmem fun ε hε ↦ ?_
    have htay := ode_taylor_at_one
      (fun r t ↦ tubePairing m T η t (((rampDerivCLM m η) ^ r) F)) hf_ode hε.1 hε.2.le K
    simp only [pow_zero, one_apply_eq_self] at htay
    rw [htay]; congr 2
    rw [intervalIntegral.integral_of_le hε.2.le]
    have hsub : Set.Ioc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨lt_trans hε.1 hs.1, hs.2⟩
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hsum_tend : Tendsto (fun ε : ℝ ↦
      ∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
          tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) *
          tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F))) := by
    have hc : Continuous (fun ε : ℝ ↦
        ∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) :=
      continuous_finsetSum _ fun r _ ↦ by fun_prop
    simpa only [sub_zero, Complex.ofReal_one, one_pow, mul_one] using
      hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  let C_η : ℝ := C * (2 + R_η) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
      (2 : ℝ) ^ N_sem * I_deg
  let S_G : ℝ := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCη_nn : 0 ≤ C_η := by dsimp [C_η]; positivity
  have hint_tend : Tendsto (fun ε : ℝ ↦
      ∫ s in Set.Ioc (0 : ℝ) 1,
        Set.indicator (Set.Ioc ε 1)
          (fun s ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) s)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K * tubePairing m T η s G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ C_η * S_G)
      ?_ ?_ (integrableOn_const (by simp)) ?_
    · refine eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      have hcont_on : ContinuousOn (fun s : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G)
          (Set.Ioc ε 1) := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hε_pos hs.1
        have hc1 : ContinuousAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ K) s := by fun_prop
        have hc2 : ContinuousAt (fun t : ℝ ↦ tubePairing m T η t G) s :=
          (hasDerivAt_tubePairing_boundedIm hT_holo hR_pos hC hB hη hs_pos
            (hs_le_R (by linarith [hs.2])) G).continuousAt
        exact (hc1.mul hc2).continuousWithinAt
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      exact (hcont_on.aestronglyMeasurable measurableSet_Ioc).mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl)
    · refine eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      by_cases hse : s ∈ Set.Ioc ε 1
      · rw [Set.indicator_of_mem hse, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hse.1])]
        have hpb := (norm_tubePairing_boundedIm_le hT_holo.continuousOn hR_pos hC hB hη hs.1
          (by linarith [hs_le_R (show s < 3 / 2 by linarith [hs.2])]) G).2
        have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 := pow_zpow_neg_cancel hs.1.ne' (m * p)
        calc (s - ε) ^ K * ‖tubePairing m T η s G‖
            ≤ s ^ K * ‖tubePairing m T η s G‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hse.1]) (by linarith) K)
                (norm_nonneg _)
          _ ≤ s ^ K * (C_η * s ^ (-(m * p : ℤ)) * S_G) :=
              mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
          _ = C_η * S_G := by linear_combination C_η * S_G * hcancel
      · rw [Set.indicator_of_notMem hse, norm_zero]
        exact mul_nonneg hCη_nn (apply_nonneg _ _)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      have hev_s : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          Set.indicator (Set.Ioc ε 1)
            (fun t ↦ ((t - ε : ℝ) : ℂ) ^ K * tubePairing m T η t G) s =
            ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G :=
        eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hs.1)) fun ε hε ↦
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨Set.mem_Iio.mp hε, hs.2⟩) _
      refine Tendsto.congr' (hev_s.mono fun _ h ↦ h.symm) ?_
      have hc : Continuous (fun ε : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) := by fun_prop
      simpa only [sub_zero] using
        hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  exact hsum_tend.add (hint_tend.const_mul _)

/-- Cone-direction independence of `boundedImBoundaryWightman` across all `η₀, η₁ ∈ ForwardCone4D`. -/
theorem boundedImBoundaryWightman_indep_eta {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasBoundedImTubePolyBound m T)
    (η₀ η₁ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D) (hη₁ : η₁ ∈ ForwardCone4D) :
    boundedImBoundaryWightman T hT_holo hT_poly η₁ hη₁ =
      boundedImBoundaryWightman T hT_holo hT_poly η₀ hη₀ := by
  ext F
  have hL := tendsto_boundedIm_boundary T hT_holo hT_poly η₁ hη₁ F
  have hR := tendsto_boundedIm_boundary T hT_holo hT_poly η₀ hη₀ F
  let R₀ : ℝ := ‖η₀‖ + ‖η₁‖
  let R_seg : ℝ := 4 * (1 + R₀)
  have hRs_pos : 0 < R_seg := by dsimp [R_seg, R₀]; positivity
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly R_seg hRs_pos
  let v : Spacetime4 := η₁ - η₀
  let ηu : ℝ → Spacetime4 := fun u ↦ (1 - u) • η₀ + u • η₁
  let c₀ : ℝ := min (coneGap4D η₀) (coneGap4D η₁)
  have hc₀_pos : 0 < c₀ := lt_min (coneGap4D_pos hη₀) (coneGap4D_pos hη₁)
  let K : ℕ := m * p
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let C_unif : ℝ := C * (2 + R_seg) ^ (m * M) * c₀ ^ (-(m * p : ℤ)) * (2 : ℝ) ^ N_sem * I_deg
  have hCu_nn : 0 ≤ C_unif := by dsimp [C_unif]; positivity
  let G : SchwartzMap (SpacetimeN (m + 1)) ℂ := rampDerivCLM m v F
  let q_sup : Seminorm ℂ (SchwartzMap (SpacetimeN (m + 1)) ℂ) :=
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
  have hcont_iter : ∀ r : ℕ, Continuous (fun u : ℝ ↦ q_sup (((rampDerivCLM m (ηu u)) ^ r) G)) := by
    intro r
    have hq_cont : Continuous q_sup := continuous_sup_schwartz_seminorm _
    have hiter : ∀ (k : ℕ) (H : SchwartzMap (SpacetimeN (m + 1)) ℂ),
        Continuous (fun u : ℝ ↦ ((rampDerivCLM m (ηu u)) ^ k) H) := by
      intro k
      induction k with
      | zero => intro H; simpa using continuous_const
      | succ k ih =>
        intro H
        have hstep : ∀ u : ℝ, ((rampDerivCLM m (ηu u)) ^ (k + 1)) H =
            ((1 - u : ℝ) : ℂ) • rampDerivCLM m η₀ (((rampDerivCLM m (ηu u)) ^ k) H) +
            (u : ℂ) • rampDerivCLM m η₁ (((rampDerivCLM m (ηu u)) ^ k) H) := by
          intro u; rw [pow_succ']; ext x
          have hrvec : rampShiftVec m ((1 - u) • η₀ + u • η₁) =
              (1 - u) • rampShiftVec m η₀ + u • rampShiftVec m η₁ := by
            ext j μ; dsimp [rampShiftVec]; ring
          change fderiv ℝ (((rampDerivCLM m (ηu u)) ^ k) H) x (rampShiftVec m ((1 - u) • η₀ + u • η₁)) = _
          rw [hrvec, map_add, map_smul, map_smul]; simp [Complex.real_smul]
        simp_rw [hstep]
        have hc1 : Continuous (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)) := by fun_prop
        have hc2 : Continuous (fun u : ℝ ↦ (u : ℂ)) := by fun_prop
        exact (hc1.smul ((rampDerivCLM m η₀).continuous.comp (ih H))).add
          (hc2.smul ((rampDerivCLM m η₁).continuous.comp (ih H)))
    exact hq_cont.comp (hiter r G)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_finsetSum (Finset.range (K + 2)) fun r _ ↦ hcont_iter r).continuousOn
  let M_G : ℝ := max 0 (∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u₀)) ^ r) G))
  have hMG_nn : 0 ≤ M_G := le_max_left _ _
  have hMG : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u)) ^ r) G) ≤ M_G :=
    fun u hu ↦ (hu₀ hu).trans (le_max_right _ _)
  have hηu_norm : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖ηu u‖ ≤ R₀ := fun u hu ↦ by
    calc ‖(1 - u) • η₀ + u • η₁‖ ≤ ‖(1 - u) • η₀‖ + ‖u • η₁‖ := norm_add_le _ _
      _ = (1 - u) * ‖η₀‖ + u * ‖η₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
      _ ≤ R₀ := by dsimp [R₀]; nlinarith [norm_nonneg η₀, norm_nonneg η₁, hu.1, hu.2]
  have hunif_G : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖tubePairing m T (ηu u) ε G‖ ≤ C_unif * M_G := by
    intro ε hε0 hε1 u hu
    have hηu_cone := coneGap4D_convex_ge_min hη₀ hη₁ hu.1 hu.2
    have hηu_mem := hηu_cone.1
    have hηu_gap : c₀ ≤ coneGap4D (ηu u) := hηu_cone.2
    have hnu := hηu_norm u hu
    have hs_R : ∀ {t : ℝ}, t < 3 / 2 → t * ‖ηu u‖ + 1 ≤ R_seg := fun {t} ht ↦ by
      dsimp [R_seg]; nlinarith [norm_nonneg (ηu u), norm_nonneg η₀, norm_nonneg η₁]
    have hf_ode : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 3 / 2 →
        HasDerivAt (fun s : ℝ ↦ tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ r) G))
          (-Complex.I * tubePairing m T (ηu u) t (((rampDerivCLM m (ηu u)) ^ (r + 1)) G)) t := by
      intro r t ht0 ht32; rw [pow_succ']
      exact hasDerivAt_tubePairing_boundedIm hT_holo hRs_pos hC hB hηu_mem ht0 (hs_R ht32) _
    have htay := ode_taylor_at_one
      (fun r t ↦ tubePairing m T (ηu u) t (((rampDerivCLM m (ηu u)) ^ r) G)) hf_ode hε0 hε1 K
    simp only [pow_zero, one_apply_eq_self] at htay
    rw [htay]
    have hCη_le : C * (2 + R_seg) ^ (m * M) * (coneGap4D (ηu u)) ^ (-(m * p : ℤ)) *
        (2 : ℝ) ^ N_sem * I_deg ≤ C_unif := by
      have h2 : (coneGap4D (ηu u)) ^ (-(m * p : ℤ)) ≤ c₀ ^ (-(m * p : ℤ)) := by
        have hmp_c : (m * p : ℤ) = ((m * p : ℕ) : ℤ) := by push_cast; rfl
        rw [hmp_c, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hc₀_pos _) (pow_le_pow_left₀ hc₀_pos.le hηu_gap _)
      dsimp [C_unif]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)) hI_nn
    have hsum_le : ‖∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing m T (ηu u) 1 (((rampDerivCLM m (ηu u)) ^ r) G)‖ ≤
        ∑ r ∈ Finset.range (K + 1), C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hε1)]
      have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr (Nat.one_le_cast.mpr (Nat.factorial_pos r))
      have h1e : (1 - ε) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hε1) (by linarith)
      have hpb := (norm_tubePairing_boundedIm_le hT_holo.continuousOn hRs_pos hC hB hηu_mem one_pos
        (by linarith [hs_R (show (1 : ℝ) < 3 / 2 by norm_num)]) (((rampDerivCLM m (ηu u)) ^ r) G)).2
      rw [one_zpow, mul_one] at hpb
      have hpb' := hpb.trans (mul_le_mul_of_nonneg_right hCη_le (apply_nonneg _ _))
      have hcoef : (1 / (Nat.factorial r : ℝ)) * (1 - ε) ^ r ≤ 1 :=
        (mul_le_mul hfac1 h1e (by positivity) zero_le_one).trans (by norm_num)
      exact (mul_le_mul hcoef hpb' (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hrem_le : ‖(Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
            tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ ≤
        C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial K : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K))).mpr (Nat.one_le_cast.mpr (Nat.factorial_pos K))
      have hint_le : ‖∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
            tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ ≤
          (C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)) * |1 - ε| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hε1] at hs
        have hs_pos : 0 < s := lt_trans hε0 hs.1
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        have hpb := (norm_tubePairing_boundedIm_le hT_holo.continuousOn hRs_pos hC hB hηu_mem hs_pos
          (by linarith [hs_R (show s < 3 / 2 by linarith [hs.2])])
          (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)).2
        have hpb' := hpb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCη_le (by positivity)) (apply_nonneg _ _))
        have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 := pow_zpow_neg_cancel hs_pos.ne' (m * p)
        calc (s - ε) ^ K * ‖tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖
            ≤ s ^ K * ‖tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) (by linarith) K) (norm_nonneg _)
          _ ≤ s ^ K * (C_unif * s ^ (-(m * p : ℤ)) * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)) :=
              mul_le_mul_of_nonneg_left hpb' (pow_nonneg hs_pos.le K)
          _ = C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by
              linear_combination C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) * hcancel
      have h1e_le : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hε1)]; linarith
      calc (1 / (Nat.factorial K : ℝ)) * ‖∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
            tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖
          ≤ 1 * ((C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)) * |1 - ε|) :=
            mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one
        _ ≤ C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by
            rw [one_mul]
            exact (mul_le_mul_of_nonneg_left h1e_le (mul_nonneg hCu_nn (apply_nonneg _ _))).trans (by rw [mul_one])
    calc ‖(∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                tubePairing m T (ηu u) 1 (((rampDerivCLM m (ηu u)) ^ r) G)) +
            (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
              ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
                tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖
        ≤ (∑ r ∈ Finset.range (K + 1), C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G)) +
            C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) :=
          (norm_add_le _ _).trans (add_le_add hsum_le hrem_le)
      _ = C_unif * ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u)) ^ r) G) := by
          conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      _ ≤ C_unif * M_G := mul_le_mul_of_nonneg_left (hMG u hu) hCu_nn
  have hdiff_bound : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ‖tubePairing m T η₁ ε F - tubePairing m T η₀ ε F‖ ≤ ε * (C_unif * M_G) := by
    intro ε hε0 hε1
    have hderiv_u : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ tubePairing m T (ηu t) ε F)
          (-Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε G) (Set.Icc 0 1) u := by
      intro u hu
      have hηu_mem := (coneGap4D_convex_ge_min hη₀ hη₁ hu.1 hu.2).1
      have hnu := hηu_norm u hu
      have hd0 := hasDerivAt_tubePairing_dir_boundedIm hT_holo hRs_pos hC hB hηu_mem v hε0
        (by dsimp [R_seg]; nlinarith [norm_nonneg (ηu u), norm_nonneg η₀, norm_nonneg η₁]) F
      have hshift : (fun t : ℝ ↦ tubePairing m T (ηu t) ε F) =
          fun t : ℝ ↦ tubePairing m T (ηu u + (t - u) • v) ε F := by
        funext t; congr 2; ext μ; dsimp [ηu, v]; ring
      rw [hshift]
      have hd0' : HasDerivAt (fun t : ℝ ↦ tubePairing m T (ηu u + t • v) ε F)
          (-Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε G) (u - u) := by
        simpa [sub_self] using hd0
      have hsub_u : HasDerivAt (fun t : ℝ ↦ t - u) 1 u := (hasDerivAt_id' u).sub_const u
      have hcomp := HasDerivAt.scomp
        (g₁ := fun t : ℝ ↦ tubePairing m T (ηu u + t • v) ε F)
        (h := fun t : ℝ ↦ t - u) u hd0' hsub_u
      dsimp only [Function.comp_def] at hcomp
      rw [one_smul] at hcomp
      exact hcomp.hasDerivWithinAt
    have hnorm_d : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖-Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε G‖ ≤ ε * (C_unif * M_G) := by
      intro u hu
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left (hunif_G hε0 hε1 u hu) hε0.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_u hnorm_d (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    have h1 : ηu 1 = η₁ := by ext μ; simp [ηu]
    have h0 : ηu 0 = η₀ := by ext μ; simp [ηu]
    rwa [h1, h0, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
  have hdiff_tend : Tendsto (fun ε : ℝ ↦ tubePairing m T η₁ ε F - tubePairing m T η₀ ε F)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hzero : Tendsto (fun ε : ℝ ↦ ε * (C_unif * M_G)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε * (C_unif * M_G)) := by fun_prop
      simpa using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
        fun x hx ↦ ⟨hx.2, hx.1⟩
    exact squeeze_zero_norm' (eventually_of_mem hmem fun ε hε ↦ hdiff_bound hε.1 hε.2.le) hzero
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff_tend)

/-- **UNCONDITIONAL WIGHTMAN BOUNDARY DISTRIBUTIONS `wightmanOfOffDiag` (`TL2b`):**
    Constructed directly from `OffDiagLimitLaws C₀ S` (`1 ≤ C₀`), `O(4)` invariance `ho4`, and
    reality `hreal` with zero open hypotheses. -/
def wightmanOfOffDiag
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0) :
    ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  | 0 => lebesgueTD 0
  | m + 1 =>
      boundedImBoundaryWightman (tubeKernel hC₀ hlaws ho4 hreal m)
        (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m)
        (tubeKernel_hasBoundedImTubePolyBound hC₀ hlaws ho4 hreal m)
        timeAxisEta timeAxisEta_mem_forwardCone4D

theorem wightmanOfOffDiag_zero
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (F : SchwartzMap (SpacetimeN 0) ℂ) :
    wightmanOfOffDiag hC₀ hlaws ho4 hreal 0 F = F 0 :=
  lebesgue_zero_apply F

theorem wightmanOfOffDiag_boundary
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (m : ℕ) {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1),
        F x * tubeKernel hC₀ hlaws ho4 hreal m (minkowskiTubeDiff m η ε x))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1) F)) := by
  let T := tubeKernel hC₀ hlaws ho4 hreal m
  let hTh := tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m
  let hTp := tubeKernel_hasBoundedImTubePolyBound hC₀ hlaws ho4 hreal m
  change Tendsto (fun ε : ℝ ↦ tubePairing m T η ε F) _
    (𝓝 (boundedImBoundaryWightman T hTh hTp timeAxisEta timeAxisEta_mem_forwardCone4D F))
  rw [← boundedImBoundaryWightman_indep_eta T hTh hTp timeAxisEta η timeAxisEta_mem_forwardCone4D hη]
  exact tendsto_boundedIm_boundary T hTh hTp η hη F

theorem wightmanOfOffDiag_shift
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    wightmanOfOffDiag hC₀ hlaws ho4 hreal n (schwartzShiftN n a F) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal n F := by
  rcases n with _ | m
  · exact lebesgue_shift_invariant 0 a F
  · have hL := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m timeAxisEta_mem_forwardCone4D
      (schwartzShiftN (m + 1) a F)
    have hR := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m timeAxisEta_mem_forwardCone4D F
    have heq : ∀ ε : ℝ,
        (∫ x : SpacetimeN (m + 1),
          (schwartzShiftN (m + 1) a F) x *
            tubeKernel hC₀ hlaws ho4 hreal m (minkowskiTubeDiff m timeAxisEta ε x)) =
        ∫ x : SpacetimeN (m + 1),
          F x * tubeKernel hC₀ hlaws ho4 hreal m (minkowskiTubeDiff m timeAxisEta ε x) := by
      intro ε
      let aN : SpacetimeN (m + 1) := fun _ ↦ a
      have hc := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
        (fun y : SpacetimeN (m + 1) ↦
          (schwartzShiftN (m + 1) a F) y *
            tubeKernel hC₀ hlaws ho4 hreal m (minkowskiTubeDiff m timeAxisEta ε y)) aN
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hF : (schwartzShiftN (m + 1) a F) (x + aN) = F x := by
        change F ((x + aN) - aN) = F x; rw [add_sub_cancel_right]
      have hdiff : minkowskiTubeDiff m timeAxisEta ε (x + aN) =
          minkowskiTubeDiff m timeAxisEta ε x := by
        ext j μ; dsimp [minkowskiTubeDiff, aN]; push_cast; ring
      rw [hF, hdiff]
    simp_rw [heq] at hL
    exact tendsto_nhds_unique hL hR

theorem tubeKernel_lorentz_invariant
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (m : ℕ) (Λ : ProperOrthochronousLorentz4) {ζ : Fin m → Fin 4 → ℂ}
    (hζ : ζ ∈ ForwardTubeSet m) :
    tubeKernel hC₀ hlaws ho4 hreal m (lorentzTubeAct m Λ ζ) =
      tubeKernel hC₀ hlaws ho4 hreal m ζ :=
  tubeFn_lorentz_of_schwinger_bridge
    (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m)
    (ho4 (m + 1))
    (fun F hord ↦ (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal m F hord).2)
    Λ hζ

theorem wightmanOfOffDiag_lorentz
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    wightmanOfOffDiag hC₀ hlaws ho4 hreal n (schwartzLorentzN n Λ F) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal n F := by
  rcases n with _ | m
  · have h0 : schwartzLorentzN 0 Λ F = F := by
      ext x; exact congrArg F (Subsingleton.elim (lorentzEquivN 0 Λ x) x)
    rw [h0]
  · exact wightman_lorentz_of_tube_lorentz
      (fun Λ' _ hζ ↦ tubeKernel_lorentz_invariant hC₀ hlaws ho4 hreal m Λ' hζ)
      (fun η hη G ↦ wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m hη G)
      Λ F


/-! ### Section 2c. Rectangular Two-Parameter Boundary Convergence `(δ, ε) → (0⁺, 0⁺)` (`TL2c`) -/

/-- Active-slot imaginary-direction tuple (`η` in slot `i₀`, `0` in spectator slots `j ≠ i₀`). -/
def actSlotVec (m : ℕ) (i₀ : Fin m) (η : Spacetime4) : Fin m → Spacetime4 :=
  fun j ↦ if j = i₀ then η else 0

/-- Spectator-slot imaginary-direction tuple (`0` in slot `i₀`, `η` in spectator slots `j ≠ i₀`). -/
def specSlotVec (m : ℕ) (i₀ : Fin m) (η : Spacetime4) : Fin m → Spacetime4 :=
  fun j ↦ if j = i₀ then 0 else η

/-- Two-parameter imaginary vector tuple `Y_{δ, ε}(j) = (if j = i₀ then ε else δ) • η`. -/
def twoParamIm (m : ℕ) (i₀ : Fin m) (η : Spacetime4) (δ ε : ℝ) : Fin m → Spacetime4 :=
  fun j ↦ (if j = i₀ then ε else δ) • η

/-- Two-parameter forward-tube Schwartz pairing `∫ x, F x * T (genTubeDiff m (twoParamIm m i₀ η δ ε) x)`. -/
def twoParamPairing (m : ℕ) (i₀ : Fin m) (T : (Fin m → Fin 4 → ℂ) → ℂ) (η : Spacetime4)
    (δ ε : ℝ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) : ℂ :=
  genTubePairing m T (twoParamIm m i₀ η δ ε) F

lemma twoParamPairing_diag_eq (m : ℕ) (i₀ : Fin m) (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (η : Spacetime4) (ε : ℝ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    twoParamPairing m i₀ T η ε ε F = tubePairing m T η ε F := by
  unfold twoParamPairing
  have him : twoParamIm m i₀ η ε ε = fun _ ↦ ε • η := by
    ext j μ; dsimp [twoParamIm]; split_ifs <;> rfl
  rw [him, genTubePairing_const_eq]

private lemma twoParamIm_mem_and_norm {m : ℕ} (i₀ : Fin m) {η : Spacetime4}
    (hη : η ∈ ForwardCone4D) {δ ε R : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hδR : δ * ‖η‖ + 1 ≤ R) (hεR : ε * ‖η‖ + 1 ≤ R) :
    (∀ j : Fin m, twoParamIm m i₀ η δ ε j ∈ ForwardCone4D) ∧
    (∀ j : Fin m, ‖twoParamIm m i₀ η δ ε j‖ + 1 ≤ R) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp [twoParamIm]
    split_ifs with hj
    · refine ⟨mul_pos hε0 hη.1, ?_⟩
      have : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; dsimp; ring
      rw [this]; exact mul_pos (sq_pos_of_pos hε0) hη.2
    · refine ⟨mul_pos hδ0 hη.1, ?_⟩
      have : minkowskiSq4 (δ • η) = δ ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; dsimp; ring
      rw [this]; exact mul_pos (sq_pos_of_pos hδ0) hη.2
  · dsimp [twoParamIm]
    split_ifs with hj
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; exact hεR
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]; exact hδR

private lemma hasDerivAt_twoParamPairing_spec {m : ℕ} (i₀ : Fin m) {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hδR : δ * ‖η‖ + 1 ≤ R) (hεR : ε * ‖η‖ + 1 ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun u : ℝ ↦ twoParamPairing m i₀ T η u ε F)
      (-Complex.I * twoParamPairing m i₀ T η δ ε (cumDerivCLM m (specSlotVec m i₀ η) F)) δ := by
  have hm := twoParamIm_mem_and_norm i₀ hη hδ0 hε0 hδR hεR
  have hd0 := hasDerivAt_genTubePairing hT_holo hR hC hB hm.1 hm.2 (specSlotVec m i₀ η) F
  have heq : (fun u : ℝ ↦ twoParamPairing m i₀ T η u ε F) =
      fun u : ℝ ↦ genTubePairing m T
        (fun j ↦ twoParamIm m i₀ η δ ε j + (u - δ) • specSlotVec m i₀ η j) F := by
    funext u; unfold twoParamPairing; congr 2; ext j μ
    dsimp [twoParamIm, specSlotVec]
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj]; ring
  rw [heq]
  have hd0' : HasDerivAt
      (fun s : ℝ ↦ genTubePairing m T
        (fun j ↦ twoParamIm m i₀ η δ ε j + s • specSlotVec m i₀ η j) F)
      (-Complex.I * twoParamPairing m i₀ T η δ ε (cumDerivCLM m (specSlotVec m i₀ η) F))
      (δ - δ) := by
    simpa [sub_self, twoParamPairing] using hd0
  have hsub : HasDerivAt (fun u : ℝ ↦ u - δ) 1 δ := (hasDerivAt_id' δ).sub_const δ
  have hcomp := HasDerivAt.scomp
    (g₁ := fun s : ℝ ↦ genTubePairing m T
      (fun j ↦ twoParamIm m i₀ η δ ε j + s • specSlotVec m i₀ η j) F)
    (h := fun u : ℝ ↦ u - δ) δ hd0' hsub
  dsimp only [Function.comp_def] at hcomp
  rwa [one_smul] at hcomp

private lemma hasDerivAt_twoParamPairing_act {m : ℕ} (i₀ : Fin m) {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hδR : δ * ‖η‖ + 1 ≤ R) (hεR : ε * ‖η‖ + 1 ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun v : ℝ ↦ twoParamPairing m i₀ T η δ v F)
      (-Complex.I * twoParamPairing m i₀ T η δ ε (cumDerivCLM m (actSlotVec m i₀ η) F)) ε := by
  have hm := twoParamIm_mem_and_norm i₀ hη hδ0 hε0 hδR hεR
  have hd0 := hasDerivAt_genTubePairing hT_holo hR hC hB hm.1 hm.2 (actSlotVec m i₀ η) F
  have heq : (fun v : ℝ ↦ twoParamPairing m i₀ T η δ v F) =
      fun v : ℝ ↦ genTubePairing m T
        (fun j ↦ twoParamIm m i₀ η δ ε j + (v - ε) • actSlotVec m i₀ η j) F := by
    funext v; unfold twoParamPairing; congr 2; ext j μ
    dsimp [twoParamIm, actSlotVec]
    by_cases hj : j = i₀
    · simp [hj]; ring
    · simp [hj]
  rw [heq]
  have hd0' : HasDerivAt
      (fun s : ℝ ↦ genTubePairing m T
        (fun j ↦ twoParamIm m i₀ η δ ε j + s • actSlotVec m i₀ η j) F)
      (-Complex.I * twoParamPairing m i₀ T η δ ε (cumDerivCLM m (actSlotVec m i₀ η) F))
      (ε - ε) := by
    simpa [sub_self, twoParamPairing] using hd0
  have hsub : HasDerivAt (fun v : ℝ ↦ v - ε) 1 ε := (hasDerivAt_id' ε).sub_const ε
  have hcomp := HasDerivAt.scomp
    (g₁ := fun s : ℝ ↦ genTubePairing m T
      (fun j ↦ twoParamIm m i₀ η δ ε j + s • actSlotVec m i₀ η j) F)
    (h := fun v : ℝ ↦ v - ε) ε hd0' hsub
  dsimp only [Function.comp_def] at hcomp
  rwa [one_smul] at hcomp

private lemma norm_twoParamPairing_le {m : ℕ} (i₀ : Fin m) {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m, (∀ j : Fin m, ‖imVec4 (ζ j)‖ ≤ R) →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hδR : δ * ‖η‖ + 1 ≤ R) (hεR : ε * ‖η‖ + 1 ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    let deg : ℕ := 4 * (m + 1) + 1
    let N_sem : ℕ := deg + m * M
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    Integrable (fun x : SpacetimeN (m + 1) ↦ F x * T (genTubeDiff m (twoParamIm m i₀ η δ ε) x)) volume ∧
      ‖twoParamPairing m i₀ T η δ ε F‖ ≤
        (C * (2 + R) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ N_sem * I_deg) *
          δ ^ (-(m * p : ℤ)) * ε ^ (-(p : ℤ)) *
          (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
  intro deg N_sem I_deg
  have hm := twoParamIm_mem_and_norm i₀ hη hδ0 hε0 hδR hεR
  have h := integrable_and_norm_genTubePairing_le hT_cont hR hC hB hm.1
    (fun j ↦ by linarith [hm.2 j]) F
  refine ⟨h.1, h.2.trans ?_⟩
  have hgap_η : 0 < coneGap4D η := coneGap4D_pos hη
  have hδ_inv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have hprod_le : (∏ j : Fin m, (coneGap4D (twoParamIm m i₀ η δ ε j)) ^ (-(p : ℤ))) ≤
      (coneGap4D η) ^ (-(m * p : ℤ)) * δ ^ (-(m * p : ℤ)) * ε ^ (-(p : ℤ)) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin m ↦ (coneGap4D (twoParamIm m i₀ η δ ε j)) ^ (-(p : ℤ))) (Finset.mem_univ i₀)]
    have hi₀ : (coneGap4D (twoParamIm m i₀ η δ ε i₀)) ^ (-(p : ℤ)) =
        (coneGap4D η) ^ (-(p : ℤ)) * ε ^ (-(p : ℤ)) := by
      dsimp [twoParamIm]
      simp only [↓reduceIte]
      rw [coneGap4D_pos_smul hε0.le, mul_comm ε (coneGap4D η), mul_zpow]
    have herase : (∏ j ∈ Finset.univ.erase i₀, (coneGap4D (twoParamIm m i₀ η δ ε j)) ^ (-(p : ℤ))) =
        ((coneGap4D η) ^ (-(p : ℤ))) ^ (Finset.univ.erase i₀).card *
          ((δ⁻¹) ^ p) ^ (Finset.univ.erase i₀).card := by
      have hcongr : ∀ j ∈ Finset.univ.erase i₀,
          (coneGap4D (twoParamIm m i₀ η δ ε j)) ^ (-(p : ℤ)) =
            (coneGap4D η) ^ (-(p : ℤ)) * (δ⁻¹) ^ p := by
        intro j hj
        have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        dsimp [twoParamIm]
        simp only [hj_ne, ↓reduceIte]
        rw [coneGap4D_pos_smul hδ0.le, mul_comm δ (coneGap4D η), mul_zpow,
          zpow_neg δ, zpow_natCast, inv_pow]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hcard_eq : 1 + (Finset.univ.erase i₀).card = m := by
      have := Finset.card_erase_of_mem (Finset.mem_univ i₀)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i₀))
      omega
    have hcard_le : p * (Finset.univ.erase i₀).card ≤ m * p := by
      calc p * (Finset.univ.erase i₀).card ≤ p * m := Nat.mul_le_mul_left p (by omega)
        _ = m * p := mul_comm p m
    have hδ_pow : ((δ⁻¹) ^ p) ^ (Finset.univ.erase i₀).card ≤ δ ^ (-(m * p : ℤ)) := by
      rw [← pow_mul]
      have h1 : (δ⁻¹) ^ (p * (Finset.univ.erase i₀).card) ≤ (δ⁻¹) ^ (m * p) :=
        pow_le_pow_right₀ hδ_inv1 hcard_le
      have h2 : (δ⁻¹) ^ (m * p) = δ ^ (-(m * p : ℤ)) := by
        have hmp_c : (m * p : ℤ) = ((m * p : ℕ) : ℤ) := by push_cast; rfl
        rw [hmp_c, zpow_neg, zpow_natCast, inv_pow]
      rwa [h2] at h1
    have hη_pow : (coneGap4D η) ^ (-(p : ℤ)) *
        ((coneGap4D η) ^ (-(p : ℤ))) ^ (Finset.univ.erase i₀).card =
        (coneGap4D η) ^ (-(m * p : ℤ)) := by
      have h_inv : ∀ k : ℕ, (coneGap4D η) ^ (-(k : ℤ)) = ((coneGap4D η)⁻¹) ^ k := fun k ↦ by
        rw [zpow_neg, zpow_natCast, inv_pow]
      have hmp_c : (m * p : ℤ) = ((m * p : ℕ) : ℤ) := by push_cast; rfl
      rw [hmp_c, h_inv p, h_inv (m * p), ← pow_mul, ← pow_add]
      congr 1
      calc p + p * (Finset.univ.erase i₀).card
          = p * (1 + (Finset.univ.erase i₀).card) := by ring
        _ = m * p := by rw [hcard_eq, mul_comm]
    rw [hi₀, herase]
    calc ((coneGap4D η) ^ (-(p : ℤ)) * ε ^ (-(p : ℤ))) *
          (((coneGap4D η) ^ (-(p : ℤ))) ^ (Finset.univ.erase i₀).card *
            ((δ⁻¹) ^ p) ^ (Finset.univ.erase i₀).card)
        = ((coneGap4D η) ^ (-(p : ℤ)) *
            ((coneGap4D η) ^ (-(p : ℤ))) ^ (Finset.univ.erase i₀).card) *
          (((δ⁻¹) ^ p) ^ (Finset.univ.erase i₀).card) * ε ^ (-(p : ℤ)) := by ring
      _ = (coneGap4D η) ^ (-(m * p : ℤ)) *
          (((δ⁻¹) ^ p) ^ (Finset.univ.erase i₀).card) * ε ^ (-(p : ℤ)) := by rw [hη_pow]
      _ ≤ (coneGap4D η) ^ (-(m * p : ℤ)) * δ ^ (-(m * p : ℤ)) * ε ^ (-(p : ℤ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδ_pow (by positivity)) (by positivity)
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hpre_nn : 0 ≤ C * (2 + R) ^ (m * M) * (2 : ℝ) ^ N_sem * I_deg := by positivity
  calc (C * (2 + R) ^ (m * M) * (2 : ℝ) ^ N_sem * I_deg) *
        (∏ j : Fin m, (coneGap4D (twoParamIm m i₀ η δ ε j)) ^ (-(p : ℤ))) *
        (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
      ≤ (C * (2 + R) ^ (m * M) * (2 : ℝ) ^ N_sem * I_deg) *
        ((coneGap4D η) ^ (-(m * p : ℤ)) * δ ^ (-(m * p : ℤ)) * ε ^ (-(p : ℤ))) *
        (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hpre_nn) (apply_nonneg _ _)
    _ = (C * (2 + R) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ N_sem * I_deg) *
          δ ^ (-(m * p : ℤ)) * ε ^ (-(p : ℤ)) *
          (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by ring

/-- **RECTANGULAR TWO-PARAMETER BOUNDARY CONVERGENCE & SEMINORM BOUND (`TL2c`):**
    1. As `(δ, ε) → (0⁺, 0⁺)` on `(nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0))`,
       `twoParamPairing m i₀ T η δ ε F` converges to `boundedImBoundaryWightman T hT_holo hT_poly η hη F`.
    2. Moreover, there exist `(N_sem, K₁, K₂, C_2)` independent of `F` such that
       `‖boundedImBoundaryWightman T hT_holo hT_poly η hη F‖ ≤
         C_2 * ∑ q ∈ range (K₁ + 2), ∑ r ∈ range (K₂ + 2), q_sup ((D_act ^ r) ((D_spec ^ q) F))`,
       with `D_spec` strictly INSIDE `D_act` (zero directional-derivative commutation needed!). -/
theorem twoParamPairing_tendsto_and_bound {m : ℕ} (i₀ : Fin m)
    (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasBoundedImTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D) :
    (∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Tendsto (fun p : ℝ × ℝ ↦ twoParamPairing m i₀ T η p.1 p.2 F)
        ((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
        (𝓝 (boundedImBoundaryWightman T hT_holo hT_poly η hη F))) ∧
    (∃ (N_sem K₁ K₂ : ℕ) (C₂ : ℝ), 0 ≤ C₂ ∧
      ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
        ‖boundedImBoundaryWightman T hT_holo hT_poly η hη F‖ ≤
          C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
            (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
              (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
              (((cumDerivCLM m (actSlotVec m i₀ η)) ^ r)
                (((cumDerivCLM m (specSlotVec m i₀ η)) ^ q) F))) := by
  let R_η : ℝ := 4 * (1 + ‖η‖)
  have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly R_η hR_pos
  let K₁ : ℕ := m * p
  let K₂ : ℕ := p
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  let C₂ : ℝ := C * (2 + R_η) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
    (2 : ℝ) ^ N_sem * I_deg
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let q_sup : Seminorm ℂ (SchwartzMap (SpacetimeN (m + 1)) ℂ) :=
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
  let D_spec := cumDerivCLM m (specSlotVec m i₀ η)
  let D_act := cumDerivCLM m (actSlotVec m i₀ η)
  have hs_le_R : ∀ {s : ℝ}, s < 3 / 2 → s * ‖η‖ + 1 ≤ R_η := fun {s} hs ↦ by
    dsimp [R_η]; nlinarith [norm_nonneg η]
  -- Step 1: For fixed `s ∈ (0, 1]` and any `H`, `ε → 0⁺` limit + uniform bound in `(s, ε) ∈ (0, 1]^2`
  have h_act_step : ∀ (H : SchwartzMap (SpacetimeN (m + 1)) ℂ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1),
      (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        s ^ K₁ * ‖twoParamPairing m i₀ T η s ε H‖ ≤
          C₂ * ∑ r ∈ Finset.range (K₂ + 2), q_sup ((D_act ^ r) H)) ∧
      (∃ L₁ : ℂ, Tendsto (fun ε : ℝ ↦ twoParamPairing m i₀ T η s ε H)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 L₁) ∧
        Continuous (fun t : ℝ ↦ if h : t ∈ Set.Ioc (0 : ℝ) 1 then
          twoParamPairing m i₀ T η s t H else 0) = Continuous (fun t : ℝ ↦ if h : t ∈ Set.Ioc (0 : ℝ) 1 then
          twoParamPairing m i₀ T η s t H else 0)) := by
    intro H s hs0 hs1
    have hf_ode : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 3 / 2 →
        HasDerivAt (fun v : ℝ ↦ twoParamPairing m i₀ T η s v ((D_act ^ r) H))
          (-Complex.I * twoParamPairing m i₀ T η s t ((D_act ^ (r + 1)) H)) t := by
      intro r t ht0 ht32; rw [pow_succ']
      exact hasDerivAt_twoParamPairing_act i₀ hT_holo hR_pos hC hB hη hs0 ht0
        (hs_le_R (by linarith)) (hs_le_R ht32) _
    have hs_cancel : s ^ K₁ * s ^ (-(m * p : ℤ)) = 1 := pow_zpow_neg_cancel hs0.ne' (m * p)
    refine ⟨fun {ε} hε0 hε1 ↦ ?_, ?_⟩
    · have htay := ode_taylor_at_one
        (fun r t ↦ twoParamPairing m i₀ T η s t ((D_act ^ r) H)) hf_ode hε0 hε1 K₂
      simp only [pow_zero, one_apply_eq_self] at htay
      rw [htay]
      have hsum_le : s ^ K₁ * ‖∑ r ∈ Finset.range (K₂ + 1),
            (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
              twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)‖ ≤
          ∑ r ∈ Finset.range (K₂ + 1), C₂ * q_sup ((D_act ^ r) H) := by
        calc s ^ K₁ * ‖∑ r ∈ Finset.range (K₂ + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)‖
            ≤ s ^ K₁ * ∑ r ∈ Finset.range (K₂ + 1),
                ‖(Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                  twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hs0.le K₁)
          _ = ∑ r ∈ Finset.range (K₂ + 1), s ^ K₁ *
                ‖(Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                  twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)‖ := Finset.mul_sum _ _ _
          _ ≤ ∑ r ∈ Finset.range (K₂ + 1), C₂ * q_sup ((D_act ^ r) H) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
                Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr hε1)]
              have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 :=
                (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr
                  (Nat.one_le_cast.mpr (Nat.factorial_pos r))
              have h1e : (1 - ε) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hε1) (by linarith)
              have hcoef : (1 / (Nat.factorial r : ℝ)) * (1 - ε) ^ r ≤ 1 :=
                (mul_le_mul hfac1 h1e (by positivity) zero_le_one).trans (by norm_num)
              have hpb := (norm_twoParamPairing_le i₀ hT_holo.continuousOn hR_pos hC hB hη
                hs0 hs1 one_pos (hs_le_R (by linarith))
                (hs_le_R (show (1 : ℝ) < 3 / 2 by norm_num)) ((D_act ^ r) H)).2
              rw [one_zpow, mul_one] at hpb
              calc s ^ K₁ * ((1 / (Nat.factorial r : ℝ) * (1 - ε) ^ r) *
                    ‖twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)‖)
                  ≤ s ^ K₁ * (1 * (C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ r) H))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hcoef hpb (norm_nonneg _) zero_le_one) (pow_nonneg hs0.le K₁)
                _ = C₂ * q_sup ((D_act ^ r) H) := by
                    linear_combination C₂ * q_sup ((D_act ^ r) H) * hs_cancel
      have hrem_le : s ^ K₁ * ‖(Complex.I ^ (K₂ + 1) / (Nat.factorial K₂ : ℂ)) *
            ∫ t in ε..1, ((t - ε : ℝ) : ℂ) ^ K₂ *
              twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖ ≤
          C₂ * q_sup ((D_act ^ (K₂ + 1)) H) := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
        have hfac1 : (1 : ℝ) / (Nat.factorial K₂ : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K₂))).mpr
            (Nat.one_le_cast.mpr (Nat.factorial_pos K₂))
        have hint_le : ‖∫ t in ε..1, ((t - ε : ℝ) : ℂ) ^ K₂ *
              twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖ ≤
            (C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H)) * |1 - ε| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Set.uIoc_of_le hε1] at ht
          have ht_pos : 0 < t := lt_trans hε0 ht.1
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          have hpb := (norm_twoParamPairing_le i₀ hT_holo.continuousOn hR_pos hC hB hη
            hs0 hs1 ht_pos (hs_le_R (by linarith))
            (hs_le_R (by linarith [ht.2])) ((D_act ^ (K₂ + 1)) H)).2
          have ht_cancel : t ^ K₂ * t ^ (-(p : ℤ)) = 1 := pow_zpow_neg_cancel ht_pos.ne' p
          calc (t - ε) ^ K₂ * ‖twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖
              ≤ t ^ K₂ * ‖twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖ :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (sub_nonneg.mpr ht.1.le) (by linarith) K₂) (norm_nonneg _)
            _ ≤ t ^ K₂ * (C₂ * s ^ (-(m * p : ℤ)) * t ^ (-(p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H)) :=
                mul_le_mul_of_nonneg_left hpb (pow_nonneg ht_pos.le K₂)
            _ = C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H) := by
                linear_combination (C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H)) * ht_cancel
        have h1e_le : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hε1)]; linarith
        have hB_nn : 0 ≤ C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H) := by
          have : 0 ≤ q_sup ((D_act ^ (K₂ + 1)) H) := apply_nonneg _ _
          positivity
        calc s ^ K₁ * (1 / (Nat.factorial K₂ : ℝ) *
              ‖∫ t in ε..1, ((t - ε : ℝ) : ℂ) ^ K₂ *
                twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖)
            ≤ s ^ K₁ * (1 * ((C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H)) * |1 - ε|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one)
                (pow_nonneg hs0.le K₁)
          _ ≤ s ^ K₁ * (C₂ * s ^ (-(m * p : ℤ)) * q_sup ((D_act ^ (K₂ + 1)) H) * 1) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1e_le hB_nn)
                (pow_nonneg hs0.le K₁)
          _ = C₂ * q_sup ((D_act ^ (K₂ + 1)) H) := by
              linear_combination C₂ * q_sup ((D_act ^ (K₂ + 1)) H) * hs_cancel
      calc s ^ K₁ * ‖(∑ r ∈ Finset.range (K₂ + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)) +
            (Complex.I ^ (K₂ + 1) / (Nat.factorial K₂ : ℂ)) *
              ∫ t in ε..1, ((t - ε : ℝ) : ℂ) ^ K₂ *
                twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖
          ≤ s ^ K₁ * ‖∑ r ∈ Finset.range (K₂ + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)‖ +
            s ^ K₁ * ‖(Complex.I ^ (K₂ + 1) / (Nat.factorial K₂ : ℂ)) *
              ∫ t in ε..1, ((t - ε : ℝ) : ℂ) ^ K₂ *
                twoParamPairing m i₀ T η s t ((D_act ^ (K₂ + 1)) H)‖ := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hs0.le K₁)
        _ ≤ (∑ r ∈ Finset.range (K₂ + 1), C₂ * q_sup ((D_act ^ r) H)) +
              C₂ * q_sup ((D_act ^ (K₂ + 1)) H) := add_le_add hsum_le hrem_le
        _ = C₂ * ∑ r ∈ Finset.range (K₂ + 2), q_sup ((D_act ^ r) H) := by
            conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    · let G_act := (D_act ^ (K₂ + 1)) H
      let dom_t : ℝ := C₂ * s ^ (-(m * p : ℤ)) * q_sup G_act
      have hdom_nn : 0 ≤ dom_t := by
        have : 0 ≤ q_sup G_act := apply_nonneg _ _
        dsimp [dom_t]; positivity
      let L₁ : ℂ :=
        (∑ r ∈ Finset.range (K₂ + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) *
            twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)) +
        (Complex.I ^ (K₂ + 1) / (Nat.factorial K₂ : ℂ)) *
          ∫ t in Set.Ioc (0 : ℝ) 1, ((t : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act
      refine ⟨L₁, ?_, rfl⟩
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          twoParamPairing m i₀ T η s ε H =
            (∑ r ∈ Finset.range (K₂ + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)) +
            (Complex.I ^ (K₂ + 1) / (Nat.factorial K₂ : ℂ)) *
              ∫ t in Set.Ioc (0 : ℝ) 1,
                Set.indicator (Set.Ioc ε 1)
                  (fun t ↦ ((t - ε : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act) t := by
        have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
            fun x hx ↦ ⟨hx.2, hx.1⟩
        refine eventually_of_mem hmem fun ε hε ↦ ?_
        have htay := ode_taylor_at_one
          (fun r t ↦ twoParamPairing m i₀ T η s t ((D_act ^ r) H)) hf_ode hε.1 hε.2.le K₂
        simp only [pow_zero, one_apply_eq_self] at htay
        rw [htay]; congr 2
        rw [intervalIntegral.integral_of_le hε.2.le]
        have hsub : Set.Ioc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦ ⟨lt_trans hε.1 ht.1, ht.2⟩
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hsum_t : Tendsto (fun ε : ℝ ↦
          ∑ r ∈ Finset.range (K₂ + 1),
            (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
              twoParamPairing m i₀ T η s 1 ((D_act ^ r) H))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (∑ r ∈ Finset.range (K₂ + 1),
            (Complex.I ^ r / (Nat.factorial r : ℂ)) *
              twoParamPairing m i₀ T η s 1 ((D_act ^ r) H))) := by
        have hc : Continuous (fun ε : ℝ ↦
            ∑ r ∈ Finset.range (K₂ + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                twoParamPairing m i₀ T η s 1 ((D_act ^ r) H)) :=
          continuous_finsetSum _ fun r _ ↦ by fun_prop
        simpa only [sub_zero, Complex.ofReal_one, one_pow, mul_one] using
          hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
      have hint_t : Tendsto (fun ε : ℝ ↦
          ∫ t in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc ε 1)
              (fun t ↦ ((t - ε : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act) t)
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, ((t : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ dom_t)
          ?_ ?_ (integrableOn_const (by simp)) ?_
        · refine eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
          have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
          have hcont_on : ContinuousOn (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act)
              (Set.Ioc ε 1) := by
            intro t ht
            have ht_pos : 0 < t := lt_trans hε_pos ht.1
            have hc1 : ContinuousAt (fun v : ℝ ↦ ((v - ε : ℝ) : ℂ) ^ K₂) t := by fun_prop
            have hc2 : ContinuousAt (fun v : ℝ ↦ twoParamPairing m i₀ T η s v G_act) t :=
              (hasDerivAt_twoParamPairing_act i₀ hT_holo hR_pos hC hB hη hs0 ht_pos
                (hs_le_R (by linarith)) (hs_le_R (by linarith [ht.2])) G_act).continuousAt
            exact (hc1.mul hc2).continuousWithinAt
          rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc]
          exact (hcont_on.aestronglyMeasurable measurableSet_Ioc).mono_measure
            (Measure.restrict_mono Set.inter_subset_left le_rfl)
        · refine eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
          have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
          by_cases hte : t ∈ Set.Ioc ε 1
          · rw [Set.indicator_of_mem hte, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hte.1])]
            have hpb := (norm_twoParamPairing_le i₀ hT_holo.continuousOn hR_pos hC hB hη
              hs0 hs1 ht.1 (hs_le_R (by linarith)) (hs_le_R (by linarith [ht.2])) G_act).2
            have ht_cancel : t ^ K₂ * t ^ (-(p : ℤ)) = 1 := pow_zpow_neg_cancel ht.1.ne' p
            calc (t - ε) ^ K₂ * ‖twoParamPairing m i₀ T η s t G_act‖
                ≤ t ^ K₂ * ‖twoParamPairing m i₀ T η s t G_act‖ :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by linarith [hte.1]) (by linarith [hε_pos]) K₂) (norm_nonneg _)
              _ ≤ t ^ K₂ * (C₂ * s ^ (-(m * p : ℤ)) * t ^ (-(p : ℤ)) * q_sup G_act) :=
                  mul_le_mul_of_nonneg_left hpb (pow_nonneg ht.1.le K₂)
              _ = dom_t := by
                  dsimp [dom_t]; linear_combination dom_t * ht_cancel
          · rw [Set.indicator_of_notMem hte, norm_zero]; exact hdom_nn
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
          have hev_t : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              Set.indicator (Set.Ioc ε 1)
                (fun v ↦ ((v - ε : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s v G_act) t =
                ((t - ε : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act :=
            eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht.1)) fun ε hε ↦
              Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨Set.mem_Iio.mp hε, ht.2⟩) _
          refine Tendsto.congr' (hev_t.mono fun _ h ↦ h.symm) ?_
          have hc : Continuous (fun ε : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ K₂ * twoParamPairing m i₀ T η s t G_act) := by
            fun_prop
          simpa only [sub_zero] using
            hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
      exact hsum_t.add (hint_t.const_mul _)
  -- Step 2: Uniform rectangular bound on `twoParamPairing m i₀ T η δ ε F` for `(δ, ε) ∈ (0, 1]^2`
  have h_rect_bd : ∀ (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) {δ ε : ℝ},
      0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
      ‖twoParamPairing m i₀ T η δ ε F‖ ≤
        C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
          q_sup ((D_act ^ r) ((D_spec ^ q) F)) := by
    intro F δ ε hδ0 hδ1 hε0 hε1
    have hf_spec : ∀ (q : ℕ) {u : ℝ}, 0 < u → u < 3 / 2 →
        HasDerivAt (fun w : ℝ ↦ twoParamPairing m i₀ T η w ε ((D_spec ^ q) F))
          (-Complex.I * twoParamPairing m i₀ T η u ε ((D_spec ^ (q + 1)) F)) u := by
      intro q u hu0 hu32; rw [pow_succ']
      exact hasDerivAt_twoParamPairing_spec i₀ hT_holo hR_pos hC hB hη hu0 hε0
        (hs_le_R hu32) (hs_le_R (by linarith)) _
    have htay := ode_taylor_at_one
      (fun q u ↦ twoParamPairing m i₀ T η u ε ((D_spec ^ q) F)) hf_spec hδ0 hδ1 K₁
    simp only [pow_zero, one_apply_eq_self] at htay
    rw [htay]
    have hsum_le : ‖∑ q ∈ Finset.range (K₁ + 1),
          (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - δ : ℝ) : ℂ) ^ q *
            twoParamPairing m i₀ T η 1 ε ((D_spec ^ q) F)‖ ≤
        ∑ q ∈ Finset.range (K₁ + 1), C₂ * ∑ r ∈ Finset.range (K₂ + 2),
          q_sup ((D_act ^ r) ((D_spec ^ q) F)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hδ1)]
      have hfac1 : (1 : ℝ) / (Nat.factorial q : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos q))).mpr
          (Nat.one_le_cast.mpr (Nat.factorial_pos q))
      have h1d : (1 - δ) ^ q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ1) (by linarith)
      have hcoef : (1 / (Nat.factorial q : ℝ)) * (1 - δ) ^ q ≤ 1 :=
        (mul_le_mul hfac1 h1d (by positivity) zero_le_one).trans (by norm_num)
      have hb1 := (h_act_step ((D_spec ^ q) F) one_pos le_rfl).1 hε0 hε1
      rw [one_pow, one_mul] at hb1
      exact (mul_le_mul hcoef hb1 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hrem_le : ‖(Complex.I ^ (K₁ + 1) / (Nat.factorial K₁ : ℂ)) *
          ∫ s in δ..1, ((s - δ : ℝ) : ℂ) ^ K₁ *
            twoParamPairing m i₀ T η s ε ((D_spec ^ (K₁ + 1)) F)‖ ≤
        C₂ * ∑ r ∈ Finset.range (K₂ + 2),
          q_sup ((D_act ^ r) ((D_spec ^ (K₁ + 1)) F)) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial K₁ : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K₁))).mpr
          (Nat.one_le_cast.mpr (Nat.factorial_pos K₁))
      let B_rem : ℝ := C₂ * ∑ r ∈ Finset.range (K₂ + 2),
        q_sup ((D_act ^ r) ((D_spec ^ (K₁ + 1)) F))
      have hB_nn : 0 ≤ B_rem :=
        mul_nonneg hC₂_nn (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
      have hint_le : ‖∫ s in δ..1, ((s - δ : ℝ) : ℂ) ^ K₁ *
            twoParamPairing m i₀ T η s ε ((D_spec ^ (K₁ + 1)) F)‖ ≤ B_rem * |1 - δ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hδ1] at hs
        have hs_pos : 0 < s := lt_trans hδ0 hs.1
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        calc (s - δ) ^ K₁ * ‖twoParamPairing m i₀ T η s ε ((D_spec ^ (K₁ + 1)) F)‖
            ≤ s ^ K₁ * ‖twoParamPairing m i₀ T η s ε ((D_spec ^ (K₁ + 1)) F)‖ :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) (by linarith) K₁) (norm_nonneg _)
          _ ≤ B_rem := (h_act_step ((D_spec ^ (K₁ + 1)) F) hs_pos hs.2).1 hε0 hε1
      have h1d_le : |1 - δ| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hδ1)]; linarith
      calc (1 / (Nat.factorial K₁ : ℝ)) * ‖∫ s in δ..1, ((s - δ : ℝ) : ℂ) ^ K₁ *
            twoParamPairing m i₀ T η s ε ((D_spec ^ (K₁ + 1)) F)‖
          ≤ 1 * (B_rem * |1 - δ|) := mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one
        _ ≤ B_rem := by
            rw [one_mul]
            exact (mul_le_mul_of_nonneg_left h1d_le hB_nn).trans (by rw [mul_one])
    calc ‖(∑ q ∈ Finset.range (K₁ + 1),
            (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - δ : ℝ) : ℂ) ^ q *
              twoParamPairing m i₀ T η 1 ε ((D_spec ^ q) F)) +
          (Complex.I ^ (K₁ + 1) / (Nat.factorial K₁ : ℂ)) *
            ∫ s in δ..1, ((s - δ : ℝ) : ℂ) ^ K₁ *
              twoParamPairing m i₀ T η s ε ((D_spec ^ (K₁ + 1)) F)‖
        ≤ (∑ q ∈ Finset.range (K₁ + 1), C₂ * ∑ r ∈ Finset.range (K₂ + 2),
            q_sup ((D_act ^ r) ((D_spec ^ q) F))) +
          C₂ * ∑ r ∈ Finset.range (K₂ + 2),
            q_sup ((D_act ^ r) ((D_spec ^ (K₁ + 1)) F)) :=
          (norm_add_le _ _).trans (add_le_add hsum_le hrem_le)
      _ = C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
            q_sup ((D_act ^ r) ((D_spec ^ q) F)) := by
          conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  -- Step 3: Joint convergence on `(nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0))` + diagonal identification
  refine ⟨fun F ↦ ?_, N_sem, K₁, K₂, C₂, hC₂_nn, fun F ↦ ?_⟩
  · -- Existence of joint limit `L₂` on the product filter
    have hL₁_1 : ∀ q : ℕ, ∃ L_q : ℂ,
        Tendsto (fun ε : ℝ ↦ twoParamPairing m i₀ T η 1 ε ((D_spec ^ q) F))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_q) :=
      fun q ↦ let ⟨L_q, hL_q, _⟩ := (h_act_step ((D_spec ^ q) F) one_pos le_rfl).2; ⟨L_q, hL_q⟩
    choose L_q hL_q using hL₁_1
    let G_spec := (D_spec ^ (K₁ + 1)) F
    have hL₁_s : ∀ s : Set.Ioc (0 : ℝ) 1, ∃ L_s : ℂ,
        Tendsto (fun ε : ℝ ↦ twoParamPairing m i₀ T η s.1 ε G_spec)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_s) :=
      fun s ↦ let ⟨L_s, hL_s, _⟩ := (h_act_step G_spec s.2.1 s.2.2).2; ⟨L_s, hL_s⟩
    choose L_s hL_s using hL₁_s
    let L_rem_fn : ℝ → ℂ := fun s ↦
      if hs : s ∈ Set.Ioc (0 : ℝ) 1 then ((s : ℝ) : ℂ) ^ K₁ * L_s ⟨s, hs⟩ else 0
    let B_rem : ℝ := C₂ * ∑ r ∈ Finset.range (K₂ + 2), q_sup ((D_act ^ r) G_spec)
    have hB_nn : 0 ≤ B_rem :=
      mul_nonneg hC₂_nn (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
    let F_prod : Filter (ℝ × ℝ) :=
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    haveI : F_prod.NeBot := Filter.prod_neBot.mpr ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
    let L₂ : ℂ :=
      (∑ q ∈ Finset.range (K₁ + 1),
        (Complex.I ^ q / (Nat.factorial q : ℂ)) * L_q q) +
      (Complex.I ^ (K₁ + 1) / (Nat.factorial K₁ : ℂ)) *
        ∫ s in Set.Ioc (0 : ℝ) 1, L_rem_fn s
    have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
        fun x hx ↦ ⟨hx.2, hx.1⟩
    have hbox_mem : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∈ F_prod :=
      Filter.prod_mem_prod hIoo_mem hIoo_mem
    have hev : ∀ᶠ de : ℝ × ℝ in F_prod,
        twoParamPairing m i₀ T η de.1 de.2 F =
          (∑ q ∈ Finset.range (K₁ + 1),
            (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - de.1 : ℝ) : ℂ) ^ q *
              twoParamPairing m i₀ T η 1 de.2 ((D_spec ^ q) F)) +
          (Complex.I ^ (K₁ + 1) / (Nat.factorial K₁ : ℂ)) *
            ∫ s in Set.Ioc (0 : ℝ) 1,
              Set.indicator (Set.Ioc de.1 1)
                (fun s ↦ ((s - de.1 : ℝ) : ℂ) ^ K₁ * twoParamPairing m i₀ T η s de.2 G_spec) s := by
      refine eventually_of_mem hbox_mem fun de hde ↦ ?_
      have hf_spec : ∀ (q : ℕ) {u : ℝ}, 0 < u → u < 3 / 2 →
          HasDerivAt (fun w : ℝ ↦ twoParamPairing m i₀ T η w de.2 ((D_spec ^ q) F))
            (-Complex.I * twoParamPairing m i₀ T η u de.2 ((D_spec ^ (q + 1)) F)) u := by
        intro q u hu0 hu32; rw [pow_succ']
        exact hasDerivAt_twoParamPairing_spec i₀ hT_holo hR_pos hC hB hη hu0 hde.2.1
          (hs_le_R hu32) (hs_le_R (by linarith [hde.2.2])) _
      have htay := ode_taylor_at_one
        (fun q u ↦ twoParamPairing m i₀ T η u de.2 ((D_spec ^ q) F)) hf_spec hde.1.1 hde.1.2.le K₁
      simp only [pow_zero, one_apply_eq_self] at htay
      rw [htay]; congr 2
      rw [intervalIntegral.integral_of_le hde.1.2.le]
      have hsub : Set.Ioc de.1 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨lt_trans hde.1.1 hs.1, hs.2⟩
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
    have hjoint_L₂ : Tendsto (fun de : ℝ × ℝ ↦ twoParamPairing m i₀ T η de.1 de.2 F) F_prod (𝓝 L₂) := by
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hsum_j : Tendsto (fun de : ℝ × ℝ ↦
          ∑ q ∈ Finset.range (K₁ + 1),
            (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - de.1 : ℝ) : ℂ) ^ q *
              twoParamPairing m i₀ T η 1 de.2 ((D_spec ^ q) F)) F_prod
          (𝓝 (∑ q ∈ Finset.range (K₁ + 1), (Complex.I ^ q / (Nat.factorial q : ℂ)) * L_q q)) := by
        refine tendsto_finsetSum _ fun q _ ↦ ?_
        have h1 : Tendsto (fun de : ℝ × ℝ ↦ (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - de.1 : ℝ) : ℂ) ^ q)
            F_prod (𝓝 ((Complex.I ^ q / (Nat.factorial q : ℂ)) * 1)) := by
          have hc : Continuous (fun δ : ℝ ↦ (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - δ : ℝ) : ℂ) ^ q) :=
            by fun_prop
          have ht1 : Tendsto (fun δ : ℝ ↦ (Complex.I ^ q / (Nat.factorial q : ℂ)) * ((1 - δ : ℝ) : ℂ) ^ q)
              (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((Complex.I ^ q / (Nat.factorial q : ℂ)) * 1)) := by
            simpa only [sub_zero, Complex.ofReal_one, one_pow] using
              hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
          exact ht1.comp tendsto_fst
        simpa only [mul_one, Function.comp_def] using h1.mul ((hL_q q).comp tendsto_snd)
      have hint_j : Tendsto (fun de : ℝ × ℝ ↦
          ∫ s in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc de.1 1)
              (fun s ↦ ((s - de.1 : ℝ) : ℂ) ^ K₁ * twoParamPairing m i₀ T η s de.2 G_spec) s)
          F_prod (𝓝 (∫ s in Set.Ioc (0 : ℝ) 1, L_rem_fn s)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ B_rem)
          ?_ ?_ (integrableOn_const (by simp)) ?_
        · refine eventually_of_mem hbox_mem fun de hde ↦ ?_
          have hcont_on : ContinuousOn
              (fun s : ℝ ↦ ((s - de.1 : ℝ) : ℂ) ^ K₁ * twoParamPairing m i₀ T η s de.2 G_spec)
              (Set.Ioc de.1 1) := by
            intro s hs
            have hs_pos : 0 < s := lt_trans hde.1.1 hs.1
            have hc1 : ContinuousAt (fun u : ℝ ↦ ((u - de.1 : ℝ) : ℂ) ^ K₁) s := by fun_prop
            have hc2 : ContinuousAt (fun u : ℝ ↦ twoParamPairing m i₀ T η u de.2 G_spec) s :=
              (hasDerivAt_twoParamPairing_spec i₀ hT_holo hR_pos hC hB hη hs_pos hde.2.1
                (hs_le_R (by linarith [hs.2])) (hs_le_R (by linarith [hde.2.2])) G_spec).continuousAt
            exact (hc1.mul hc2).continuousWithinAt
          rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc]
          exact (hcont_on.aestronglyMeasurable measurableSet_Ioc).mono_measure
            (Measure.restrict_mono Set.inter_subset_left le_rfl)
        · refine eventually_of_mem hbox_mem fun de hde ↦ ?_
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
          by_cases hsd : s ∈ Set.Ioc de.1 1
          · rw [Set.indicator_of_mem hsd, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hsd.1])]
            calc (s - de.1) ^ K₁ * ‖twoParamPairing m i₀ T η s de.2 G_spec‖
                ≤ s ^ K₁ * ‖twoParamPairing m i₀ T η s de.2 G_spec‖ :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by linarith [hsd.1]) (by linarith [hde.1.1]) K₁) (norm_nonneg _)
              _ ≤ B_rem := (h_act_step G_spec hs.1 hs.2).1 hde.2.1 hde.2.2.le
          · rw [Set.indicator_of_notMem hsd, norm_zero]; exact hB_nn
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
          have hmem_s : (Set.Ioo (0 : ℝ) s) ×ˢ (Set.Ioo (0 : ℝ) 1) ∈ F_prod :=
            Filter.prod_mem_prod
              (mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hs.1)) self_mem_nhdsWithin)
                fun x hx ↦ ⟨hx.2, hx.1⟩)
              hIoo_mem
          have hev_s : ∀ᶠ de : ℝ × ℝ in F_prod,
              Set.indicator (Set.Ioc de.1 1)
                (fun u ↦ ((u - de.1 : ℝ) : ℂ) ^ K₁ * twoParamPairing m i₀ T η u de.2 G_spec) s =
              ((s - de.1 : ℝ) : ℂ) ^ K₁ * twoParamPairing m i₀ T η s de.2 G_spec :=
            eventually_of_mem hmem_s fun de hde ↦
              Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hde.1.2, hs.2⟩) _
          refine Tendsto.congr' (hev_s.mono fun _ h ↦ h.symm) ?_
          have h1 : Tendsto (fun de : ℝ × ℝ ↦ ((s - de.1 : ℝ) : ℂ) ^ K₁) F_prod
              (𝓝 (((s : ℝ) : ℂ) ^ K₁)) := by
            have hc : Continuous (fun δ : ℝ ↦ ((s - δ : ℝ) : ℂ) ^ K₁) := by fun_prop
            have ht1 : Tendsto (fun δ : ℝ ↦ ((s - δ : ℝ) : ℂ) ^ K₁)
                (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (((s : ℝ) : ℂ) ^ K₁)) := by
              simpa only [sub_zero] using
                hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
            exact ht1.comp tendsto_fst
          have h2 : Tendsto (fun de : ℝ × ℝ ↦ twoParamPairing m i₀ T η s de.2 G_spec) F_prod
              (𝓝 (L_s ⟨s, hs⟩)) := (hL_s ⟨s, hs⟩).comp tendsto_snd
          have hmul := h1.mul h2
          have hL_eq : L_rem_fn s = ((s : ℝ) : ℂ) ^ K₁ * L_s ⟨s, hs⟩ := by
            dsimp [L_rem_fn]; simp only [hs, ↓reduceDIte]
          rw [hL_eq]
          exact hmul
      exact hsum_j.add (hint_j.const_mul _)
    -- Identify `L₂ = boundedImBoundaryWightman ... F` along the diagonal `ε ↦ (ε, ε)`!
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hdiag_map : Tendsto (fun ε : ℝ ↦ (ε, ε)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) F_prod :=
      tendsto_id.prodMk tendsto_id
    have hdiag_L₂ : Tendsto (fun ε : ℝ ↦ tubePairing m T η ε F)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L₂) := by
      have h := hjoint_L₂.comp hdiag_map
      simpa only [Function.comp_def, twoParamPairing_diag_eq] using h
    have hdiag_W := tendsto_boundedIm_boundary T hT_holo hT_poly η hη F
    rwa [tendsto_nhds_unique hdiag_L₂ hdiag_W] at hjoint_L₂
  · -- Rectangular seminorm bound on `boundedImBoundaryWightman ... F` via diagonal limit
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have htend := (tendsto_boundedIm_boundary T hT_holo hT_poly η hη F).norm
    have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
        fun x hx ↦ ⟨hx.2, hx.1⟩
    refine le_of_tendsto htend (eventually_of_mem hIoo_mem fun ε hε ↦ ?_)
    rw [← twoParamPairing_diag_eq m i₀ T η ε F]
    exact h_rect_bd F hε.1 hε.2.le hε.1 hε.2.le


/-! ## Section 3. Unconditional All-`n` Jost Spacelike Local Commutativity (`TL3`) -/

private lemma eq_zero_of_prod_tendsto_of_iterated_zero {f : ℝ × ℝ → ℂ} {L : ℂ}
    (hjoint : Tendsto f
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (nhdsWithin (0 : ℝ) (Set.Ioi 0))) (𝓝 L))
    (hiter : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Tendsto (fun ε : ℝ ↦ f (δ, ε)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0)) :
    L = 0 := by
  by_contra hne
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hne
  let r₀ : ℝ := ‖L‖ / 2
  have hr₀ : 0 < r₀ := half_pos hL_pos
  haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hmem_prod : f ⁻¹' Metric.ball L r₀ ∈
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    hjoint (Metric.ball_mem_nhds L hr₀)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmem_prod
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
      fun x hx ↦ ⟨hx.2, hx.1⟩
  obtain ⟨δ₀, hδU, hδ0, hδ1⟩ := Filter.nonempty_of_mem (inter_mem hU hIoo)
  have hmem_eps : (fun ε : ℝ ↦ f (δ₀, ε)) ⁻¹' Metric.ball 0 r₀ ∈
      nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    (hiter δ₀ hδ0 hδ1.le) (Metric.ball_mem_nhds 0 hr₀)
  obtain ⟨ε₀, hεV, hε_ball⟩ := Filter.nonempty_of_mem (inter_mem hV hmem_eps)
  have hL_ball : f (δ₀, ε₀) ∈ Metric.ball L r₀ := hUV ⟨hδU, hεV⟩
  rw [Metric.mem_ball, dist_eq_norm] at hL_ball
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hε_ball
  have htri : ‖L‖ ≤ ‖f (δ₀, ε₀) - L‖ + ‖f (δ₀, ε₀)‖ := by
    calc ‖L‖ = ‖f (δ₀, ε₀) - (f (δ₀, ε₀) - L)‖ := by ring_nf
      _ ≤ ‖f (δ₀, ε₀)‖ + ‖f (δ₀, ε₀) - L‖ := norm_sub_le _ _
      _ = ‖f (δ₀, ε₀) - L‖ + ‖f (δ₀, ε₀)‖ := add_comm _ _
  dsimp [r₀] at hL_ball hε_ball
  linarith

/-- Analytic continuation along a pure imaginary `(0, 1)` boost segment `t ↦ i (t θ)` (`t ∈ [0, 1]`)
    from real `SO⁺(1, 3)` boost invariance (`complexBoost01Act_ofReal`). -/
private lemma tubeFn_complexBoost01_imag_eq {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) {w : Fin m → Fin 4 → ℂ},
      w ∈ ForwardTubeSet m → T (lorentzTubeAct m Λ w) = T w)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) (θ : ℝ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      complexBoost01Act m (Complex.I * ((t * θ : ℝ) : ℂ)) ζ ∈ ForwardTubeSet m) :
    T (complexBoost01Act m (Complex.I * (θ : ℂ)) ζ) = T ζ := by
  let U : Set ℂ := {z : ℂ | complexBoost01Act m z ζ ∈ ForwardTubeSet m}
  have hdiff_act : Differentiable ℂ (fun z : ℂ ↦ complexBoost01Act m z ζ) :=
    differentiable_complexBoost01Act m ζ
  have hU_open : IsOpen U := (isOpen_forwardTubeSet m).preimage hdiff_act.continuous
  let K : Set ℂ := (fun t : ℝ ↦ Complex.I * ((t * θ : ℝ) : ℂ)) '' Set.Icc (0 : ℝ) 1
  have hK_cpt : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hK_sub : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  obtain ⟨ρ, hρ_pos, hthick⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  let lo : ℝ := min 0 θ
  let hi : ℝ := max 0 θ
  let Rect : Set ℂ := {z : ℂ | |z.re| < ρ / 2 ∧ lo - ρ / 2 < z.im ∧ z.im < hi + ρ / 2}
  have hRect_sub : Rect ⊆ U := by
    intro z hz
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    let y₀ : ℝ := min hi (max lo z.im)
    have hlo_hi : lo ≤ hi := (min_le_left 0 θ).trans (le_max_left 0 θ)
    have hy₀_mem : ∃ t ∈ Set.Icc (0 : ℝ) 1, t * θ = y₀ := by
      by_cases hθ0 : θ = 0
      · subst hθ0
        have hy0 : y₀ = 0 := by simp [y₀, lo, hi]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hy0]⟩
      · have hy_lo : lo ≤ y₀ := le_min hlo_hi (le_max_left _ _)
        have hy_hi : y₀ ≤ hi := min_le_left _ _
        refine ⟨y₀ / θ, ?_, div_mul_cancel₀ y₀ hθ0⟩
        rcases lt_or_gt_of_ne hθ0 with hneg | hpos
        · have hlo_eq : lo = θ := min_eq_right hneg.le
          have hhi_eq : hi = 0 := max_eq_left hneg.le
          rw [hlo_eq] at hy_lo; rw [hhi_eq] at hy_hi
          exact ⟨div_nonneg_of_nonpos hy_hi hneg.le,
            (div_le_one_of_neg hneg).mpr hy_lo⟩
        · have hlo_eq : lo = 0 := min_eq_left hpos.le
          have hhi_eq : hi = θ := max_eq_right hpos.le
          rw [hlo_eq] at hy_lo; rw [hhi_eq] at hy_hi
          exact ⟨div_nonneg hy_lo hpos.le, (div_le_one hpos).mpr hy_hi⟩
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := hy₀_mem
    refine ⟨Complex.I * ((t₀ * θ : ℝ) : ℂ), ⟨t₀, ht₀, rfl⟩, ?_⟩
    rw [ht₀_eq, dist_eq_norm]
    have him_abs : |z.im - y₀| < ρ / 2 := by
      dsimp [y₀]
      by_cases h1 : z.im < lo
      · rw [max_eq_left h1.le, min_eq_right hlo_hi, abs_of_neg (by linarith)]; linarith [hz.2.1]
      · replace h1 : lo ≤ z.im := not_lt.mp h1
        rw [max_eq_right h1]
        by_cases h2 : z.im ≤ hi
        · rw [min_eq_right h2, sub_self, abs_zero]; exact half_pos hρ_pos
        · replace h2 : hi < z.im := not_le.mp h2
          rw [min_eq_left h2.le, abs_of_pos (by linarith)]; linarith [hz.2.2]
    have hdecomp : z - Complex.I * (y₀ : ℂ) =
        (z.re : ℂ) + Complex.I * ((z.im - y₀ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖(z.re : ℂ) + Complex.I * ((z.im - y₀ : ℝ) : ℂ)‖
        ≤ ‖(z.re : ℂ)‖ + ‖Complex.I * ((z.im - y₀ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |z.re| + |z.im - y₀| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ρ / 2 + ρ / 2 := add_lt_add hz.1 him_abs
      _ = ρ := add_halves ρ
  have hRect_open : IsOpen Rect :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hRect_conv : Convex ℝ Rect := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
    have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]
      have h1 : |a * z₁.re + b * z₂.re| ≤ a * |z₁.re| + b * |z₂.re| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab h1 ⊢; subst hab; linarith [hz₂.1]
      · nlinarith [hz₁.1, hz₂.1]
    · rw [him]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; subst hab; linarith [hz₂.2.1]
      · have h1 : a * (lo - ρ / 2) < a * z₁.im := mul_lt_mul_of_pos_left hz₁.2.1 ha_pos
        have h2 : b * (lo - ρ / 2) ≤ b * z₂.im := mul_le_mul_of_nonneg_left hz₂.2.1.le hb
        have h3 : a * (lo - ρ / 2) + b * (lo - ρ / 2) = (a + b) * (lo - ρ / 2) := by ring
        rw [hab, one_mul] at h3
        linarith
    · rw [him]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; subst hab; linarith [hz₂.2.2]
      · have h1 : a * z₁.im < a * (hi + ρ / 2) := mul_lt_mul_of_pos_left hz₁.2.2 ha_pos
        have h2 : b * z₂.im ≤ b * (hi + ρ / 2) := mul_le_mul_of_nonneg_left hz₂.2.2.le hb
        have h3 : a * (hi + ρ / 2) + b * (hi + ρ / 2) = (a + b) * (hi + ρ / 2) := by ring
        rw [hab, one_mul] at h3
        linarith
  let g : ℂ → ℂ := fun z ↦ T (complexBoost01Act m z ζ) - T ζ
  have hg_diff : DifferentiableOn ℂ g Rect :=
    (hT_holo.comp hdiff_act.differentiableOn hRect_sub).sub (differentiableOn_const _)
  have h0_Rect : (0 : ℂ) ∈ Rect := by
    refine ⟨by simp [half_pos hρ_pos], ?_, ?_⟩
    · simp; linarith [min_le_left (0 : ℝ) θ, half_pos hρ_pos]
    · simp; linarith [le_max_left (0 : ℝ) θ, half_pos hρ_pos]
  have hw_Rect : Complex.I * (θ : ℂ) ∈ Rect := by
    refine ⟨by simp [half_pos hρ_pos], ?_, ?_⟩
    · simp; linarith [min_le_right (0 : ℝ) θ, half_pos hρ_pos]
    · simp; linarith [le_max_right (0 : ℝ) θ, half_pos hρ_pos]
  let z_seq : ℕ → ℂ := fun k ↦ (((ρ / 4) / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hz_tend : Tendsto z_seq atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (ρ / 4) * (1 / ((k : ℝ) + 1))) atTop (𝓝 ((ρ / 4) * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h1
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    refine h2.congr fun k ↦ ?_
    simp [z_seq, div_eq_mul_inv]
  have hz_ne : ∀ k : ℕ, z_seq k ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hz_zero : ∀ k : ℕ, g (z_seq k) = 0 := fun k ↦ by
    dsimp [g, z_seq]
    rw [complexBoost01Act_ofReal, hT_lorentz _ hζ, sub_self]
  have hval := eqOn_zero_of_differentiableOn_convex hRect_open hRect_conv hg_diff
    h0_Rect hz_tend hz_ne hz_zero (Complex.I * (θ : ℂ)) hw_Rect
  exact sub_eq_zero.mp hval

/-- Exact equality of `complexAdjacentSwap` with `permEquivN` inside `genTubeDiff` at `ε = 0`. -/
private lemma genTubeDiff_zero_act_swap_eq {m : ℕ} (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    (η : Spacetime4) (δ : ℝ) (y : SpacetimeN (m + 1)) :
    let i₀ : Fin m := ⟨i.1, by omega⟩
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
    complexAdjacentSwap m i hi (genTubeDiff m (twoParamIm m i₀ η δ 0) y) =
      genTubeDiff m (twoParamIm m i₀ η δ 0) (permEquivN (m + 1) σ y) := by
  intro i₀ σ
  have hre_sw := complexAdjacentSwap_ofReal_diffCoord m i hi y
  ext j μ
  have hre_j := congrFun (congrFun hre_sw j) μ
  have hsplit : genTubeDiff m (twoParamIm m i₀ η δ 0) y =
      ofRealTuple m (diffCoord m y) +
        fun l ν ↦ Complex.I * ((twoParamIm m i₀ η δ 0 l ν : ℝ) : ℂ) := by
    ext l ν; simp [genTubeDiff, ofRealTuple, diffCoord]
  have hlin : complexAdjacentSwap m i hi (genTubeDiff m (twoParamIm m i₀ η δ 0) y) j μ =
      complexAdjacentSwap m i hi (ofRealTuple m (diffCoord m y)) j μ +
        complexAdjacentSwap m i hi
          (fun l ν ↦ Complex.I * ((twoParamIm m i₀ η δ 0 l ν : ℝ) : ℂ)) j μ := by
    rw [hsplit]
    dsimp [complexAdjacentSwap]
    split_ifs <;> simp <;> ring
  rw [hlin, ← hre_j]
  dsimp [genTubeDiff, ofRealTuple, diffCoord]
  congr 1
  dsimp [complexAdjacentSwap]
  have hi₀_val : i₀.1 = i.1 := rfl
  have hi_eq : (⟨i.1, by omega⟩ : Fin m) = i₀ := rfl
  by_cases hj0 : j.1 = i.1
  · have hji₀ : j = i₀ := Fin.ext hj0
    simp [hj0, hji₀, hi₀_val, twoParamIm]
  · have hj_ne : j ≠ i₀ := fun h ↦ hj0 (congrArg Fin.val h)
    simp only [hj0, ↓reduceIte]
    split_ifs with h1 h2
    · simp [twoParamIm, hj_ne, hi_eq]
    · simp [twoParamIm, hj_ne, hi_eq]
    · simp [twoParamIm, hj_ne]

/-- Cone-gap and norm control under pure imaginary `(0, 1)` boost `± i φ` (`0 ≤ φ ≤ π / 8`). -/
private lemma complexBoost01_imag_slot_bounds {u : Spacetime4} {b sgn φ : ℝ}
    (hsgn : sgn ^ 2 = 1) (hφ0 : 0 ≤ φ) (hφ_pi : φ ≤ Real.pi / 8) (hb0 : 0 ≤ b) :
    let w : Fin 4 → ℂ := complexBoost01Act 1 (Complex.I * ((sgn * φ : ℝ) : ℂ))
      (fun _ μ ↦ (u μ : ℂ) + Complex.I * ((if μ = 0 then b else 0 : ℝ) : ℂ)) 0
    coneGap4D (imVec4 w) = b * Real.cos φ + (sgn * u 1 - |u 0|) * Real.sin φ ∧
      ‖imVec4 w‖ ≤ b + (|u 0| + |u 1|) * Real.sin φ ∧
      ‖w‖ ≤ 2 * (b + ‖u‖) := by
  intro w
  have hsgn_abs : |sgn| = 1 := by
    have h1 : |sgn| ^ 2 = 1 := by rw [sq_abs]; exact hsgn
    nlinarith [abs_nonneg sgn]
  have hcosh : Complex.cosh (Complex.I * ((sgn * φ : ℝ) : ℂ)) = (Real.cos φ : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    congr 1
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> simp [Real.cos_neg]
  have hsinh : Complex.sinh (Complex.I * ((sgn * φ : ℝ) : ℂ)) =
      Complex.I * ((sgn * Real.sin φ : ℝ) : ℂ) := by
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl
    · push_cast; ring
    · rw [ neg_one_mul, Real.sin_neg ]; push_cast; ring
  have him0 : (w 0).im = b * Real.cos φ + sgn * u 1 * Real.sin φ := by
    dsimp [w, complexBoost01Act]
    rw [hcosh, hsinh]
    simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0), Complex.add_im, Complex.add_re,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  have him1 : (w 1).im = sgn * u 0 * Real.sin φ := by
    dsimp [w, complexBoost01Act]
    rw [hcosh, hsinh]
    simp only [(by decide : (1 : Fin 4) ≠ 0), ↓reduceIte, (by decide : (0 : Fin 4) = 0),
      Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  have him2 : (w 2).im = 0 := by dsimp [w, complexBoost01Act]; simp
  have him3 : (w 3).im = 0 := by dsimp [w, complexBoost01Act]; simp
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ0, by linarith [Real.pi_pos]⟩
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  refine ⟨?_, ?_, ?_⟩
  · unfold coneGap4D imVec4
    rw [him0, him1, him2, him3]
    have hsq : (sgn * u 0 * Real.sin φ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (|u 0| * Real.sin φ) ^ 2 := by
      have hu2 : (u 0) ^ 2 = |u 0| ^ 2 := (sq_abs (u 0)).symm
      linear_combination (u 0) ^ 2 * (Real.sin φ) ^ 2 * hsgn +
        (Real.sin φ) ^ 2 * hu2
    rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg _) hsin_nn)]
    ring
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ
    fin_cases μ
    · change |(w 0).im| ≤ _
      rw [him0]
      have h1 : |b * Real.cos φ + sgn * u 1 * Real.sin φ| ≤
          b * Real.cos φ + |sgn * u 1| * Real.sin φ := by
        calc |b * Real.cos φ + sgn * u 1 * Real.sin φ|
            ≤ |b * Real.cos φ| + |sgn * u 1 * Real.sin φ| := abs_add_le _ _
          _ = b * Real.cos φ + |sgn * u 1| * Real.sin φ := by
              rw [abs_of_nonneg (mul_nonneg hb0 hcos_nn), abs_mul, abs_of_nonneg hsin_nn]
      rw [abs_mul, hsgn_abs, one_mul] at h1
      nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]
    · change |(w 1).im| ≤ _
      rw [him1, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_nonneg hsin_nn]
      nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]
    · change |(w 2).im| ≤ _
      rw [him2, abs_zero]; positivity
    · change |(w 3).im| ≤ _
      rw [him3, abs_zero]; positivity
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ
    have hu0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
    have hu1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
    have huμ : |u μ| ≤ ‖u‖ := norm_le_pi_norm u μ
    have hch_norm : ‖Complex.cosh (Complex.I * ((sgn * φ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [hcosh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn]; exact hcos_le1
    have hsh_norm : ‖Complex.sinh (Complex.I * ((sgn * φ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [hsinh, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, hsgn_abs, one_mul, abs_of_nonneg hsin_nn]
      exact hsin_le1
    dsimp [w, complexBoost01Act]
    fin_cases μ
    · simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0)]
      calc ‖Complex.cosh (Complex.I * ((sgn * φ : ℝ) : ℂ)) * ((u 0 : ℂ) + Complex.I * (b : ℂ)) +
              Complex.sinh (Complex.I * ((sgn * φ : ℝ) : ℂ)) * ((u 1 : ℂ) + Complex.I * 0)‖
          ≤ ‖Complex.cosh (Complex.I * ((sgn * φ : ℝ) : ℂ))‖ * ‖(u 0 : ℂ) + Complex.I * (b : ℂ)‖ +
              ‖Complex.sinh (Complex.I * ((sgn * φ : ℝ) : ℂ))‖ * ‖(u 1 : ℂ) + Complex.I * 0‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * (|u 0| + b) + 1 * |u 1| := by
            refine add_le_add (mul_le_mul hch_norm ?_ (norm_nonneg _) zero_le_one)
              (mul_le_mul hsh_norm ?_ (norm_nonneg _) zero_le_one)
            · calc ‖(u 0 : ℂ) + Complex.I * (b : ℂ)‖ ≤ ‖(u 0 : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_add_le _ _
                _ = |u 0| + b := by
                  rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0]
            · simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (b + ‖u‖) := by linarith
    · simp only [(by decide : (1 : Fin 4) ≠ 0), ↓reduceIte, (by decide : (0 : Fin 4) = 0)]
      calc ‖Complex.sinh (Complex.I * ((sgn * φ : ℝ) : ℂ)) * ((u 0 : ℂ) + Complex.I * (b : ℂ)) +
              Complex.cosh (Complex.I * ((sgn * φ : ℝ) : ℂ)) * ((u 1 : ℂ) + Complex.I * 0)‖
          ≤ ‖Complex.sinh (Complex.I * ((sgn * φ : ℝ) : ℂ))‖ * ‖(u 0 : ℂ) + Complex.I * (b : ℂ)‖ +
              ‖Complex.cosh (Complex.I * ((sgn * φ : ℝ) : ℂ))‖ * ‖(u 1 : ℂ) + Complex.I * 0‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * (|u 0| + b) + 1 * |u 1| := by
            refine add_le_add (mul_le_mul hsh_norm ?_ (norm_nonneg _) zero_le_one)
              (mul_le_mul hch_norm ?_ (norm_nonneg _) zero_le_one)
            · calc ‖(u 0 : ℂ) + Complex.I * (b : ℂ)‖ ≤ ‖(u 0 : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_add_le _ _
                _ = |u 0| + b := by
                  rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0]
            · simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (b + ‖u‖) := by linarith
    · change ‖w 2‖ ≤ _
      dsimp [w, complexBoost01Act]
      simp only [(by decide : (2 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 1), ↓reduceIte,
        mul_zero, add_zero, Complex.norm_real]
      have h2 : ‖u 2‖ ≤ ‖u‖ := norm_le_pi_norm u 2
      linarith [norm_nonneg u]
    · change ‖w 3‖ ≤ _
      dsimp [w, complexBoost01Act]
      simp only [(by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1), ↓reduceIte,
        mul_zero, add_zero, Complex.norm_real]
      have h3 : ‖u 3‖ ≤ ‖u‖ := norm_le_pi_norm u 3
      linarith [norm_nonneg u]

private lemma mem_forwardCone4D_of_coneGap_pos {v : Spacetime4} (hg : 0 < coneGap4D v) :
    v ∈ ForwardCone4D := by
  unfold coneGap4D at hg
  have hnn := Real.sqrt_nonneg ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
  have h0 : 0 < v 0 := by linarith
  refine ⟨h0, ?_⟩
  have hsq := Real.sq_sqrt (show 0 ≤ (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 by positivity)
  unfold minkowskiSq4
  nlinarith

/-- Step 3A: Locality of `wightmanOfOffDiag` on any bounded `(0, 1)` spatial-axis patch. -/
private lemma locality_on_axis1_patch
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {m : ℕ} (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    {r₀ B_y : ℝ} (hr₀ : 0 < r₀) (hBy : 0 < B_y)
    (G : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hG_patch : ∀ y : SpacetimeN (m + 1), G y ≠ 0 →
      |y (⟨i.1, by omega⟩ : Fin m).succ 0 - y (⟨i.1, by omega⟩ : Fin m).castSucc 0| ≤ r₀ / 4 ∧
      r₀ / 2 ≤ y (⟨i.1, by omega⟩ : Fin m).succ 1 - y (⟨i.1, by omega⟩ : Fin m).castSucc 1 ∧
      ‖y‖ ≤ B_y) :
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
    wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1) (schwartzPermN (m + 1) σ G) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1) G := by
  intro σ
  let i₀ : Fin m := ⟨i.1, by omega⟩
  let T := tubeKernel hC₀ hlaws ho4 hreal m
  have hT_holo := tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m
  have hT_poly := tubeKernel_hasBoundedImTubePolyBound hC₀ hlaws ho4 hreal m
  have hT_lor : ∀ (Λ : ProperOrthochronousLorentz4) {w : Fin m → Fin 4 → ℂ},
      w ∈ ForwardTubeSet m → T (lorentzTubeAct m Λ w) = T w :=
    fun Λ _ hw ↦ tubeKernel_lorentz_invariant hC₀ hlaws ho4 hreal m Λ hw
  have hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x) :=
    fun F hord ↦ (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal m F hord).2
  let η₀ : Spacetime4 := timeAxisEta
  have hη₀ : η₀ ∈ ForwardCone4D := timeAxisEta_mem_forwardCone4D
  have h2p := (twoParamPairing_tendsto_and_bound i₀ T hT_holo hT_poly η₀ hη₀).1
  have hjoint_sub := (h2p (schwartzPermN (m + 1) σ G)).sub (h2p G)
  suffices h0 : boundedImBoundaryWightman T hT_holo hT_poly η₀ hη₀ (schwartzPermN (m + 1) σ G) -
      boundedImBoundaryWightman T hT_holo hT_poly η₀ hη₀ G = 0 by
    exact sub_eq_zero.mp h0
  refine eq_zero_of_prod_tendsto_of_iterated_zero hjoint_sub fun δ hδ0 hδ1 ↦ ?_
  -- Rewrite swapped integral via `permEquivN (m + 1) σ` (`σ⁻¹ = σ`)
  have hswap_int : ∀ ε : ℝ,
      twoParamPairing m i₀ T η₀ δ ε (schwartzPermN (m + 1) σ G) =
        ∫ y : SpacetimeN (m + 1),
          G y * T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y)) := by
    intro ε
    unfold twoParamPairing genTubePairing
    have hmp : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm)
        (volume : Measure (SpacetimeN (m + 1))) volume :=
      measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ (volume : Measure Spacetime4)) σ.symm
    rw [← MeasurePreserving.integral_comp' hmp]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hpeq : MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm y =
        permEquivN (m + 1) σ y := by
      funext k
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm y (σ k)
      rw [Equiv.symm_apply_apply] at h; exact h
    dsimp only
    rw [hpeq]
    have hinv : permEquivN (m + 1) σ (permEquivN (m + 1) σ y) = y := by
      ext k μ; change y (σ (σ k)) μ = y k μ; rw [Equiv.swap_apply_self]
    change G (permEquivN (m + 1) σ (permEquivN (m + 1) σ y)) * _ = _
    rw [hinv]
  -- Explicit tilt angle `θ_δ = min (π / 8) (δ / (16 * (1 + B_y)))`
  let θ_δ : ℝ := min (Real.pi / 8) (δ / (16 * (1 + B_y)))
  have hθ_pos : 0 < θ_δ := lt_min (by positivity) (by positivity)
  have hθ_pi8 : θ_δ ≤ Real.pi / 8 := min_le_left _ _
  have hθ_pi4 : θ_δ < Real.pi / 4 := lt_of_le_of_lt hθ_pi8 (by linarith [Real.pi_pos])
  have hθ_small : θ_δ ≤ δ / (16 * (1 + B_y)) := min_le_right _ _
  have hsin_θ_pos : 0 < Real.sin θ_δ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  let c_gap : ℝ := min ((r₀ / 4) * Real.sin θ_δ) (δ / 4)
  have hc_pos : 0 < c_gap := lt_min (by positivity) (by positivity)
  let R_im : ℝ := 2 + 4 * B_y
  have hRim_pos : 0 < R_im := by positivity
  obtain ⟨C_p, M_p, p_p, hCp_nn, hBp⟩ := hT_poly R_im hRim_pos
  let R_tot : ℝ := 1 + 2 * (1 + 2 * B_y)
  let M_bd : ℝ := C_p * R_tot ^ (m * M_p) * c_gap ^ (-(m * p_p : ℤ))
  have hMbd_nn : 0 ≤ M_bd := by dsimp [M_bd]; positivity
  -- Key slot geometry for `y` in the patch, `ε ∈ [0, 1]`, `φ ∈ [0, θ_δ]`:
  have h_patch_geom : ∀ {y : SpacetimeN (m + 1)} (hy : G y ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      {φ : ℝ} (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ_δ) {sgn : ℝ} (hsgn : sgn ^ 2 = 1),
      let y_s := if sgn = 1 then y else permEquivN (m + 1) σ y
      let ζ := genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y_s
      let w := complexBoost01Act m (Complex.I * ((sgn * φ : ℝ) : ℂ)) ζ
      (∀ j : Fin m, ε / 2 * (if j = i₀ then 1 else 0) +
          (if j = i₀ then (r₀ / 4) * Real.sin φ else δ / 4) ≤ coneGap4D (imVec4 (w j))) ∧
      (∀ j : Fin m, ‖imVec4 (w j)‖ ≤ R_im ∧ 1 + ‖w j‖ ≤ R_tot) := by
    intro y hy ε hε0 hε1 φ hφ0 hφθ sgn hsgn y_s ζ w
    obtain ⟨hy0, hy1, hyn⟩ := hG_patch y hy
    have hys_norm : ‖y_s‖ ≤ B_y := by
      dsimp [y_s]
      split_ifs with hs1
      · exact hyn
      · rw [pi_norm_le_iff_of_nonneg hBy.le]; intro k
        exact (norm_le_pi_norm y (σ k)).trans hyn
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos φ := by
      have hφ_le3 : φ ≤ Real.pi / 3 := by linarith [hφθ, hθ_pi8, Real.pi_pos]
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφ_le3
    have hsin_le_φ : Real.sin φ ≤ φ := Real.sin_le hφ0
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · let u : Spacetime4 := y_s j.succ - y_s j.castSucc
      let b : ℝ := if j = i₀ then ε else δ
      have hb0 : 0 ≤ b := by dsimp [b]; split_ifs <;> linarith
      have hwj_eq : w j = complexBoost01Act 1 (Complex.I * ((sgn * φ : ℝ) : ℂ))
          (fun _ μ ↦ (u μ : ℂ) + Complex.I * ((if μ = 0 then b else 0 : ℝ) : ℂ)) 0 := by
        ext μ; dsimp [w, ζ, genTubeDiff, twoParamIm, η₀, timeAxisEta, u, b, complexBoost01Act]
        fin_cases μ <;> simp
      have hbd := complexBoost01_imag_slot_bounds (u := u) hsgn hφ0 (hφθ.trans hθ_pi8) hb0
      dsimp only at hbd
      rw [hwj_eq, hbd.1]
      by_cases hj : j = i₀
      · subst hj
        simp only [↓reduceIte, mul_one]
        have hu_rel : r₀ / 4 ≤ sgn * u 1 - |u 0| := by
          have hisucc : (⟨i.1, by omega⟩ : Fin m).succ = ⟨i.1 + 1, hi⟩ := Fin.ext rfl
          have hicast : (⟨i.1, by omega⟩ : Fin m).castSucc = i := Fin.ext rfl
          have hy0' : |y i₀.succ 0 - y i₀.castSucc 0| ≤ r₀ / 4 := hy0
          have hy1' : r₀ / 2 ≤ y i₀.succ 1 - y i₀.castSucc 1 := hy1
          rcases sq_eq_one_iff.mp hsgn with rfl | rfl
          · have hys_eq : y_s = y := ite_eq_left rfl
            change r₀ / 4 ≤ 1 * (y_s i₀.succ 1 - y_s i₀.castSucc 1) - |y_s i₀.succ 0 - y_s i₀.castSucc 0|
            rw [hys_eq]
            linarith [hy0', hy1']
          · have hys_eq : y_s = permEquivN (m + 1) σ y := ite_eq_right (by norm_num)
            have hu0_eq : u 0 = -(y i₀.succ 0 - y i₀.castSucc 0) := by
              dsimp [u]; rw [hys_eq]; change y (σ i₀.succ) 0 - y (σ i₀.castSucc) 0 = _
              rw [hisucc, hicast, Equiv.swap_apply_right, Equiv.swap_apply_left]; ring
            have hu1_eq : u 1 = -(y i₀.succ 1 - y i₀.castSucc 1) := by
              dsimp [u]; rw [hys_eq]; change y (σ i₀.succ) 1 - y (σ i₀.castSucc) 1 = _
              rw [hisucc, hicast, Equiv.swap_apply_right, Equiv.swap_apply_left]; ring
            rw [hu0_eq, hu1_eq, abs_neg]
            linarith [hy0', hy1']
        have hsin_nn : 0 ≤ Real.sin φ :=
          Real.sin_nonneg_of_mem_Icc ⟨hφ0, by linarith [hφθ, hθ_pi8, Real.pi_pos]⟩
        dsimp [b]; simp only [↓reduceIte]
        nlinarith [hε0, hcos_ge, hu_rel, hsin_nn]
      · simp only [hj, ↓reduceIte, mul_zero, zero_add]
        dsimp [b]; simp only [hj, ↓reduceIte]
        have hu_norm : ∀ μ, |u μ| ≤ 2 * B_y := fun μ ↦ by
          dsimp [u]
          have h1 : |y_s j.succ μ| ≤ B_y :=
            (norm_le_pi_norm (y_s j.succ) μ).trans ((norm_le_pi_norm y_s j.succ).trans hys_norm)
          have h2 : |y_s j.castSucc μ| ≤ B_y :=
            (norm_le_pi_norm (y_s j.castSucc) μ).trans ((norm_le_pi_norm y_s j.castSucc).trans hys_norm)
          calc |y_s j.succ μ - y_s j.castSucc μ|
              = |y_s j.succ μ + -(y_s j.castSucc μ)| := by ring_nf
            _ ≤ |y_s j.succ μ| + |-(y_s j.castSucc μ)| := abs_add_le _ _
            _ = |y_s j.succ μ| + |y_s j.castSucc μ| := by rw [abs_neg]
            _ ≤ 2 * B_y := by linarith
        have hsgn_abs : |sgn| = 1 := by
          have : |sgn| ^ 2 = 1 := by rw [sq_abs]; exact hsgn
          nlinarith [abs_nonneg sgn]
        have hlin_u : -(4 * B_y) ≤ sgn * u 1 - |u 0| := by
          have h1 : |sgn * u 1| ≤ 2 * B_y := by rw [abs_mul, hsgn_abs, one_mul]; exact hu_norm 1
          linarith [(abs_le.mp h1).1, hu_norm 0]
        have hsin_nn : 0 ≤ Real.sin φ :=
          Real.sin_nonneg_of_mem_Icc ⟨hφ0, by linarith [hφθ, hθ_pi8, Real.pi_pos]⟩
        have hprod_φ : 4 * B_y * Real.sin φ ≤ δ / 4 := by
          have h1 : 4 * B_y * Real.sin φ ≤ 4 * (1 + B_y) * (δ / (16 * (1 + B_y))) := by
            calc 4 * B_y * Real.sin φ ≤ 4 * (1 + B_y) * φ :=
                  mul_le_mul (by linarith) hsin_le_φ hsin_nn (by positivity)
              _ ≤ 4 * (1 + B_y) * (δ / (16 * (1 + B_y))) :=
                  mul_le_mul_of_nonneg_left (hφθ.trans hθ_small) (by positivity)
          have hne16 : (1 + B_y : ℝ) ≠ 0 := by positivity
          have h2 : 4 * (1 + B_y) * (δ / (16 * (1 + B_y))) = δ / 4 := by
            field_simp [hne16]; ring
          linarith
        nlinarith [hδ0, hcos_ge, hlin_u, hsin_nn, hprod_φ]
    · let u : Spacetime4 := y_s j.succ - y_s j.castSucc
      let b : ℝ := if j = i₀ then ε else δ
      have hb0 : 0 ≤ b := by dsimp [b]; split_ifs <;> linarith
      have hb1 : b ≤ 1 := by dsimp [b]; split_ifs <;> linarith
      have hu_norm : ‖u‖ ≤ 2 * B_y := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro μ
        change |y_s j.succ μ - y_s j.castSucc μ| ≤ 2 * B_y
        have h1 : |y_s j.succ μ| ≤ B_y :=
          (norm_le_pi_norm (y_s j.succ) μ).trans ((norm_le_pi_norm y_s j.succ).trans hys_norm)
        have h2 : |y_s j.castSucc μ| ≤ B_y :=
          (norm_le_pi_norm (y_s j.castSucc) μ).trans ((norm_le_pi_norm y_s j.castSucc).trans hys_norm)
        calc |y_s j.succ μ - y_s j.castSucc μ|
            = |y_s j.succ μ + -(y_s j.castSucc μ)| := by ring_nf
          _ ≤ |y_s j.succ μ| + |-(y_s j.castSucc μ)| := abs_add_le _ _
          _ = |y_s j.succ μ| + |y_s j.castSucc μ| := by rw [abs_neg]
          _ ≤ 2 * B_y := by linarith
      have hwj_eq : w j = complexBoost01Act 1 (Complex.I * ((sgn * φ : ℝ) : ℂ))
          (fun _ μ ↦ (u μ : ℂ) + Complex.I * ((if μ = 0 then b else 0 : ℝ) : ℂ)) 0 := by
        ext μ; dsimp [w, ζ, genTubeDiff, twoParamIm, η₀, timeAxisEta, u, b, complexBoost01Act]
        fin_cases μ <;> simp
      have hbd := complexBoost01_imag_slot_bounds (u := u) hsgn hφ0 (hφθ.trans hθ_pi8) hb0
      dsimp only at hbd
      rw [hwj_eq]
      have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
      have hu0 : |u 0| ≤ 2 * B_y := (norm_le_pi_norm u 0).trans hu_norm
      have hu1 : |u 1| ≤ 2 * B_y := (norm_le_pi_norm u 1).trans hu_norm
      refine ⟨hbd.2.1.trans ?_, ?_⟩
      · dsimp [R_im]
        nlinarith [hb1, hu0, hu1, hsin_le1, abs_nonneg (u 0), abs_nonneg (u 1),
          Real.sin_nonneg_of_mem_Icc ⟨hφ0, by linarith [hφθ, hθ_pi8, Real.pi_pos]⟩]
      · dsimp [R_tot]; linarith [hbd.2.2, hb1, hu_norm]
  -- Rewrite difference of pairings on `ε ∈ (0, 1]` using `tubeFn_complexBoost01_imag_eq`
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
      fun x hx ↦ ⟨hx.2, hx.1⟩
  have hev_eq : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      twoParamPairing m i₀ T η₀ δ ε (schwartzPermN (m + 1) σ G) -
        twoParamPairing m i₀ T η₀ δ ε G =
      ∫ y : SpacetimeN (m + 1),
        G y * (T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
                  (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) -
               T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
                  (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y))) := by
    refine eventually_of_mem hIoo_mem fun ε hε ↦ ?_
    have hm_im := (twoParamIm_mem_and_norm i₀ hη₀ hδ0 hε.1
      (R := 4 * (1 + ‖η₀‖)) (by nlinarith [norm_nonneg η₀, hδ1]) (by nlinarith [norm_nonneg η₀, hε.2]))
    have hint1 := (integrable_and_norm_genTubePairing_le hT_holo.continuousOn
      (R := 4 * (1 + ‖η₀‖)) (by positivity)
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hT_poly (4 * (1 + ‖η₀‖)) (by positivity))))).1
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hT_poly (4 * (1 + ‖η₀‖)) (by positivity))))).2
      hm_im.1 (fun j ↦ by linarith [hm_im.2 j]) (schwartzPermN (m + 1) σ G)).1
    have hint2 := (integrable_and_norm_genTubePairing_le hT_holo.continuousOn
      (R := 4 * (1 + ‖η₀‖)) (by positivity)
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hT_poly (4 * (1 + ‖η₀‖)) (by positivity))))).1
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hT_poly (4 * (1 + ‖η₀‖)) (by positivity))))).2
      hm_im.1 (fun j ↦ by linarith [hm_im.2 j]) G).1
    -- Transfer `hint1` under `permEquivN`
    have hint1' : Integrable (fun y : SpacetimeN (m + 1) ↦
        G y * T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) volume := by
      have hmp : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm)
          (volume : Measure (SpacetimeN (m + 1))) volume :=
        measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ (volume : Measure Spacetime4)) σ.symm
      have hc := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint1
      refine hc.congr (Eventually.of_forall fun y ↦ ?_)
      have hpeq : MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm y =
          permEquivN (m + 1) σ y := by
        funext k
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm y (σ k)
        rw [Equiv.symm_apply_apply] at h; exact h
      dsimp only [Function.comp_apply]
      rw [hpeq]
      have hinv : permEquivN (m + 1) σ (permEquivN (m + 1) σ y) = y := by
        ext k μ; change y (σ (σ k)) μ = y k μ; rw [Equiv.swap_apply_self]
      change G (permEquivN (m + 1) σ (permEquivN (m + 1) σ y)) * _ = _
      rw [hinv]
    rw [hswap_int ε]
    unfold twoParamPairing genTubePairing
    rw [← integral_sub hint1' hint2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : G y = 0
    · simp [hy]
    · have h_pos_tilt : T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y) =
          T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
              (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y)) := by
        symm
        refine tubeFn_complexBoost01_imag_eq hT_holo hT_lor
          (fun j ↦ by rw [imVec4_genTubeDiff]; exact hm_im.1 j) θ_δ fun t ht ↦ ?_
        intro j
        have hg := (h_patch_geom hy hε.1.le hε.2.le
          (mul_nonneg ht.1 hθ_pos.le) (mul_le_of_le_one_left hθ_pos.le ht.2)
          (sgn := 1) (by norm_num)).1 j
        simp only [↓reduceIte, one_mul] at hg
        refine mem_forwardCone4D_of_coneGap_pos (lt_of_lt_of_le ?_ hg)
        split_ifs
        · linarith [hε.1, mul_nonneg (by positivity : 0 ≤ r₀ / 4)
            (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg ht.1 hθ_pos.le,
              by linarith [mul_le_of_le_one_left hθ_pos.le ht.2, hθ_pi8, Real.pi_pos]⟩)]
        · linarith [hδ0]
      have h_neg_tilt : T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y)) =
          T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
              (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) := by
        have hneg_arg : -Complex.I * (θ_δ : ℂ) = Complex.I * ((-θ_δ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hneg_arg]
        symm
        refine tubeFn_complexBoost01_imag_eq hT_holo hT_lor
          (fun j ↦ by rw [imVec4_genTubeDiff]; exact hm_im.1 j) (-θ_δ) fun t ht ↦ ?_
        intro j
        have hg := (h_patch_geom hy hε.1.le hε.2.le
          (mul_nonneg ht.1 hθ_pos.le) (mul_le_of_le_one_left hθ_pos.le ht.2)
          (sgn := -1) (by norm_num)).1 j
        have h_arg_eq : Complex.I * ((t * -θ_δ : ℝ) : ℂ) =
            Complex.I * ((-1 * (t * θ_δ) : ℝ) : ℂ) := by push_cast; ring
        rw [h_arg_eq]
        simp only [(by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte] at hg
        refine mem_forwardCone4D_of_coneGap_pos (lt_of_lt_of_le ?_ hg)
        split_ifs
        · linarith [hε.1, mul_nonneg (by positivity : 0 ≤ r₀ / 4)
            (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg ht.1 hθ_pos.le,
              by linarith [mul_le_of_le_one_left hθ_pos.le ht.2, hθ_pi8, Real.pi_pos]⟩)]
        · linarith [hδ0]
      change G y * T _ - G y * T _ = _
      rw [h_pos_tilt, h_neg_tilt]; ring
  -- Apply Dominated Convergence as `ε → 0⁺` with uniform bound `2 * M_bd * ‖G y‖`
  refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
  have hT_bound_pt : ∀ {y : SpacetimeN (m + 1)} (hy : G y ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      {sgn : ℝ} (hsgn : sgn ^ 2 = 1),
      let y_s := if sgn = 1 then y else permEquivN (m + 1) σ y
      let w := complexBoost01Act m (Complex.I * ((sgn * θ_δ : ℝ) : ℂ))
        (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y_s)
      w ∈ ForwardTubeSet m ∧ ‖T w‖ ≤ M_bd := by
    intro y hy ε hε0 hε1 sgn hsgn y_s w
    have hg := h_patch_geom hy hε0 hε1 hθ_pos.le le_rfl hsgn
    have hgap_c : ∀ j : Fin m, c_gap ≤ coneGap4D (imVec4 (w j)) := fun j ↦ by
      have hjg : (ε / 2 * if j = i₀ then 1 else 0) +
          (if j = i₀ then (r₀ / 4) * Real.sin θ_δ else δ / 4) ≤
          coneGap4D (imVec4 (w j)) := hg.1 j
      dsimp [c_gap]
      by_cases hj : j = i₀
      · simp only [hj, ↓reduceIte] at hjg
        rw [hj]
        linarith [min_le_left ((r₀ / 4) * Real.sin θ_δ) (δ / 4), hε0]
      · simp only [hj, ↓reduceIte] at hjg
        linarith [min_le_right ((r₀ / 4) * Real.sin θ_δ) (δ / 4)]
    have hw_mem : w ∈ ForwardTubeSet m := fun j ↦
      mem_forwardCone4D_of_coneGap_pos (lt_of_lt_of_le hc_pos (hgap_c j))
    refine ⟨hw_mem, ?_⟩
    have h0 := hBp w hw_mem (fun j ↦ (hg.2 j).1)
    have hpn : (∏ j : Fin m, (1 + ‖w j‖) ^ M_p) ≤ R_tot ^ (m * M_p) := by
      calc (∏ j : Fin m, (1 + ‖w j‖) ^ M_p)
          ≤ ∏ _j : Fin m, R_tot ^ M_p :=
            finset_prod_le_prod_nn (fun _ _ ↦ by positivity) fun j _ ↦
              pow_le_pow_left₀ (by positivity) (hg.2 j).2 M_p
        _ = R_tot ^ (m * M_p) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    have hpg : (∏ j : Fin m, (coneGap4D (imVec4 (w j))) ^ (-(p_p : ℤ))) ≤
        c_gap ^ (-(m * p_p : ℤ)) := by
      have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (w j))) ^ (-(p_p : ℤ)) ≤ c_gap ^ (-(p_p : ℤ)) := fun j ↦ by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hc_pos p_p) (pow_le_pow_left₀ hc_pos.le (hgap_c j) p_p)
      calc (∏ j : Fin m, (coneGap4D (imVec4 (w j))) ^ (-(p_p : ℤ)))
          ≤ ∏ _j : Fin m, c_gap ^ (-(p_p : ℤ)) :=
            finset_prod_le_prod_nn (fun j _ ↦ by
              have := coneGap4D_pos (hw_mem j); positivity) (fun j _ ↦ h1 j)
        _ = c_gap ^ (-(m * p_p : ℤ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
            congr 1; ring
    have hcg_nn : 0 ≤ c_gap ^ (-(m * p_p : ℤ)) := by positivity
    calc ‖T w‖ ≤ C_p * R_tot ^ (m * M_p) * c_gap ^ (-(m * p_p : ℤ)) :=
          h0.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpn hCp_nn) hpg
            (Finset.prod_nonneg fun j _ ↦ by have := coneGap4D_pos (hw_mem j); positivity)
            (mul_nonneg hCp_nn (by positivity)))
      _ = M_bd := rfl
  have hzero_int : (∫ _y : SpacetimeN (m + 1), (0 : ℂ)) = 0 := integral_zero _ _
  rw [← hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : SpacetimeN (m + 1) ↦ (2 * M_bd) * ‖G y‖) ?_ ?_
    ((G.integrable (μ := volume)).norm.const_mul (2 * M_bd)) ?_
  · refine eventually_of_mem hIoo_mem fun ε hε ↦ ?_
    -- Measurability via continuity at every `y` (either `G y ≠ 0` open patch or `y ∉ tsupport G`?)
    -- Wait: for `ε > 0`, `genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y` is NOT in tilted tube for ALL `y`,
    -- ONLY where `G y ≠ 0`! Wait: let's check continuity of `y ↦ G y * (...)` on ALL `y`!
    -- For ANY `y`: if `G y ≠ 0`, `y` lies in the open patch `{|Δy₀| < r₀/3, r₀/3 < Δy₁, ‖y‖ < B_y + 1}`?
    -- EVEN SIMPLER: for `ε ∈ (0, 1]`, by `hev_eq`'s proof, `G y * (T(tilted ζ') - T(tilted ζ))`
    -- EQUALS `G y * T(ζ'(y, ε)) - G y * T(ζ(y, ε))` FOR EVERY `y`! And `ζ'(y, ε)` and `ζ(y, ε)` ARE in
    -- `ForwardTubeSet m` FOR ALL `y : SpacetimeN (m + 1)`!!
    have hm_im := (twoParamIm_mem_and_norm i₀ hη₀ hδ0 hε.1
      (R := 4 * (1 + ‖η₀‖)) (by nlinarith [norm_nonneg η₀, hδ1]) (by nlinarith [norm_nonneg η₀, hε.2])).1
    have hpt_eq : (fun y : SpacetimeN (m + 1) ↦
        G y * (T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
                  (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) -
               T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
                  (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y)))) =
        fun y : SpacetimeN (m + 1) ↦
          G y * (T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y)) -
                 T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y)) := by
      funext y
      by_cases hy : G y = 0
      · simp [hy]
      · congr 1; congr 1
        · have hneg_arg : -Complex.I * (θ_δ : ℂ) = Complex.I * ((-θ_δ : ℝ) : ℂ) := by
            push_cast; ring
          rw [hneg_arg]
          refine tubeFn_complexBoost01_imag_eq hT_holo hT_lor
            (fun j ↦ by rw [imVec4_genTubeDiff]; exact hm_im j) (-θ_δ) fun t ht j ↦ ?_
          have hg := (h_patch_geom hy hε.1.le hε.2.le
            (mul_nonneg ht.1 hθ_pos.le) (mul_le_of_le_one_left hθ_pos.le ht.2)
            (sgn := -1) (by norm_num)).1 j
          have h_arg_eq : Complex.I * ((t * -θ_δ : ℝ) : ℂ) =
              Complex.I * ((-1 * (t * θ_δ) : ℝ) : ℂ) := by push_cast; ring
          rw [h_arg_eq]
          simp only [(by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte] at hg
          refine mem_forwardCone4D_of_coneGap_pos (lt_of_lt_of_le ?_ hg)
          split_ifs
          · linarith [hε.1, mul_nonneg (by positivity : 0 ≤ r₀ / 4)
              (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg ht.1 hθ_pos.le,
                by linarith [mul_le_of_le_one_left hθ_pos.le ht.2, hθ_pi8, Real.pi_pos]⟩)]
          · linarith [hδ0]
        · refine tubeFn_complexBoost01_imag_eq hT_holo hT_lor
            (fun j ↦ by rw [imVec4_genTubeDiff]; exact hm_im j) θ_δ fun t ht j ↦ ?_
          have hg := (h_patch_geom hy hε.1.le hε.2.le
            (mul_nonneg ht.1 hθ_pos.le) (mul_le_of_le_one_left hθ_pos.le ht.2)
            (sgn := 1) (by norm_num)).1 j
          simp only [↓reduceIte, one_mul] at hg
          refine mem_forwardCone4D_of_coneGap_pos (lt_of_lt_of_le ?_ hg)
          split_ifs
          · linarith [hε.1, mul_nonneg (by positivity : 0 ≤ r₀ / 4)
              (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg ht.1 hθ_pos.le,
                by linarith [mul_le_of_le_one_left hθ_pos.le ht.2, hθ_pi8, Real.pi_pos]⟩)]
          · linarith [hδ0]
    rw [hpt_eq]
    have hc_gen : Continuous (genTubeDiff m (twoParamIm m i₀ η₀ δ ε)) :=
      continuous_pi fun j ↦ continuous_pi fun μ ↦ by dsimp [genTubeDiff]; fun_prop
    have hc_T1 : Continuous (fun y ↦ T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) :=
      hT_holo.continuousOn.comp_continuous (hc_gen.comp (permEquivN (m + 1) σ).continuous)
        (fun y j ↦ by rw [imVec4_genTubeDiff]; exact hm_im j)
    have hc_T2 : Continuous (fun y ↦ T (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y)) :=
      hT_holo.continuousOn.comp_continuous hc_gen
        (fun y j ↦ by rw [imVec4_genTubeDiff]; exact hm_im j)
    exact (G.continuous.mul (hc_T1.sub hc_T2)).aestronglyMeasurable
  · refine eventually_of_mem hIoo_mem fun ε hε ↦ Eventually.of_forall fun y ↦ ?_
    by_cases hy : G y = 0
    · simp [hy]
    · have hb_pos := (hT_bound_pt hy hε.1.le hε.2.le (sgn := 1) (by norm_num)).2
      simp only [↓reduceIte, one_mul] at hb_pos
      have hb_neg := (hT_bound_pt hy hε.1.le hε.2.le (sgn := -1) (by norm_num)).2
      have hneg_arg : Complex.I * ((-1 * θ_δ : ℝ) : ℂ) = -Complex.I * (θ_δ : ℂ) := by
        push_cast; ring
      simp only [(by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte, hneg_arg] at hb_neg
      rw [norm_mul]
      calc ‖G y‖ * ‖T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
              (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) -
            T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
              (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y))‖
          ≤ ‖G y‖ * (M_bd + M_bd) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb_neg hb_pos)) (norm_nonneg _)
        _ = (2 * M_bd) * ‖G y‖ := by ring
  · refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : G y = 0
    · simp [hy]
    · have hw_pos0 := (hT_bound_pt hy le_rfl zero_le_one (sgn := 1) (by norm_num)).1
      simp only [↓reduceIte, one_mul] at hw_pos0
      have hw_neg0 := (hT_bound_pt hy le_rfl zero_le_one (sgn := -1) (by norm_num)).1
      have hneg_arg : Complex.I * ((-1 * θ_δ : ℝ) : ℂ) = -Complex.I * (θ_δ : ℂ) := by
        push_cast; ring
      simp only [(by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte, hneg_arg] at hw_neg0
      have hsw0 := genTubeDiff_zero_act_swap_eq i hi η₀ δ y
      have hoverlap : genTubeDiff m (twoParamIm m i₀ η₀ δ 0) y ∈ tiltSwapOverlap m i hi θ_δ := by
        refine ⟨hw_pos0, ?_⟩
        dsimp only at hsw0
        rwa [hsw0]
      have hwb8 := tubeFn_tilt_swap_eq_of_o4_and_perm hT_holo (ho4 (m + 1)) (hlaws.perm (m + 1))
        hBridge i hi hθ_pos hθ_pi4 hoverlap
      have hc1 : Continuous (fun ε : ℝ ↦ complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
          (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        dsimp [complexBoost01Act, genTubeDiff, twoParamIm]
        split_ifs <;> fun_prop
      have hc2 : Continuous (fun ε : ℝ ↦ complexBoost01Act m (Complex.I * (θ_δ : ℂ))
          (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y)) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        dsimp [complexBoost01Act, genTubeDiff, twoParamIm]
        split_ifs <;> fun_prop
      have ht1 : Tendsto (fun ε : ℝ ↦ T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
          (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) (permEquivN (m + 1) σ y))))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
            (genTubeDiff m (twoParamIm m i₀ η₀ δ 0) (permEquivN (m + 1) σ y))))) :=
        (ContinuousAt.comp (x := (0 : ℝ))
          (hT_holo.continuousOn.continuousAt ((isOpen_forwardTubeSet m).mem_nhds hw_neg0))
          hc1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun ε : ℝ ↦ T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
          (genTubeDiff m (twoParamIm m i₀ η₀ δ ε) y)))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
            (genTubeDiff m (twoParamIm m i₀ η₀ δ 0) y)))) :=
        (ContinuousAt.comp (x := (0 : ℝ))
          (hT_holo.continuousOn.continuousAt ((isOpen_forwardTubeSet m).mem_nhds hw_pos0))
          hc2.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hlim_eq : T (complexBoost01Act m (-Complex.I * (θ_δ : ℂ))
            (genTubeDiff m (twoParamIm m i₀ η₀ δ 0) (permEquivN (m + 1) σ y))) -
          T (complexBoost01Act m (Complex.I * (θ_δ : ℂ))
            (genTubeDiff m (twoParamIm m i₀ η₀ δ 0) y)) = 0 := by
        dsimp only at hsw0
        change T _ = T _ at hwb8
        rw [← hsw0, hwb8, sub_self]
      have ht_sub := (ht1.sub ht2).const_mul (G y)
      rwa [hlim_eq, mul_zero] at ht_sub

/-- Finite-product `ContDiff` helper (avoids `Function.prod` namespace ambiguity). -/
private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (f i)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : E ↦ ∏ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : E ↦ (1 : ℝ)))
  | cons a t ha ih =>
    have hfun : (fun x : E ↦ ∏ b ∈ Finset.cons a t ha, f b x) =
        fun x : E ↦ f a x * ∏ b ∈ t, f b x := by
      funext x; simp [Finset.prod_cons]
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).mul
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Smooth affine box bump `∏_{a, μ} φ(2 - (x a μ - x₀ a μ)/ρ) * φ(2 + (x a μ - x₀ a μ)/ρ)`. -/
private def locBoxBump (n : ℕ) (x₀ : SpacetimeN n) (ρ : ℝ) (x : SpacetimeN n) : ℝ :=
  ∏ a : Fin n, ∏ μ : Fin 4,
    Real.smoothTransition (2 - (x a μ - x₀ a μ) / ρ) *
      Real.smoothTransition (2 + (x a μ - x₀ a μ) / ρ)

private lemma locBoxBump_props {n : ℕ} (x₀ : SpacetimeN n) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (locBoxBump n x₀ ρ) ∧
    HasCompactSupport (locBoxBump n x₀ ρ) ∧
    (∀ x ∈ Metric.ball x₀ ρ, locBoxBump n x₀ ρ x = 1) ∧
    (∀ x : SpacetimeN n, locBoxBump n x₀ ρ x ≠ 0 → x ∈ Metric.closedBall x₀ (2 * ρ)) := by
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (locBoxBump n x₀ ρ) := by
    unfold locBoxBump
    refine contDiff_finset_prod Finset.univ fun a _ ↦
      contDiff_finset_prod Finset.univ fun μ _ ↦ ?_
    have hc_coord : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN n ↦ x a μ) := by fun_prop
    have hc1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN n ↦ 2 - (x a μ - x₀ a μ) / ρ) :=
      contDiff_const.sub ((hc_coord.sub contDiff_const).div_const ρ)
    have hc2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN n ↦ 2 + (x a μ - x₀ a μ) / ρ) :=
      contDiff_const.add ((hc_coord.sub contDiff_const).div_const ρ)
    exact (Real.smoothTransition.contDiff.comp hc1).mul (Real.smoothTransition.contDiff.comp hc2)
  have hsupp : ∀ x : SpacetimeN n, locBoxBump n x₀ ρ x ≠ 0 → x ∈ Metric.closedBall x₀ (2 * ρ) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro μ
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
    unfold locBoxBump at hx
    have ha := (Finset.prod_ne_zero_iff.mp hx) a (Finset.mem_univ a)
    have hμ := (Finset.prod_ne_zero_iff.mp ha) μ (Finset.mem_univ μ)
    have h1 : Real.smoothTransition (2 - (x a μ - x₀ a μ) / ρ) ≠ 0 := left_ne_zero_of_mul hμ
    have h2 : Real.smoothTransition (2 + (x a μ - x₀ a μ) / ρ) ≠ 0 := right_ne_zero_of_mul hμ
    have hp1 : 0 < 2 - (x a μ - x₀ a μ) / ρ := by
      by_contra hle; exact h1 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
    have hp2 : 0 < 2 + (x a μ - x₀ a μ) / ρ := by
      by_contra hle; exact h2 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
    have hd1 : x a μ - x₀ a μ < 2 * ρ := (div_lt_iff₀ hρ).mp (by linarith)
    have hd2 : -(2 * ρ) < x a μ - x₀ a μ := by
      have : -2 < (x a μ - x₀ a μ) / ρ := by linarith
      linarith [(lt_div_iff₀ hρ).mp this]
    exact (abs_lt.mpr ⟨hd2, hd1⟩).le
  have hcs : HasCompactSupport (locBoxBump n x₀ ρ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * ρ))
      fun x hx ↦ hsupp x (Function.mem_support.mp hx)
  refine ⟨hcd, hcs, fun x hx ↦ ?_, hsupp⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  unfold locBoxBump
  refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun μ _ ↦ ?_
  have hc : |x a μ - x₀ a μ| < ρ :=
    lt_of_le_of_lt ((norm_le_pi_norm ((x - x₀) a) μ).trans (norm_le_pi_norm (x - x₀) a)) hx
  have hd := abs_lt.mp hc
  have h1 : 1 ≤ 2 - (x a μ - x₀ a μ) / ρ := by
    have : (x a μ - x₀ a μ) / ρ < 1 := (div_lt_one hρ).mpr hd.2
    linarith
  have h2 : 1 ≤ 2 + (x a μ - x₀ a μ) / ρ := by
    have : -1 < (x a μ - x₀ a μ) / ρ := (lt_div_iff₀ hρ).mpr (by linarith [hd.1])
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

/-- Step 3B: Locality of `wightmanOfOffDiag` for any `H : SchwartzMap` vanishing outside a compact
    set `K` on which `x i₀.succ - x i₀.castSucc` is strictly spacelike. -/
private lemma locality_of_compact_spacelike_support
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {m : ℕ} (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    {K : Set (SpacetimeN (m + 1))} (hK_cpt : IsCompact K)
    (hK_sp : ∀ x ∈ K, minkowskiSq4 (x (⟨i.1, by omega⟩ : Fin m).succ - x (⟨i.1, by omega⟩ : Fin m).castSucc) < 0)
    (H : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hH_supp : ∀ x : SpacetimeN (m + 1), x ∉ K → H x = 0) :
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
    wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1) (schwartzPermN (m + 1) σ H) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1) H := by
  intro σ
  classical
  let i₀ : Fin m := ⟨i.1, by omega⟩
  let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1)
  -- Around each `α : K`, pick `(Λ_α, r_α, ρ_α)` mapping `closedBall α (2 * ρ_α)` into an axis-1 patch
  have hex_patch : ∀ α : K, ∃ (Λ : ProperOrthochronousLorentz4) (r₀ ρ : ℝ),
      0 < r₀ ∧ 0 < ρ ∧
      ∀ x ∈ Metric.closedBall α.1 (2 * ρ),
        |(lorentzEquivN (m + 1) Λ x) i₀.succ 0 - (lorentzEquivN (m + 1) Λ x) i₀.castSucc 0| ≤ r₀ / 4 ∧
        r₀ / 2 ≤ (lorentzEquivN (m + 1) Λ x) i₀.succ 1 - (lorentzEquivN (m + 1) Λ x) i₀.castSucc 1 := by
    intro α
    have hsp := hK_sp α.1 α.2
    obtain ⟨Λ, hΛ⟩ := spacelike_eq_lorentz_spatial_axis1 hsp
    let r₀ : ℝ := Real.sqrt (-minkowskiSq4 (α.1 i₀.succ - α.1 i₀.castSucc))
    have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
    let Φ : SpacetimeN (m + 1) → Spacetime4 :=
      fun x ↦ (lorentzEquivN (m + 1) Λ x) i₀.succ - (lorentzEquivN (m + 1) Λ x) i₀.castSucc
    have hΦ_cont : Continuous Φ :=
      ((continuous_apply i₀.succ).comp (lorentzEquivN (m + 1) Λ).continuous).sub
        ((continuous_apply i₀.castSucc).comp (lorentzEquivN (m + 1) Λ).continuous)
    have hΦ_α : Φ α.1 = ![0, r₀, 0, 0] := by
      dsimp [Φ, lorentzEquivN]
      change Matrix.mulVec Λ.mat (α.1 i₀.succ) - Matrix.mulVec Λ.mat (α.1 i₀.castSucc) = _
      rw [← Matrix.mulVec_sub]; exact hΛ
    let U_α : Set (SpacetimeN (m + 1)) :=
      {x | |Φ x 0| < r₀ / 4 ∧ r₀ / 2 < Φ x 1}
    have hU_open : IsOpen U_α :=
      (isOpen_lt (continuous_abs.comp ((continuous_apply 0).comp hΦ_cont)) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_apply 1).comp hΦ_cont))
    have hα_U : α.1 ∈ U_α := by
      change |Φ α.1 0| < r₀ / 4 ∧ r₀ / 2 < Φ α.1 1
      rw [hΦ_α]
      refine ⟨by simp; positivity, by simp; linarith⟩
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU_open α.1 hα_U
    refine ⟨Λ, r₀, δ₀ / 3, hr₀, by positivity, fun x hx ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball α.1 δ₀ :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    obtain ⟨h0, h1⟩ := hball hx_ball
    exact ⟨h0.le, h1.le⟩
  choose Λ_fn r_fn ρ_fn hr_pos hρ_pos hpatch_ball using hex_patch
  obtain ⟨s, hs_cov⟩ := hK_cpt.elim_finite_subcover (fun α : K ↦ Metric.ball α.1 (ρ_fn α))
    (fun α ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩)
  -- Each single bump patch satisfies `W (swap Q₁) = W Q₁` via `wightmanOfOffDiag_lorentz` + `locality_on_axis1_patch`
  have hsingle : ∀ (α : K) (Q₁ : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      (∀ x : SpacetimeN (m + 1), Q₁ x ≠ 0 → x ∈ Metric.closedBall α.1 (2 * ρ_fn α)) →
      W (schwartzPermN (m + 1) σ Q₁) = W Q₁ := by
    intro α Q₁ hQ₁
    let Λ := Λ_fn α
    let Q' : SchwartzMap (SpacetimeN (m + 1)) ℂ := schwartzLorentzN (m + 1) Λ⁻¹ Q₁
    have hQ₁_eq : schwartzLorentzN (m + 1) Λ Q' = Q₁ := by
      ext x
      change Q₁ (lorentzEquivN (m + 1) Λ⁻¹ (lorentzEquivN (m + 1) Λ x)) = Q₁ x
      congr 1; ext k μ
      change Matrix.mulVec Λ.invMat (Matrix.mulVec Λ.mat (x k)) μ = x k μ
      rw [Matrix.mulVec_mulVec, Λ.hinv_mul, Matrix.one_mulVec]
    have hcomm : schwartzLorentzN (m + 1) Λ (schwartzPermN (m + 1) σ Q') =
        schwartzPermN (m + 1) σ (schwartzLorentzN (m + 1) Λ Q') := by
      ext x; rfl
    let B_y : ℝ := 1 + ‖(lorentzEquivN (m + 1) Λ : SpacetimeN (m + 1) →L[ℝ] SpacetimeN (m + 1))‖ *
      (‖α.1‖ + 2 * ρ_fn α)
    have hBy_pos : 0 < B_y := by
      have := hρ_pos α
      dsimp [B_y]; positivity
    have hQ'_patch : ∀ y : SpacetimeN (m + 1), Q' y ≠ 0 →
        |y i₀.succ 0 - y i₀.castSucc 0| ≤ r_fn α / 4 ∧
        r_fn α / 2 ≤ y i₀.succ 1 - y i₀.castSucc 1 ∧
        ‖y‖ ≤ B_y := by
      intro y hy
      let x : SpacetimeN (m + 1) := lorentzEquivN (m + 1) Λ⁻¹ y
      have hx_ne : Q₁ x ≠ 0 := hy
      have hx_ball : x ∈ Metric.closedBall α.1 (2 * ρ_fn α) := hQ₁ x hx_ne
      have hy_eq : lorentzEquivN (m + 1) Λ x = y := by
        ext k μ
        change Matrix.mulVec Λ.mat (Matrix.mulVec Λ.invMat (y k)) μ = y k μ
        rw [Matrix.mulVec_mulVec, Λ.hmul_inv, Matrix.one_mulVec]
      obtain ⟨h0, h1⟩ := hpatch_ball α x hx_ball
      rw [hy_eq] at h0 h1
      refine ⟨h0, h1, ?_⟩
      rw [← hy_eq]
      have hx_norm : ‖x‖ ≤ ‖α.1‖ + 2 * ρ_fn α := by
        have htri : ‖x‖ ≤ ‖x - α.1‖ + ‖α.1‖ := by
          calc ‖x‖ = ‖(x - α.1) + α.1‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - α.1‖ + ‖α.1‖ := norm_add_le _ _
        have hd : ‖x - α.1‖ ≤ 2 * ρ_fn α := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
        linarith
      calc ‖(lorentzEquivN (m + 1) Λ : SpacetimeN (m + 1) →L[ℝ] SpacetimeN (m + 1)) x‖
          ≤ ‖(lorentzEquivN (m + 1) Λ : SpacetimeN (m + 1) →L[ℝ] SpacetimeN (m + 1))‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ x
        _ ≤ ‖(lorentzEquivN (m + 1) Λ : SpacetimeN (m + 1) →L[ℝ] SpacetimeN (m + 1))‖ *
              (‖α.1‖ + 2 * ρ_fn α) :=
            mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ ≤ B_y := by dsimp [B_y]; linarith
    have hloc_Q' := locality_on_axis1_patch hC₀ hlaws ho4 hreal i hi (hr_pos α) hBy_pos Q' hQ'_patch
    dsimp only at hloc_Q'
    calc W (schwartzPermN (m + 1) σ Q₁)
        = W (schwartzPermN (m + 1) σ (schwartzLorentzN (m + 1) Λ Q')) := by rw [hQ₁_eq]
      _ = W (schwartzLorentzN (m + 1) Λ (schwartzPermN (m + 1) σ Q')) := by rw [hcomm]
      _ = W (schwartzPermN (m + 1) σ Q') := wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal (m + 1) Λ _
      _ = W Q' := hloc_Q'
      _ = W (schwartzLorentzN (m + 1) Λ Q') :=
          (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal (m + 1) Λ Q').symm
      _ = W Q₁ := by rw [hQ₁_eq]
  -- Induct over the finite subcover `t : Finset K`
  have hind : ∀ (t : Finset K) (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      (∀ x : SpacetimeN (m + 1), Q x ≠ 0 → ∃ α ∈ t, locBoxBump (m + 1) α.1 (ρ_fn α) x = 1) →
      W (schwartzPermN (m + 1) σ Q) = W Q := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro Q hQ
      have hQ0 : Q = 0 := by
        ext x
        by_contra hx
        obtain ⟨α, hα, _⟩ := hQ x hx
        exact Finset.notMem_empty α hα
      have hsw0 : schwartzPermN (m + 1) σ (0 : SchwartzMap (SpacetimeN (m + 1)) ℂ) = 0 := by
        ext x; rfl
      rw [hQ0, hsw0]
    | @insert a t ha ih =>
      intro Q hQ
      obtain ⟨hcd_a, hcs_a, _, hsupp_a⟩ := locBoxBump_props a.1 (hρ_pos a)
      let f₁ : SpacetimeN (m + 1) → ℂ := fun x ↦ ((locBoxBump (m + 1) a.1 (ρ_fn a) x : ℝ) : ℂ) * Q x
      have hf₁_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) f₁ :=
        (Complex.ofRealCLM.contDiff.comp hcd_a).mul Q.smooth'
      have hf₁_cs : HasCompactSupport f₁ := by
        refine HasCompactSupport.of_support_subset_isCompact hcs_a ?_
        intro x hx
        rw [Function.mem_support] at hx
        exact subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ hx (by simp [f₁, h0]))
      let Q₁ : SchwartzMap (SpacetimeN (m + 1)) ℂ := hf₁_cs.toSchwartzMap hf₁_cd
      have hQ₁_apply : ∀ x, Q₁ x = ((locBoxBump (m + 1) a.1 (ρ_fn a) x : ℝ) : ℂ) * Q x :=
        fun x ↦ HasCompactSupport.toSchwartzMap_toFun hf₁_cs hf₁_cd x
      let Q₂ : SchwartzMap (SpacetimeN (m + 1)) ℂ := Q - Q₁
      have hQ_decomp : Q = Q₁ + Q₂ := by ext x; simp [Q₂]
      have hsw_add : schwartzPermN (m + 1) σ (Q₁ + Q₂) =
          schwartzPermN (m + 1) σ Q₁ + schwartzPermN (m + 1) σ Q₂ := by
        ext x; rfl
      have hW₁ : W (schwartzPermN (m + 1) σ Q₁) = W Q₁ := by
        refine hsingle a Q₁ fun x hx ↦ hsupp_a x ?_
        rw [hQ₁_apply] at hx
        intro h0; exact hx (by simp [h0])
      have hW₂ : W (schwartzPermN (m + 1) σ Q₂) = W Q₂ := by
        refine ih Q₂ fun x hx ↦ ?_
        have hQx : Q x ≠ 0 := by
          intro h0; apply hx
          change Q x - Q₁ x = 0
          rw [hQ₁_apply, h0, mul_zero, sub_self]
        have hba_ne1 : locBoxBump (m + 1) a.1 (ρ_fn a) x ≠ 1 := by
          intro h1; apply hx
          change Q x - Q₁ x = 0
          rw [hQ₁_apply, h1, Complex.ofReal_one, one_mul, sub_self]
        obtain ⟨α, hα_mem, hα1⟩ := hQ x hQx
        rcases Finset.mem_insert.mp hα_mem with rfl | hα_t
        · exact absurd hα1 hba_ne1
        · exact ⟨α, hα_t, hα1⟩
      rw [hQ_decomp, hsw_add, map_add, map_add, hW₁, hW₂]
  refine hind s H fun x hx ↦ ?_
  have hx_K : x ∈ K := by by_contra hnot; exact hx (hH_supp x hnot)
  have hx_cov := hs_cov hx_K
  rw [Set.mem_iUnion₂] at hx_cov
  obtain ⟨α, hα_s, hx_ball⟩ := hx_cov
  exact ⟨α, hα_s, (locBoxBump_props α.1 (hρ_pos α)).2.2.1 x hx_ball⟩

/-! ### Step 3C. Smooth Box & Spacelike-Cone Cutoffs and Flatness Convergence (`k → ∞`) -/

private lemma contDiff_top_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv k g) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  have heq : iteratedDeriv m (iteratedDeriv k g) = iteratedDeriv (m + k) g := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  rw [heq]
  exact hg.differentiable_iteratedDeriv (m + k) (by exact_mod_cast WithTop.coe_lt_top (m + k))

private lemma iteratedDeriv_finset_sum {ι : Type*} (S_fin : Finset ι) (g_fn : ι → ℝ → ℂ)
    (hcd_s : ∀ a ∈ S_fin, ContDiff ℝ (↑(⊤ : ℕ∞)) (g_fn a)) (r : ℕ) (x₀ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ ∑ a ∈ S_fin, g_fn a t) ∧
      iteratedDeriv r (fun t : ℝ ↦ ∑ a ∈ S_fin, g_fn a t) x₀ =
        ∑ a ∈ S_fin, iteratedDeriv r (g_fn a) x₀ := by
  induction S_fin using Finset.cons_induction with
  | empty =>
    exact ⟨by simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ℝ ↦ (0 : ℂ))),
      by simp [iteratedDeriv_const]⟩
  | cons a s ha ih =>
    obtain ⟨hc_rest, hi_rest⟩ := ih (fun b hb ↦ hcd_s b (Finset.mem_cons_of_mem hb))
    have hc_a := hcd_s a (Finset.mem_cons_self a s)
    have hfun : (fun t : ℝ ↦ ∑ b ∈ Finset.cons a s ha, g_fn b t) =
        g_fn a + fun t ↦ ∑ b ∈ s, g_fn b t := by
      funext t; simp [Finset.sum_cons]
    refine ⟨by rw [hfun]; exact hc_a.add hc_rest, ?_⟩
    rw [hfun, iteratedDeriv_add (hc_a.contDiffAt.of_le (by exact_mod_cast le_top))
      (hc_rest.contDiffAt.of_le (by exact_mod_cast le_top)),
      Finset.sum_cons, hi_rest]

private lemma pow_cumDerivCLM_apply {m : ℕ} (V : Fin m → Spacetime4) :
    ∀ (r : ℕ) (G : SchwartzMap (SpacetimeN (m + 1)) ℂ) (x : SpacetimeN (m + 1)),
      (((cumDerivCLM m V) ^ r) G) x =
        iteratedDeriv r (fun t : ℝ ↦ G (x + t • cumShiftVec m V)) 0
  | 0, G, x => by simp
  | r + 1, G, x => by
    rw [pow_succ]
    change (((cumDerivCLM m V) ^ r) (cumDerivCLM m V G)) x = _
    rw [pow_cumDerivCLM_apply V r (cumDerivCLM m V G) x, iteratedDeriv_succ']
    congr 1
    funext t
    have hd_path : HasDerivAt (fun s : ℝ ↦ x + s • cumShiftVec m V) (cumShiftVec m V) t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const (cumShiftVec m V)).const_add x
    have hcomp := (G.hasFDerivAt (x + t • cumShiftVec m V)).comp_hasDerivAt t hd_path
    exact hcomp.deriv.symm

/-- Global supremum bound `M_φ r ≥ 1` on `‖iteratedDeriv r Real.smoothTransition y‖` over all `y : ℝ`. -/
private lemma exists_norm_iteratedDeriv_smoothTransition_bound :
    ∃ M_φ : ℕ → ℝ, (∀ r : ℕ, 1 ≤ M_φ r) ∧
      ∀ (r : ℕ) (y : ℝ), ‖iteratedDeriv r Real.smoothTransition y‖ ≤ M_φ r := by
  have hex : ∀ r : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ y : ℝ, ‖iteratedDeriv r Real.smoothTransition y‖ ≤ M := by
    intro r
    have hcont : Continuous (iteratedDeriv r Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv r
        (by exact_mod_cast le_top)
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 2)) hcont.norm.continuousOn
    refine ⟨max 1 ‖iteratedDeriv r Real.smoothTransition y₀‖, le_max_left _ _, fun y ↦ ?_⟩
    by_cases hy0 : y < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 y] (fun _ : ℝ ↦ (0 : ℝ)) :=
        eventually_of_mem (Iio_mem_nhds hy0) fun u hu ↦
          Real.smoothTransition.zero_of_nonpos (Set.mem_Iio.mp hu).le
      rw [(hev.iteratedDeriv r).eq_of_nhds, iteratedDeriv_const]
      split_ifs <;> simp only [norm_zero] <;> linarith [le_max_left (1 : ℝ) ‖iteratedDeriv r Real.smoothTransition y₀‖]
    · by_cases hy1 : 1 < y
      · have hev : Real.smoothTransition =ᶠ[𝓝 y] (fun _ : ℝ ↦ (1 : ℝ)) :=
          eventually_of_mem (Ioi_mem_nhds hy1) fun u hu ↦
            Real.smoothTransition.one_of_one_le (Set.mem_Ioi.mp hu).le
        rw [(hev.iteratedDeriv r).eq_of_nhds, iteratedDeriv_const]
        split_ifs
        · rw [Real.norm_eq_abs, abs_one]; exact le_max_left _ _
        · rw [norm_zero]; linarith [le_max_left (1 : ℝ) ‖iteratedDeriv r Real.smoothTransition y₀‖]
      · have hmem : y ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
        exact (hy₀ hmem).trans (le_max_right _ _)
  choose M_φ hM1 hM using hex
  exact ⟨M_φ, hM1, hM⟩

private def quadBoundRec (M_φ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => M_φ k
  | r + 1, k => (2 : ℝ) ^ (r + 1) * max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1))

/-- 1D quadratic chain-rule bound: for `P(t) = c₀ + c₁ t + c₂ t²` with `1 ≤ B`, `|c₁| ≤ B`, and
    `2 |c₂| ≤ B`, `‖iteratedDeriv r (fun t ↦ Real.smoothTransition (P t)) 0‖ ≤ C_quad r * B ^ r`. -/
private lemma exists_norm_iteratedDeriv_comp_quad_bound :
    ∃ C_quad : ℕ → ℝ, (∀ r : ℕ, 1 ≤ C_quad r) ∧
      ∀ (r : ℕ) (c₀ c₁ c₂ B : ℝ), 1 ≤ B → |c₁| ≤ B → 2 * |c₂| ≤ B →
        ‖iteratedDeriv r (fun t : ℝ ↦ Real.smoothTransition (c₀ + c₁ * t + c₂ * t ^ 2)) 0‖ ≤
          C_quad r * B ^ r := by
  obtain ⟨M_φ, hM1, hM⟩ := exists_norm_iteratedDeriv_smoothTransition_bound
  have hC_ge1 : ∀ r k : ℕ, 1 ≤ quadBoundRec M_φ r k := by
    intro r; induction r with
    | zero => intro k; exact hM1 k
    | succ r ih =>
      intro k; simp only [quadBoundRec]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
      have hm : 1 ≤ max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) :=
        (ih k).trans (le_max_left _ _)
      nlinarith
  have hC_mono : ∀ {q r : ℕ}, q ≤ r → ∀ k : ℕ, quadBoundRec M_φ q k ≤ quadBoundRec M_φ r k := by
    intro q r hqr
    induction hqr with
    | refl => intro _; exact le_rfl
    | @step m _ ih =>
      intro k
      refine (ih k).trans ?_
      simp only [quadBoundRec]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hm : 0 ≤ max (quadBoundRec M_φ m k) (quadBoundRec M_φ m (k + 1)) :=
        (zero_le_one.trans (hC_ge1 m k)).trans (le_max_left _ _)
      calc quadBoundRec M_φ m k
          ≤ 1 * max (quadBoundRec M_φ m k) (quadBoundRec M_φ m (k + 1)) := by
            rw [one_mul]; exact le_max_left _ _
        _ ≤ (2 : ℝ) ^ (m + 1) * max (quadBoundRec M_φ m k) (quadBoundRec M_φ m (k + 1)) :=
            mul_le_mul_of_nonneg_right h2 hm
  have hall : ∀ (r k : ℕ) (c₀ c₁ c₂ B : ℝ), 1 ≤ B → |c₁| ≤ B → 2 * |c₂| ≤ B →
      ‖iteratedDeriv r (fun t : ℝ ↦
        iteratedDeriv k Real.smoothTransition (c₀ + c₁ * t + c₂ * t ^ 2)) 0‖ ≤
        quadBoundRec M_φ r k * B ^ r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rcases r with _ | r
      · intro k c₀ c₁ c₂ B _ _ _
        simp only [iteratedDeriv_zero, pow_zero, mul_one]
        exact hM k _
      · intro k c₀ c₁ c₂ B hB1 hc₁ hc₂
        let P : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2
        let u : ℝ → ℝ := fun t ↦ c₁ + 2 * c₂ * t
        let v : ℝ → ℝ := fun t ↦ iteratedDeriv (k + 1) Real.smoothTransition (P t)
        have hderiv_eq : deriv (fun t : ℝ ↦ iteratedDeriv k Real.smoothTransition (P t)) =
            fun t ↦ u t * v t := by
          funext t
          have hdP : HasDerivAt P (u t) t := by
            dsimp [P, u]
            have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ t := by
              simpa [mul_one] using ((hasDerivAt_id t).const_mul c₁).const_add c₀
            have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (c₂ * (2 * t)) t := by
              simpa using (hasDerivAt_pow 2 t).const_mul c₂
            exact (h1.add h2).congr_deriv (by ring)
          have hdf : HasDerivAt (iteratedDeriv k Real.smoothTransition)
              (iteratedDeriv (k + 1) Real.smoothTransition (P t)) (P t) := by
            have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv k Real.smoothTransition) :=
              contDiff_top_iteratedDeriv Real.smoothTransition.contDiff k
            have hd := (hcd.differentiable (by decide)).differentiableAt (x := P t) |>.hasDerivAt
            rwa [← iteratedDeriv_succ] at hd
          have hc := hdf.comp t hdP
          rw [mul_comm] at hc
          exact hc.deriv
        rw [iteratedDeriv_succ', hderiv_eq]
        have hu_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) u := by dsimp [u]; fun_prop
        have hv_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) v := by
          dsimp [v, P]
          exact (contDiff_top_iteratedDeriv Real.smoothTransition.contDiff (k + 1)).comp (by fun_prop)
        have hmul := iteratedDeriv_mul (x := (0 : ℝ)) (n := r)
          (hu_cd.contDiffAt.of_le (by exact_mod_cast le_top))
          (hv_cd.contDiffAt.of_le (by exact_mod_cast le_top))
        change ‖iteratedDeriv r (u * v) 0‖ ≤ _
        rw [hmul]
        have hu_bd : ∀ j : ℕ, ‖iteratedDeriv j u 0‖ ≤ B := by
          intro j
          have hd1 : deriv u = fun _ : ℝ ↦ 2 * c₂ := by
            funext t; dsimp [u]
            have h := (((hasDerivAt_id t).const_mul (2 * c₂)).const_add c₁).deriv
            simpa only [id_eq, mul_one] using h
          rcases j with _ | _ | j
          · simp only [iteratedDeriv_zero, u, mul_zero, add_zero, Real.norm_eq_abs]; exact hc₁
          · rw [iteratedDeriv_succ', hd1, iteratedDeriv_zero, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact hc₂
          · rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]
            simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]
            linarith
        have hsum_choose : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        calc ‖∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * iteratedDeriv j u 0 * iteratedDeriv (r - j) v 0‖
            ≤ ∑ j ∈ Finset.range (r + 1),
                (r.choose j : ℝ) * (B * (quadBoundRec M_φ (r - j) (k + 1) * B ^ (r - j))) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
              rw [norm_mul, norm_mul, Real.norm_natCast, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul (hu_bd j)
                (ih (r - j) (Nat.lt_succ_of_le (Nat.sub_le r j)) (k + 1) c₀ c₁ c₂ B hB1 hc₁ hc₂)
                (norm_nonneg _) (by linarith)
        _ ≤ ∑ j ∈ Finset.range (r + 1),
              (r.choose j : ℝ) * (max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hC_le : quadBoundRec M_φ (r - j) (k + 1) ≤
                max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) :=
              (hC_mono (Nat.sub_le r j) (k + 1)).trans (le_max_right _ _)
            have hB_pow : B * B ^ (r - j) ≤ B ^ (r + 1) := by
              have h1 : B * B ^ (r - j) = B ^ (r - j + 1) := by rw [pow_succ']
              rw [h1]
              exact pow_le_pow_right₀ hB1 (by omega)
            calc B * (quadBoundRec M_φ (r - j) (k + 1) * B ^ (r - j))
                = quadBoundRec M_φ (r - j) (k + 1) * (B * B ^ (r - j)) := by ring
              _ ≤ max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1) :=
                  mul_le_mul hC_le hB_pow (by positivity)
                    ((zero_le_one.trans (hC_ge1 r k)).trans (le_max_left _ _))
        _ = (2 : ℝ) ^ r * max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1) := by
            rw [← Finset.sum_mul, hsum_choose]; ring
        _ ≤ quadBoundRec M_φ (r + 1) k * B ^ (r + 1) := by
            simp only [quadBoundRec]
            have h2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
            have hm_nn : 0 ≤ max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1) :=
              mul_nonneg ((zero_le_one.trans (hC_ge1 r k)).trans (le_max_left _ _)) (by positivity)
            calc (2 : ℝ) ^ r * max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1)
                = (2 : ℝ) ^ r * (max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1)) := by ring
              _ ≤ (2 : ℝ) ^ (r + 1) * (max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1)) :=
                  mul_le_mul_of_nonneg_right h2 hm_nn
              _ = (2 : ℝ) ^ (r + 1) * max (quadBoundRec M_φ r k) (quadBoundRec M_φ r (k + 1)) * B ^ (r + 1) := by ring
  exact ⟨fun r ↦ quadBoundRec M_φ r 0, fun r ↦ hC_ge1 r 0,
    fun r c₀ c₁ c₂ B hB1 hc₁ hc₂ ↦ hall r 0 c₀ c₁ c₂ B hB1 hc₁ hc₂⟩

/-- Causal-complement vanishing predicate for adjacent difference `i₀` in `SpacetimeN (m + 1)`. -/
private def SpacelikeVanishN (m : ℕ) (i₀ : Fin m)
    (G : SchwartzMap (SpacetimeN (m + 1)) ℂ) : Prop :=
  ∀ x : SpacetimeN (m + 1), 0 ≤ minkowskiSq4 (x i₀.succ - x i₀.castSucc) → G x = 0

private lemma norm_cumShiftVec_act_le (m : ℕ) (i₀ : Fin m) :
    ‖cumShiftVec m (actSlotVec m i₀ timeAxisEta)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro μ
  dsimp [cumShiftVec, actSlotVec, timeAxisEta]
  simp only [apply_ite (fun w : Spacetime4 ↦ w μ), Pi.zero_apply]
  have hsum : (∑ l : Fin m, if l.1 < k.1 then (if l = i₀ then (![1, 0, 0, 0] : Spacetime4) μ else 0) else 0) =
      if i₀.1 < k.1 then (![1, 0, 0, 0] : Spacetime4) μ else 0 := by
    trans (∑ l : Fin m, if l = i₀ then (if i₀.1 < k.1 then (![1, 0, 0, 0] : Spacetime4) μ else 0) else 0)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l = i₀
      · subst hl; split_ifs <;> rfl
      · simp [hl]
    · simp
  rw [hsum]
  split_ifs <;> (fin_cases μ <;> norm_num)

private lemma spacelikeVanishN_D_spec {m : ℕ} (i₀ : Fin m)
    {G : SchwartzMap (SpacetimeN (m + 1)) ℂ} (hG : SpacelikeVanishN m i₀ G) :
    SpacelikeVanishN m i₀ (cumDerivCLM m (specSlotVec m i₀ timeAxisEta) G) := by
  intro x hx
  let v := cumShiftVec m (specSlotVec m i₀ timeAxisEta)
  have hzero : ∀ t : ℝ, G (x + t • v) = 0 := fun t ↦ by
    refine hG (x + t • v) ?_
    have hdiff : (x + t • v) i₀.succ - (x + t • v) i₀.castSucc = x i₀.succ - x i₀.castSucc := by
      ext μ
      have h := cumShiftVec_diff m (specSlotVec m i₀ timeAxisEta) x t i₀ μ
      dsimp [specSlotVec] at h
      simpa [v] using h
    rwa [hdiff]
  have hd1 : HasDerivAt (fun t : ℝ ↦ G (x + t • v))
      (cumDerivCLM m (specSlotVec m i₀ timeAxisEta) G x) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hG' : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
      simpa [zero_smul, add_zero] using G.hasFDerivAt x
    exact hG'.comp_hasDerivAt (0 : ℝ) hp
  have hd0 : HasDerivAt (fun t : ℝ ↦ G (x + t • v)) 0 0 := by
    have hc0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) 0 0 := hasDerivAt_const (0 : ℝ) (0 : ℂ)
    simpa only [funext hzero] using hc0
  exact hd1.unique hd0

private lemma spacelikeVanishN_D_act {m : ℕ} (i₀ : Fin m)
    {G : SchwartzMap (SpacetimeN (m + 1)) ℂ} (hG : SpacelikeVanishN m i₀ G) :
    SpacelikeVanishN m i₀ (cumDerivCLM m (actSlotVec m i₀ timeAxisEta) G) := by
  intro x hx
  let v_diff : Spacetime4 := x i₀.succ - x i₀.castSucc
  let v_act : SpacetimeN (m + 1) := cumShiftVec m (actSlotVec m i₀ timeAxisEta)
  let sgn : ℝ := if 0 ≤ v_diff 0 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_v0 : 0 ≤ sgn * v_diff 0 := by dsimp [sgn]; split_ifs <;> linarith
  let γ : ℝ → SpacetimeN (m + 1) := fun t ↦ x + (t * sgn) • v_act
  have hγ_diff : ∀ t : ℝ, (γ t) i₀.succ - (γ t) i₀.castSucc =
      ![v_diff 0 + t * sgn, v_diff 1, v_diff 2, v_diff 3] := by
    intro t; ext μ
    have h := cumShiftVec_diff m (actSlotVec m i₀ timeAxisEta) x (t * sgn) i₀ μ
    dsimp [actSlotVec] at h
    simp only [↓reduceIte] at h
    fin_cases μ <;> (dsimp [γ, v_act, v_diff, timeAxisEta] at h ⊢; simpa using h)
  have hγ_zero : ∀ t ∈ Set.Ici (0 : ℝ), G (γ t) = 0 := by
    intro t ht
    refine hG (γ t) ?_
    rw [hγ_diff t]
    unfold minkowskiSq4 at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have ht0 : 0 ≤ t := ht
    have h1 : (v_diff 0 + t * sgn) ^ 2 =
        (v_diff 0) ^ 2 + 2 * t * (sgn * v_diff 0) + t ^ 2 * sgn ^ 2 := by ring
    rw [h1, hsgn_sq]
    nlinarith [mul_nonneg ht0 hsgn_v0, sq_nonneg t]
  have hderiv_path : HasDerivAt (fun t : ℝ ↦ G (γ t))
      (sgn • (cumDerivCLM m (actSlotVec m i₀ timeAxisEta) G x)) 0 := by
    have hγ' : HasDerivAt γ (sgn • v_act) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t * sgn) • v_act) (sgn • v_act) 0 := by
        simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const sgn).smul_const v_act
      simpa [γ, zero_mul, zero_smul, add_zero] using hlin.const_add x
    have hG' : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by simpa [γ] using G.hasFDerivAt x
    have hcomp := hG'.comp_hasDerivAt 0 hγ'
    rwa [map_smul] at hcomp
  let u_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u_seq k := fun k ↦ by dsimp [u_seq]; positivity
  have hu_tend : Tendsto u_seq atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [u_seq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun k ↦ (hu_pos k).ne')
  have hslope_tend := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_path).comp hu_tend
  have hslope_zero : ((fun t : ℝ ↦ t⁻¹ • (G (γ (0 + t)) - G (γ 0))) ∘ u_seq) = fun _ ↦ 0 := by
    funext k; dsimp only [Function.comp_apply]
    rw [zero_add, hγ_zero (u_seq k) (hu_pos k).le, hγ_zero 0 (le_rfl : (0 : ℝ) ≤ 0), sub_self, smul_zero]
  rw [hslope_zero] at hslope_tend
  have heq : sgn • (cumDerivCLM m (actSlotVec m i₀ timeAxisEta) G x) = 0 :=
    tendsto_nhds_unique hslope_tend tendsto_const_nhds
  exact (smul_eq_zero.mp heq).resolve_left hsgn_ne

private lemma spacelikeVanishN_iter {m : ℕ} (i₀ : Fin m)
    {F : SchwartzMap (SpacetimeN (m + 1)) ℂ} (hF : SpacelikeVanishN m i₀ F) (q b : ℕ) :
    SpacelikeVanishN m i₀
      (((cumDerivCLM m (actSlotVec m i₀ timeAxisEta)) ^ b)
        (((cumDerivCLM m (specSlotVec m i₀ timeAxisEta)) ^ q) F)) := by
  have hq : SpacelikeVanishN m i₀ (((cumDerivCLM m (specSlotVec m i₀ timeAxisEta)) ^ q) F) := by
    induction q with
    | zero => simpa using hF
    | succ q ih =>
      rw [pow_succ']
      exact spacelikeVanishN_D_spec i₀ ih
  induction b with
  | zero => simpa using hq
  | succ b ih =>
    rw [pow_succ']
    exact spacelikeVanishN_D_act i₀ ih

/-- All-`n` light-cone flatness + rapid decay bound: for every `M_pow N : ℕ` and every `G` with
    `SpacelikeVanishN m i₀ G`, `(1 + ‖x‖)^M_pow * ‖G x‖ ≤ C * r^N` wherever `r ≤ 1`. -/
private lemma spacelikeVanishN_flat_bound {m : ℕ} (i₀ : Fin m) (M_pow N : ℕ) :
    ∀ (G : SchwartzMap (SpacetimeN (m + 1)) ℂ), SpacelikeVanishN m i₀ G →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SpacetimeN (m + 1),
        minkowskiSq4 (x i₀.succ - x i₀.castSucc) < 0 →
        Real.sqrt (-minkowskiSq4 (x i₀.succ - x i₀.castSucc)) ≤ 1 →
        (1 + ‖x‖) ^ M_pow * ‖G x‖ ≤
          C * (Real.sqrt (-minkowskiSq4 (x i₀.succ - x i₀.castSucc))) ^ N := by
  induction N with
  | zero =>
    intro G _
    let C₀ : ℝ := (2 : ℝ) ^ M_pow *
      (Finset.Iic ((M_pow, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
    refine ⟨C₀, by dsimp [C₀]; positivity, fun x _ _ ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact schwartz_one_add_pow_mul_le M_pow G x
  | succ N ih =>
    intro G hG
    let v_act : SpacetimeN (m + 1) := cumShiftVec m (actSlotVec m i₀ timeAxisEta)
    let G' : SchwartzMap (SpacetimeN (m + 1)) ℂ := cumDerivCLM m (actSlotVec m i₀ timeAxisEta) G
    obtain ⟨C', hC'_nn, hC'⟩ := ih G' (spacelikeVanishN_D_act i₀ hG)
    refine ⟨(2 : ℝ) ^ M_pow * C', by positivity, fun x hsp hr_le1 ↦ ?_⟩
    let v : Spacetime4 := x i₀.succ - x i₀.castSucc
    let r : ℝ := Real.sqrt (-minkowskiSq4 v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
    have hr_sq : r ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - (v 0) ^ 2 := by
      have h1 : r ^ 2 = -minkowskiSq4 v := Real.sq_sqrt (neg_pos.mpr hsp).le
      unfold minkowskiSq4 at h1; linarith
    let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
    have hs_sq : s ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := Real.sq_sqrt (by positivity)
    have hs_ge_r : r ≤ s := by
      have hle : r ^ 2 ≤ s ^ 2 := by nlinarith [hr_sq, hs_sq, sq_nonneg (v 0)]
      have h := sq_le_sq.mp hle
      rwa [abs_of_pos hr_pos, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have habs_lt_s : |v 0| < s := by
      have hlt : (v 0) ^ 2 < s ^ 2 := by nlinarith [hr_sq, hs_sq, sq_pos_of_pos hr_pos]
      have h := sq_lt_sq.mp hlt
      rwa [abs_of_pos (lt_of_lt_of_le hr_pos hs_ge_r)] at h
    let sgn : ℝ := if 0 ≤ v 0 then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hv0_eq : v 0 * sgn = |v 0| := by
      dsimp [sgn]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    let t₀ : ℝ := s - |v 0|
    have ht₀_pos : 0 < t₀ := sub_pos.mpr habs_lt_s
    have ht₀_le_r : t₀ ≤ r := by
      have hprod : t₀ * (s + |v 0|) = r ^ 2 := by
        dsimp [t₀]; nlinarith [hr_sq, hs_sq, sq_abs (v 0)]
      have hsum_ge : r ≤ s + |v 0| := by linarith [hs_ge_r, abs_nonneg (v 0)]
      nlinarith [ht₀_pos, hr_pos]
    let γ : ℝ → SpacetimeN (m + 1) := fun t ↦ x + (t * sgn) • v_act
    have hγ_diff : ∀ t : ℝ, (γ t) i₀.succ - (γ t) i₀.castSucc = ![v 0 + t * sgn, v 1, v 2, v 3] := by
      intro t; ext μ
      have h := cumShiftVec_diff m (actSlotVec m i₀ timeAxisEta) x (t * sgn) i₀ μ
      dsimp [actSlotVec] at h
      simp only [↓reduceIte] at h
      fin_cases μ <;> (dsimp [γ, v_act, v, timeAxisEta] at h ⊢; simpa using h)
    have hγ_t₀_cone : minkowskiSq4 ((γ t₀) i₀.succ - (γ t₀) i₀.castSucc) = 0 := by
      rw [hγ_diff t₀]; unfold minkowskiSq4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      have h1 : (v 0 + t₀ * sgn) * sgn = s := by
        calc (v 0 + t₀ * sgn) * sgn = v 0 * sgn + t₀ * sgn ^ 2 := by ring
          _ = |v 0| + (s - |v 0|) * 1 := by rw [hv0_eq, hsgn_sq]
          _ = s := by ring
      have hsum_sq : (v 0 + t₀ * sgn) ^ 2 = s ^ 2 := by
        calc (v 0 + t₀ * sgn) ^ 2 = (v 0 + t₀ * sgn) ^ 2 * sgn ^ 2 := by rw [hsgn_sq, mul_one]
          _ = ((v 0 + t₀ * sgn) * sgn) ^ 2 := by ring
          _ = s ^ 2 := by rw [h1]
      linarith [hs_sq, hsum_sq]
    have hG_t₀ : G (γ t₀) = 0 := hG (γ t₀) (by linarith [hγ_t₀_cone])
    let M_bnd : ℝ := ((2 : ℝ) ^ M_pow * C' * r ^ N) / (1 + ‖x‖) ^ M_pow
    have hderiv_γ : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ G (γ u)) (sgn • G' (γ t)) t := by
      intro t
      have hγ' : HasDerivAt γ (sgn • v_act) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (u * sgn) • v_act) (sgn • v_act) t := by
          simpa [one_mul] using ((hasDerivAt_id t).mul_const sgn).smul_const v_act
        simpa [γ] using hlin.const_add x
      have hcomp := (G.hasFDerivAt (γ t)).comp_hasDerivAt t hγ'
      rwa [map_smul] at hcomp
    have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ‖sgn • G' (γ t)‖ ≤ M_bnd := by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
      by_cases hlt : t < t₀
      · have hmsq_t : minkowskiSq4 ((γ t) i₀.succ - (γ t) i₀.castSucc) = (|v 0| + t) ^ 2 - s ^ 2 := by
          rw [hγ_diff t]; unfold minkowskiSq4
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
          have h2 : (v 0 + t * sgn) * sgn = |v 0| + t := by
            calc (v 0 + t * sgn) * sgn = v 0 * sgn + t * sgn ^ 2 := by ring
              _ = |v 0| + t := by rw [hv0_eq, hsgn_sq, mul_one]
          have h1 : (v 0 + t * sgn) ^ 2 = (|v 0| + t) ^ 2 := by
            calc (v 0 + t * sgn) ^ 2 = (v 0 + t * sgn) ^ 2 * sgn ^ 2 := by rw [hsgn_sq, mul_one]
              _ = ((v 0 + t * sgn) * sgn) ^ 2 := by ring
              _ = (|v 0| + t) ^ 2 := by rw [h2]
          linarith [hs_sq, h1]
        have hsp_t : minkowskiSq4 ((γ t) i₀.succ - (γ t) i₀.castSucc) < 0 := by
          rw [hmsq_t]
          have hsum_lt : |v 0| + t < s := by dsimp [t₀] at hlt; linarith
          have hsum_nn : 0 ≤ |v 0| + t := add_nonneg (abs_nonneg _) ht.1
          nlinarith
        have hr_t_le : Real.sqrt (-minkowskiSq4 ((γ t) i₀.succ - (γ t) i₀.castSucc)) ≤ r := by
          apply Real.sqrt_le_sqrt
          rw [hmsq_t]
          have hmsq_v : minkowskiSq4 v = (v 0) ^ 2 - s ^ 2 := by unfold minkowskiSq4; linarith [hs_sq]
          rw [hmsq_v]
          nlinarith [sq_abs (v 0), ht.1, abs_nonneg (v 0)]
        have hnorm_x : 1 + ‖x‖ ≤ 2 * (1 + ‖γ t‖) := by
          have htri : ‖x‖ ≤ ‖γ t‖ + ‖(t * sgn) • v_act‖ := by
            have hx_eq : x = γ t - (t * sgn) • v_act := by simp [γ]
            rw [hx_eq]; exact norm_sub_le _ _
          have hsmul_le : ‖(t * sgn) • v_act‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, mul_one, abs_of_nonneg ht.1]
            calc t * ‖v_act‖ ≤ 1 * 1 :=
                  mul_le_mul (ht.2.trans (ht₀_le_r.trans hr_le1))
                    (norm_cumShiftVec_act_le m i₀) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          linarith [norm_nonneg (γ t)]
        have hpowM : (1 + ‖x‖) ^ M_pow ≤ (2 : ℝ) ^ M_pow * (1 + ‖γ t‖) ^ M_pow := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnorm_x M_pow
        have hih := hC' (γ t) hsp_t (hr_t_le.trans hr_le1)
        have hpowN : (Real.sqrt (-minkowskiSq4 ((γ t) i₀.succ - (γ t) i₀.castSucc))) ^ N ≤ r ^ N :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_t_le N
        have hprod : (1 + ‖x‖) ^ M_pow * ‖G' (γ t)‖ ≤ (2 : ℝ) ^ M_pow * C' * r ^ N := by
          calc (1 + ‖x‖) ^ M_pow * ‖G' (γ t)‖
              ≤ (2 : ℝ) ^ M_pow * ((1 + ‖γ t‖) ^ M_pow * ‖G' (γ t)‖) := by
                have := mul_le_mul_of_nonneg_right hpowM (norm_nonneg (G' (γ t))); linarith
            _ ≤ (2 : ℝ) ^ M_pow * (C' * (Real.sqrt (-minkowskiSq4 ((γ t) i₀.succ - (γ t) i₀.castSucc))) ^ N) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ ≤ (2 : ℝ) ^ M_pow * (C' * r ^ N) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowN hC'_nn) (by positivity)
            _ = (2 : ℝ) ^ M_pow * C' * r ^ N := by ring
        exact (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ M_pow)).mpr (by linarith [hprod])
      · have hteq : t = t₀ := le_antisymm ht.2 (not_lt.mp hlt)
        subst hteq
        rw [spacelikeVanishN_D_act i₀ hG (γ t₀) (by linarith [hγ_t₀_cone]), norm_zero]
        dsimp [M_bnd]; positivity
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ ↦ G (γ u)) (f' := fun u : ℝ ↦ sgn • G' (γ u))
      (s := Set.Icc 0 t₀) (fun u _ ↦ (hderiv_γ u).hasDerivWithinAt)
      hnorm_le (convex_Icc 0 t₀) (Set.left_mem_Icc.mpr ht₀_pos.le)
      (Set.right_mem_Icc.mpr ht₀_pos.le)
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hG_t₀, hγ0, zero_sub, norm_neg, Real.norm_eq_abs, sub_zero, abs_of_pos ht₀_pos] at hmvt
    have hmul := mul_le_mul_of_nonneg_left hmvt (by positivity : 0 ≤ (1 + ‖x‖) ^ M_pow)
    have hrhs : (1 + ‖x‖) ^ M_pow * (M_bnd * t₀) = ((2 : ℝ) ^ M_pow * C' * r ^ N) * t₀ := by
      dsimp [M_bnd]
      have hpos : ((1 + ‖x‖) ^ M_pow : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hrhs] at hmul
    calc (1 + ‖x‖) ^ M_pow * ‖G x‖ ≤ ((2 : ℝ) ^ M_pow * C' * r ^ N) * t₀ := hmul
      _ ≤ ((2 : ℝ) ^ M_pow * C' * r ^ N) * r := mul_le_mul_of_nonneg_left ht₀_le_r (by positivity)
      _ = ((2 : ℝ) ^ M_pow * C') * r ^ (N + 1) := by ring

/-- Fixed unit-radius smooth box bump `B₁ ∈ 𝓢(SpacetimeN n, ℂ)` (`= locBoxBump n 0 1`). -/
private def unitBoxSchwartz (n : ℕ) : SchwartzMap (SpacetimeN n) ℂ :=
  (locBoxBump_props (0 : SpacetimeN n) one_pos).2.1.comp_left Complex.ofReal_zero |>.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (locBoxBump_props (0 : SpacetimeN n) one_pos).1)

private lemma unitBoxSchwartz_apply (n : ℕ) (x : SpacetimeN n) :
    unitBoxSchwartz n x = ((locBoxBump n 0 1 x : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

private lemma unitBoxSchwartz_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : SpacetimeN n) :
    unitBoxSchwartz n (permEquivN n σ x) = unitBoxSchwartz n x := by
  rw [unitBoxSchwartz_apply, unitBoxSchwartz_apply]
  congr 1
  unfold locBoxBump
  exact Equiv.prod_comp σ (fun a : Fin n ↦ ∏ μ : Fin 4,
    Real.smoothTransition (2 - (x a μ - (0 : SpacetimeN n) a μ) / 1) *
      Real.smoothTransition (2 + (x a μ - (0 : SpacetimeN n) a μ) / 1))

/-- Smooth spacelike-cone cutoff `φ(-R² * minkowskiSq4(x_{i+1} - x_i) - 1)`. -/
private def coneCut (m : ℕ) (i₀ : Fin m) (R : ℝ) (x : SpacetimeN (m + 1)) : ℝ :=
  Real.smoothTransition (-R ^ 2 * minkowskiSq4 (x i₀.succ - x i₀.castSucc) - 1)

private lemma coneCut_contDiff (m : ℕ) (i₀ : Fin m) (R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (coneCut m i₀ R) := by
  unfold coneCut minkowskiSq4
  refine Real.smoothTransition.contDiff.comp ?_
  simp only [Pi.sub_apply]
  fun_prop

private lemma coneCut_swap_eq (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    (R : ℝ) (x : SpacetimeN (m + 1)) :
    let i₀ : Fin m := ⟨i.1, by omega⟩
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
    coneCut m i₀ R (permEquivN (m + 1) σ x) = coneCut m i₀ R x := by
  intro i₀ σ
  unfold coneCut
  congr 1
  have hisucc : i₀.succ = ⟨i.1 + 1, hi⟩ := Fin.ext rfl
  have hicast : i₀.castSucc = i := Fin.ext rfl
  have hdiff : (permEquivN (m + 1) σ x) i₀.succ - (permEquivN (m + 1) σ x) i₀.castSucc =
      -(x i₀.succ - x i₀.castSucc) := by
    ext μ; change x (σ i₀.succ) μ - x (σ i₀.castSucc) μ = -(x i₀.succ μ - x i₀.castSucc μ)
    rw [hisucc, hicast, Equiv.swap_apply_right, Equiv.swap_apply_left]; ring
  rw [hdiff]
  have hsq : minkowskiSq4 (-(x i₀.succ - x i₀.castSucc)) = minkowskiSq4 (x i₀.succ - x i₀.castSucc) := by
    unfold minkowskiSq4; simp; ring
  rw [hsq]

private lemma sup_seminorm_zero_le_of_one_add_pow {n : ℕ} (N_sem : ℕ)
    (H : SchwartzMap (SpacetimeN n) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hpt : ∀ x : SpacetimeN n, (1 + ‖x‖) ^ N_sem * ‖H x‖ ≤ B) :
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) H ≤ B := by
  have hsup : ∀ (s : Finset (ℕ × ℕ)),
      (∀ kl ∈ s, schwartzSeminormFamily ℂ (SpacetimeN n) ℂ kl H ≤ B) →
      s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) H ≤ B := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      simp [Seminorm.bot_eq_zero, hB]
    | cons a t ha ih =>
      intro hs
      rw [Finset.sup_cons, Seminorm.sup_apply]
      exact max_le (hs a (Finset.mem_cons_self a t))
        (ih fun b hb ↦ hs b (Finset.mem_cons_of_mem hb))
  refine hsup _ fun kl hkl ↦ ?_
  obtain ⟨hk, hl⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl)
  have hl0 : kl.2 = 0 := Nat.eq_zero_of_le_zero hl
  change SchwartzMap.seminorm ℂ kl.1 kl.2 H ≤ B
  rw [hl0]
  refine SchwartzMap.seminorm_le_bound ℂ kl.1 0 H hB fun x ↦ ?_
  rw [norm_iteratedFDeriv_zero]
  have h1 : ‖x‖ ^ kl.1 ≤ (1 + ‖x‖) ^ N_sem := by
    calc ‖x‖ ^ kl.1 ≤ (1 + ‖x‖) ^ kl.1 :=
          pow_le_pow_left₀ (norm_nonneg x) (by linarith) kl.1
      _ ≤ (1 + ‖x‖) ^ N_sem :=
          pow_le_pow_right₀ (by linarith [norm_nonneg x]) hk
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hpt x)

/-- Two-step 1D directional derivative bound on `y ↦ unitBoxSchwartz (m + 1) (R⁻¹ • y)` for `R ≥ 1`:
    bounded by a constant independent of `R ≥ 1` and `x`. -/
private lemma norm_iteratedDeriv2_unitBox_inv_le {m : ℕ} (v₁ v₂ : SpacetimeN (m + 1)) (a₁ a₂ : ℕ) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ x : SpacetimeN (m + 1),
      ‖iteratedDeriv a₂ (fun t₂ : ℝ ↦
        iteratedDeriv a₁ (fun t₁ : ℝ ↦
          unitBoxSchwartz (m + 1) (R⁻¹ • (x + t₂ • v₂ + t₁ • v₁))) 0) 0‖ ≤ C_B := by
  let B₁ := unitBoxSchwartz (m + 1)
  let D₁ : SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
    (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ v₁).comp
      (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)
  let D₂ : SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
    (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ v₂).comp
      (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)
  have hpow_D : ∀ (k : ℕ) (w : SpacetimeN (m + 1))
      (D : SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ)
      (hD : ∀ (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ) (z : SpacetimeN (m + 1)), D Q z = fderiv ℝ Q z w)
      (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ) (c : ℝ) (z : SpacetimeN (m + 1)),
      iteratedDeriv k (fun t : ℝ ↦ Q (z + (c * t) • w)) 0 = (c : ℂ) ^ k * ((D ^ k) Q) z := by
    intro k w D hD
    induction k with
    | zero => intro Q c z; simp
    | succ k ih =>
      intro Q c z
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun t : ℝ ↦ Q (z + (c * t) • w)) =
          fun t : ℝ ↦ (c : ℂ) * (D Q) (z + (c * t) • w) := by
        funext t
        have hp : HasDerivAt (fun s : ℝ ↦ z + (c * s) • w) (c • w) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (c * s) • w) (c • w) t := by
            simpa [mul_one] using ((hasDerivAt_id t).const_mul c).smul_const w
          simpa using h1.const_add z
        have hc := (Q.hasFDerivAt (z + (c * t) • w)).comp_hasDerivAt t hp
        rw [map_smul, ← hD Q (z + (c * t) • w), Complex.real_smul] at hc
        exact hc.deriv
      rw [hderiv, iteratedDeriv_const_mul_field, ih (D Q) c z, pow_succ]
      change (c : ℂ) * ((c : ℂ) ^ k * ((D ^ k) (D Q)) z) = ((c : ℂ) ^ k * (c : ℂ)) * ((D ^ k) (D Q)) z
      ring
  let Q_top : SchwartzMap (SpacetimeN (m + 1)) ℂ := (D₂ ^ a₂) ((D₁ ^ a₁) B₁)
  let C_B : ℝ := SchwartzMap.seminorm ℂ 0 0 Q_top
  refine ⟨C_B, apply_nonneg (SchwartzMap.seminorm ℂ 0 0) Q_top, fun {R} hR1 x ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hR_inv_le1 : R⁻¹ ≤ 1 := (inv_le_one₀ hR_pos).mpr hR1
  have h1 : ∀ t₂ : ℝ,
      iteratedDeriv a₁ (fun t₁ : ℝ ↦ unitBoxSchwartz (m + 1) (R⁻¹ • (x + t₂ • v₂ + t₁ • v₁))) 0 =
        ((R⁻¹ : ℝ) : ℂ) ^ a₁ * ((D₁ ^ a₁) B₁) (R⁻¹ • x + (R⁻¹ * t₂) • v₂) := by
    intro t₂
    have hfun : (fun t₁ : ℝ ↦ unitBoxSchwartz (m + 1) (R⁻¹ • (x + t₂ • v₂ + t₁ • v₁))) =
        fun t₁ : ℝ ↦ B₁ ((R⁻¹ • x + (R⁻¹ * t₂) • v₂) + (R⁻¹ * t₁) • v₁) := by
      funext t₁; congr 1; simp [smul_add, smul_smul]
    rw [hfun]
    exact hpow_D a₁ v₁ D₁ (fun _ _ ↦ rfl) B₁ R⁻¹ (R⁻¹ • x + (R⁻¹ * t₂) • v₂)
  simp_rw [h1]
  rw [iteratedDeriv_const_mul_field,
    hpow_D a₂ v₂ D₂ (fun _ _ ↦ rfl) ((D₁ ^ a₁) B₁) R⁻¹ (R⁻¹ • x)]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR_pos)]
  have hp1 : (R⁻¹) ^ a₁ ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR_pos.le) hR_inv_le1
  have hp2 : (R⁻¹) ^ a₂ ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR_pos.le) hR_inv_le1
  have hQ_le : ‖Q_top (R⁻¹ • x)‖ ≤ C_B := by
    have h := SchwartzMap.le_seminorm ℂ 0 0 Q_top (R⁻¹ • x)
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  calc (R⁻¹) ^ a₁ * ((R⁻¹) ^ a₂ * ‖Q_top (R⁻¹ • x)‖)
      ≤ 1 * (1 * C_B) :=
        mul_le_mul hp1 (mul_le_mul hp2 hQ_le (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
    _ = C_B := by ring

/-- **TL3 (UNCONDITIONAL ALL-`n` JOST SPACELIKE LOCAL COMMUTATIVITY FOR `wightmanOfOffDiag`):**
    For EVERY `n : ℕ` (`n = 0, 1, 2, 3, …`), adjacent index pair `(i, i + 1)` (`i + 1 < n`), and
    EVERY Schwartz test function `F : 𝓢(SpacetimeN n, ℂ)` supported on the open spacelike region
    `{x | minkowskiSq4 (x i - x (i + 1)) < 0}` — with ZERO `hface` hypothesis! —
      `wightmanOfOffDiag hC₀ hlaws ho4 hreal n (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
        wightmanOfOffDiag hC₀ hlaws ho4 hreal n F`. -/
theorem wightmanOfOffDiag_locality
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF : ∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) :
    wightmanOfOffDiag hC₀ hlaws ho4 hreal n (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal n F := by
  rcases n with _ | m
  · exact Fin.elim0 i
  · rcases m with _ | m'
    · exfalso; have := i.2; omega
    · let m := m' + 1
      change wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1)
          (schwartzPermN (m + 1) (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
        wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1) F
      let i₀ : Fin m := ⟨i.1, by omega⟩
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
      let T := tubeKernel hC₀ hlaws ho4 hreal m
      have hT_holo := tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m
      have hT_poly := tubeKernel_hasBoundedImTubePolyBound hC₀ hlaws ho4 hreal m
      let η₀ : Spacetime4 := timeAxisEta
      have hη₀ : η₀ ∈ ForwardCone4D := timeAxisEta_mem_forwardCone4D
      let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal (m + 1)
      obtain ⟨N_sem, K₁, K₂, C₂, hC₂_nn, hW_bd⟩ :=
        (twoParamPairing_tendsto_and_bound i₀ T hT_holo hT_poly η₀ hη₀).2
      let v_spec := cumShiftVec m (specSlotVec m i₀ η₀)
      let v_act := cumShiftVec m (actSlotVec m i₀ η₀)
      let D_spec := cumDerivCLM m (specSlotVec m i₀ η₀)
      let D_act := cumDerivCLM m (actSlotVec m i₀ η₀)
      -- Define `R_k = (k : ℝ) + 2`, `G_box G k`, and `G_cut G k` for any spacelike-supported `G`
      let R_seq : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
      have hR_ge2 : ∀ k : ℕ, 2 ≤ R_seq k := fun k ↦ by dsimp [R_seq]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hR_ge1 : ∀ k : ℕ, 1 ≤ R_seq k := fun k ↦ by linarith [hR_ge2 k]
      have hR_pos : ∀ k : ℕ, 0 < R_seq k := fun k ↦ by linarith [hR_ge2 k]
      let mkBox : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℕ → SchwartzMap (SpacetimeN (m + 1)) ℂ :=
        fun G k ↦
          let f : SpacetimeN (m + 1) → ℂ :=
            fun x ↦ unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • x) * G x
          have hf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
            ((unitBoxSchwartz (m + 1)).smooth'.comp (contDiff_id.const_smul (R_seq k)⁻¹)).mul G.smooth'
          have hf_cs : HasCompactSupport f := by
            refine HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall (0 : SpacetimeN (m + 1)) (2 * R_seq k)) fun x hx ↦ ?_
            rw [Function.mem_support] at hx
            have hne : locBoxBump (m + 1) 0 1 ((R_seq k)⁻¹ • x) ≠ 0 := by
              intro h0; apply hx
              dsimp [f]; rw [unitBoxSchwartz_apply, h0, Complex.ofReal_zero, zero_mul]
            have hb := (locBoxBump_props (0 : SpacetimeN (m + 1)) one_pos).2.2.2 _ hne
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (hR_pos k))] at hb
            rw [Metric.mem_closedBall, dist_zero_right]
            have hmul := mul_le_mul_of_nonneg_left hb (hR_pos k).le
            have hc : (R_seq k) * ((R_seq k)⁻¹ * ‖x‖) = ‖x‖ :=
              mul_inv_cancel_left₀ (hR_pos k).ne' ‖x‖
            linarith
          hf_cs.toSchwartzMap hf_cd
      let mkCut : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℕ → SchwartzMap (SpacetimeN (m + 1)) ℂ :=
        fun G k ↦
          let f : SpacetimeN (m + 1) → ℂ :=
            fun x ↦ ((coneCut m i₀ (R_seq k) x : ℝ) : ℂ) * mkBox G k x
          have hf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
            (Complex.ofRealCLM.contDiff.comp (coneCut_contDiff m i₀ (R_seq k))).mul (mkBox G k).smooth'
          have hf_cs : HasCompactSupport f := by
            refine HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall (0 : SpacetimeN (m + 1)) (2 * R_seq k)) fun x hx ↦ ?_
            rw [Function.mem_support] at hx
            have hbx : mkBox G k x ≠ 0 := fun h0 ↦ hx (by dsimp [f]; rw [h0, mul_zero])
            have hne : locBoxBump (m + 1) 0 1 ((R_seq k)⁻¹ • x) ≠ 0 := by
              intro h0; apply hbx
              dsimp [mkBox]; rw [HasCompactSupport.toSchwartzMap_toFun, unitBoxSchwartz_apply,
                h0, Complex.ofReal_zero, zero_mul]
            have hb := (locBoxBump_props (0 : SpacetimeN (m + 1)) one_pos).2.2.2 _ hne
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (hR_pos k))] at hb
            rw [Metric.mem_closedBall, dist_zero_right]
            have hmul := mul_le_mul_of_nonneg_left hb (hR_pos k).le
            have hc : (R_seq k) * ((R_seq k)⁻¹ * ‖x‖) = ‖x‖ :=
              mul_inv_cancel_left₀ (hR_pos k).ne' ‖x‖
            linarith
          hf_cs.toSchwartzMap hf_cd
      -- Key cutoff approximation lemma: for ANY `G` with `SpacelikeVanishN m i₀ G`, `W (G - mkCut G k) → 0`
      have hcut_tendsto : ∀ (G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
          SpacelikeVanishN m i₀ G →
          Tendsto (fun k : ℕ ↦ W (G - mkCut G k)) atTop (𝓝 0) := by
        intro G hG_sp
        -- Split `G - mkCut G k = (G - mkBox G k) + (mkBox G k - mkCut G k)`
        have hsplit_W : ∀ k : ℕ, W (G - mkCut G k) =
            W (G - mkBox G k) + W (mkBox G k - mkCut G k) := fun k ↦ by
          rw [← map_add]; congr 1; ext x; simp
        have h00 : (0 : ℂ) = 0 + 0 := (add_zero 0).symm
        rw [h00]
        simp_rw [hsplit_W]
        refine Tendsto.add ?_ ?_
        · -- Piece 1: `W (G - mkBox G k) → 0` (`‖x‖ ≥ R_k` Schwartz tail)
          have hCB_ex : ∀ a₁ a₂ : ℕ, ∃ C_B : ℝ, 0 ≤ C_B ∧
              ∀ k : ℕ, ∀ x : SpacetimeN (m + 1),
                ‖iteratedDeriv a₂ (fun t₂ : ℝ ↦
                  iteratedDeriv a₁ (fun t₁ : ℝ ↦
                    (1 : ℂ) - unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0‖ ≤ C_B := by
            intro a₁ a₂
            obtain ⟨C_B, hCB_nn, hCB⟩ := norm_iteratedDeriv2_unitBox_inv_le v_spec v_act a₁ a₂
            refine ⟨1 + C_B, by linarith, fun k x ↦ ?_⟩
            rcases a₁ with _ | a₁'
            · rcases a₂ with _ | a₂'
              · simp only [iteratedDeriv_zero]
                calc ‖(1 : ℂ) - unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + (0 : ℝ) • v_act + (0 : ℝ) • v_spec))‖
                    ≤ 1 + ‖unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + (0 : ℝ) • v_act + (0 : ℝ) • v_spec))‖ :=
                      (norm_sub_le _ _).trans (by rw [norm_one])
                  _ ≤ 1 + C_B := add_le_add_right (by simpa using hCB (hR_ge1 k) x) 1
              · simp only [iteratedDeriv_zero]
                rw [iteratedDeriv_const_sub (Nat.succ_pos a₂') (1 : ℂ), iteratedDeriv_neg, norm_neg]
                have h0 : ‖iteratedDeriv (a₂' + 1)
                    (fun t₂ : ℝ ↦ unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + (0 : ℝ) • v_spec))) 0‖ ≤ C_B := by
                  simpa using hCB (hR_ge1 k) x
                linarith
            · have hsub1 : ∀ t₂ : ℝ, iteratedDeriv (a₁' + 1)
                  (fun t₁ : ℝ ↦ (1 : ℂ) - unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0 =
                  -iteratedDeriv (a₁' + 1)
                    (fun t₁ : ℝ ↦ unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0 := by
                intro t₂
                rw [iteratedDeriv_const_sub (Nat.succ_pos a₁') (1 : ℂ), iteratedDeriv_neg]
              simp_rw [hsub1]
              rw [iteratedDeriv_fun_neg, norm_neg]
              exact (hCB (hR_ge1 k) x).trans (by linarith)
          choose C_B hCB_nn hCB using hCB_ex
          -- For each `(q, r)` in the rectangular bound, bound `q_sup ((D_act^r (D_spec^q (G - mkBox G k))))` by `C_qr / (1 + R_seq k)`
          let C_qr : ℕ → ℕ → ℝ := fun q r ↦
            ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
              (q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂ *
                ((2 : ℝ) ^ (N_sem + 1) *
                  (Finset.Iic ((N_sem + 1, 0) : ℕ × ℕ)).sup
                    (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
                    ((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)))
          have hCqr_nn : ∀ q r : ℕ, 0 ≤ C_qr q r := fun q r ↦
            Finset.sum_nonneg fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦
              mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hCB_nn a₁ a₂))
                (mul_nonneg (by positivity)
                  (apply_nonneg
                    ((Finset.Iic ((N_sem + 1, 0) : ℕ × ℕ)).sup
                      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)) _))
          have hbox_sem : ∀ (k q r : ℕ),
              (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
                ((D_act ^ r) ((D_spec ^ q) (G - mkBox G k))) ≤
                C_qr q r / (1 + R_seq k) := by
            intro k q r
            have hR_pos' := hR_pos k
            refine sup_seminorm_zero_le_of_one_add_pow N_sem _
              (div_nonneg (hCqr_nn q r) (by positivity)) fun x ↦ ?_
            by_cases hxR : ‖x‖ < R_seq k
            · -- On the open ball `‖y‖ < R_seq k`, `unitBoxSchwartz ((R_seq k)⁻¹ • y) = 1`, so `G - mkBox G k = 0`!
              have hev0 : (⇑(G - mkBox G k) : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 x]
                  (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) := by
                refine eventually_of_mem
                  ((Metric.isOpen_ball (x := (0 : SpacetimeN (m + 1))) (ε := R_seq k)).mem_nhds
                    (by simpa [Metric.mem_ball, dist_zero_right] using hxR)) fun y hy ↦ ?_
                rw [Metric.mem_ball, dist_zero_right] at hy
                have hy_smul : (R_seq k)⁻¹ • y ∈ Metric.ball (0 : SpacetimeN (m + 1)) 1 := by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr hR_pos')]
                  exact (inv_mul_lt_iff₀ hR_pos').mpr (by linarith)
                have hb1 := (locBoxBump_props (0 : SpacetimeN (m + 1)) one_pos).2.2.1 _ hy_smul
                change G y - mkBox G k y = 0
                dsimp [mkBox]
                rw [HasCompactSupport.toSchwartzMap_toFun, unitBoxSchwartz_apply, hb1,
                  Complex.ofReal_one, one_mul, sub_self]
              -- Propagate `=ᶠ[𝓝 x] 0` through `D_spec ^ q` and `D_act ^ r`
              have hev_iter : ∀ (p : ℕ) (V : Fin m → Spacetime4) (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ),
                  (⇑Q : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 x] (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) →
                  (⇑(((cumDerivCLM m V) ^ p) Q) : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 x]
                    (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) := by
                intro p V
                induction p with
                | zero => intro Q hQ; simpa using hQ
                | succ p ih =>
                  intro Q hQ
                  rw [pow_succ']
                  have hp0 := ih Q hQ
                  obtain ⟨U, hU_zero, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.mp hp0
                  refine _root_.eventually_nhds_iff.mpr ⟨U, fun y hy ↦ ?_, hU_open, hU_mem⟩
                  have hev_y : (⇑(((cumDerivCLM m V) ^ p) Q) : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 y]
                      (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) :=
                    _root_.eventually_nhds_iff.mpr ⟨U, hU_zero, hU_open, hy⟩
                  change fderiv ℝ (((cumDerivCLM m V) ^ p) Q) y (cumShiftVec m V) = 0
                  rw [hev_y.fderiv_eq, fderiv_const_apply, zero_apply]
              have hz_at_x : (((D_act ^ r) ((D_spec ^ q) (G - mkBox G k))) x) = 0 :=
                (hev_iter r _ _ (hev_iter q _ _ hev0)).self_of_nhds
              rw [hz_at_x, norm_zero, mul_zero]
              exact div_nonneg (hCqr_nn q r) (by positivity)
            · replace hxR : R_seq k ≤ ‖x‖ := not_lt.mp hxR
              -- Expand `((D_act^r (D_spec^q (G - mkBox G k)))) x` via 2-step 1D Leibniz!
              let w_fn : SpacetimeN (m + 1) → ℂ :=
                fun y ↦ (1 : ℂ) - unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • y)
              have hw_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) w_fn :=
                contDiff_const.sub ((unitBoxSchwartz (m + 1)).smooth'.comp (contDiff_id.const_smul _))
              have hval_sub : ∀ y : SpacetimeN (m + 1), (G - mkBox G k) y = w_fn y * G y := fun y ↦ by
                change G y - mkBox G k y = _
                dsimp [mkBox, w_fn]
                rw [HasCompactSupport.toSchwartzMap_toFun]; ring
              have hstep1 : ∀ y : SpacetimeN (m + 1),
                  ((D_spec ^ q) (G - mkBox G k)) y =
                    ∑ a₁ ∈ Finset.range (q + 1), (q.choose a₁ : ℝ) *
                      iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn (y + t₁ • v_spec)) 0 *
                      ((D_spec ^ (q - a₁)) G) y := by
                intro y
                rw [pow_cumDerivCLM_apply]
                simp_rw [hval_sub]
                have hmul := iteratedDeriv_mul (x := (0 : ℝ)) (n := q)
                  (f := fun t₁ : ℝ ↦ w_fn (y + t₁ • v_spec))
                  (g := fun t₁ : ℝ ↦ G (y + t₁ • v_spec))
                  ((hw_cd.comp (by fun_prop)).contDiffAt.of_le (by exact_mod_cast le_top))
                  ((G.smooth'.comp (by fun_prop)).contDiffAt.of_le (by exact_mod_cast le_top))
                change iteratedDeriv q ((fun t₁ : ℝ ↦ w_fn (y + t₁ • v_spec)) *
                  fun t₁ ↦ G (y + t₁ • v_spec)) 0 = _
                rw [hmul]
                refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
                rw [← pow_cumDerivCLM_apply]
                push_cast; rfl
              have hstep2 : ((D_act ^ r) ((D_spec ^ q) (G - mkBox G k))) x =
                  ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
                    (q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) *
                      iteratedDeriv a₂ (fun t₂ : ℝ ↦
                        iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn (x + t₂ • v_act + t₁ • v_spec)) 0) 0 *
                      ((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)) x := by
                rw [pow_cumDerivCLM_apply]
                simp_rw [hstep1]
                -- Pull finite sum out of `iteratedDeriv r`
                let D₁ : SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
                  (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ v_spec).comp
                    (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)
                have hp_ind : ∀ (p : ℕ) (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ) (u : SpacetimeN (m + 1)),
                    iteratedDeriv p (fun t₁ : ℝ ↦ Q ((R_seq k)⁻¹ • (u + t₁ • v_spec))) 0 =
                      (((R_seq k)⁻¹ : ℝ) : ℂ) ^ p * ((D₁ ^ p) Q) ((R_seq k)⁻¹ • u) := by
                  intro p
                  induction p with
                  | zero => intro Q u; simp
                  | succ p ih =>
                    intro Q u
                    rw [iteratedDeriv_succ']
                    have hd : deriv (fun t₁ : ℝ ↦ Q ((R_seq k)⁻¹ • (u + t₁ • v_spec))) =
                        fun t₁ : ℝ ↦ (((R_seq k)⁻¹ : ℝ) : ℂ) * (D₁ Q) ((R_seq k)⁻¹ • (u + t₁ • v_spec)) := by
                      funext t₁
                      have hpath : HasDerivAt (fun s : ℝ ↦ (R_seq k)⁻¹ • (u + s • v_spec))
                          ((R_seq k)⁻¹ • v_spec) t₁ := by
                        have h1 : HasDerivAt (fun s : ℝ ↦ u + s • v_spec) v_spec t₁ := by
                          simpa [one_smul] using ((hasDerivAt_id t₁).smul_const v_spec).const_add u
                        exact h1.const_smul (R_seq k)⁻¹
                      have hc := (Q.hasFDerivAt ((R_seq k)⁻¹ • (u + t₁ • v_spec))).comp_hasDerivAt t₁ hpath
                      rw [map_smul, Complex.real_smul] at hc
                      exact hc.deriv
                    rw [hd, iteratedDeriv_const_mul_field, ih (D₁ Q) u, pow_succ]
                    change (((R_seq k)⁻¹ : ℝ) : ℂ) * ((((R_seq k)⁻¹ : ℝ) : ℂ) ^ p * ((D₁ ^ p) (D₁ Q)) ((R_seq k)⁻¹ • u)) =
                      ((((R_seq k)⁻¹ : ℝ) : ℂ) ^ p * (((R_seq k)⁻¹ : ℝ) : ℂ)) * ((D₁ ^ p) (D₁ Q)) ((R_seq k)⁻¹ • u)
                    ring
                have hw_a1_cd : ∀ a₁ : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞))
                    (fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) := by
                  intro a₁
                  rcases a₁ with _ | a₁'
                  · exact hw_cd.comp (by fun_prop)
                  · have heq_t2 : (fun t₂ : ℝ ↦ iteratedDeriv (a₁' + 1) (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) =
                        fun t₂ ↦ -((((R_seq k)⁻¹ : ℝ) : ℂ) ^ (a₁' + 1) *
                          ((D₁ ^ (a₁' + 1)) (unitBoxSchwartz (m + 1))) ((R_seq k)⁻¹ • (x + t₂ • v_act))) := by
                      funext t₂
                      dsimp [w_fn]
                      rw [iteratedDeriv_const_sub (Nat.succ_pos a₁') (1 : ℂ), iteratedDeriv_neg]
                      congr 1; exact hp_ind (a₁' + 1) _ _
                    rw [heq_t2]
                    exact ((contDiff_const.mul (((D₁ ^ (a₁' + 1)) (unitBoxSchwartz (m + 1))).smooth'.comp (by fun_prop)))).neg
                have hcd_term : ∀ a₁ : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞))
                    (fun t₂ : ℝ ↦ (q.choose a₁ : ℂ) *
                      iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0 *
                      ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act)) := fun a₁ ↦
                  (contDiff_const.mul (hw_a1_cd a₁)).mul (((D_spec ^ (q - a₁)) G).smooth'.comp (by fun_prop))
                have hcast_sum : (fun t₂ : ℝ ↦ ∑ a₁ ∈ Finset.range (q + 1),
                    (q.choose a₁ : ℝ) * iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0 *
                      ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act)) =
                    fun t₂ : ℝ ↦ ∑ a₁ ∈ Finset.range (q + 1),
                      (q.choose a₁ : ℂ) * iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0 *
                        ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act) := by
                  funext t₂; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_; push_cast; rfl
                rw [hcast_sum, (iteratedDeriv_finset_sum _ _ (fun a₁ _ ↦ hcd_term a₁) r 0).2]
                refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
                have hassoc : (fun t₂ : ℝ ↦ (q.choose a₁ : ℂ) *
                    iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0 *
                    ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act)) =
                  fun t₂ : ℝ ↦ (q.choose a₁ : ℂ) *
                    ((iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) *
                      ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act)) := by funext _; ring
                rw [hassoc, iteratedDeriv_const_mul_field]
                have hmul2 := iteratedDeriv_mul (x := (0 : ℝ)) (n := r)
                  (f := fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0)
                  (g := fun t₂ : ℝ ↦ ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act))
                  ((hw_a1_cd a₁).contDiffAt.of_le (by exact_mod_cast le_top))
                  ((((D_spec ^ (q - a₁)) G).smooth'.comp (by fun_prop)).contDiffAt.of_le (by exact_mod_cast le_top))
                change (q.choose a₁ : ℂ) * iteratedDeriv r
                  ((fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) *
                    fun t₂ ↦ ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act)) 0 = _
                rw [hmul2, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
                rw [← pow_cumDerivCLM_apply]
                push_cast; ring
              -- Now bound `(1 + ‖x‖)^N_sem * ‖...‖` using `R_seq k ≤ ‖x‖`!
              rw [hstep2]
              have h1Rk_pos : 0 < 1 + R_seq k := by positivity
              have h1x_ge : 1 + R_seq k ≤ 1 + ‖x‖ := by linarith
              calc (1 + ‖x‖) ^ N_sem * ‖∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
                      (q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) *
                        iteratedDeriv a₂ (fun t₂ : ℝ ↦
                          iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn (x + t₂ • v_act + t₁ • v_spec)) 0) 0 *
                        ((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)) x‖
                  ≤ ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
                      (1 + ‖x‖) ^ N_sem * ((q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂ *
                        ‖((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)) x‖) := by
                    calc _ ≤ (1 + ‖x‖) ^ N_sem * ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
                          ‖(q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) *
                            iteratedDeriv a₂ (fun t₂ : ℝ ↦
                              iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn (x + t₂ • v_act + t₁ • v_spec)) 0) 0 *
                            ((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)) x‖ :=
                          mul_le_mul_of_nonneg_left
                            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
                            (by positivity)
                      _ = ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
                          (1 + ‖x‖) ^ N_sem * ‖(q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) *
                            iteratedDeriv a₂ (fun t₂ : ℝ ↦
                              iteratedDeriv a₁ (fun t₁ : ℝ ↦ w_fn (x + t₂ • v_act + t₁ • v_spec)) 0) 0 *
                            ((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)) x‖ := by
                          rw [Finset.mul_sum]
                          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
                      _ ≤ _ := by
                          refine Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦
                            mul_le_mul_of_nonneg_left ?_ (by positivity)
                          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_natCast,
                            Complex.norm_real, Real.norm_natCast]
                          exact mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (hCB a₁ a₂ k x)
                              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                            (norm_nonneg _)
                _ ≤ ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r + 1),
                      ((q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂ *
                        ((2 : ℝ) ^ (N_sem + 1) *
                          (Finset.Iic ((N_sem + 1, 0) : ℕ × ℕ)).sup
                            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
                            ((D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)))) / (1 + R_seq k) := by
                    refine Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦ ?_
                    let G_sub := (D_act ^ (r - a₂)) ((D_spec ^ (q - a₁)) G)
                    have hsch := schwartz_one_add_pow_mul_le (N_sem + 1) G_sub x
                    have hdiv : (1 + ‖x‖) ^ N_sem * ‖G_sub x‖ ≤
                        ((2 : ℝ) ^ (N_sem + 1) *
                          (Finset.Iic ((N_sem + 1, 0) : ℕ × ℕ)).sup
                            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G_sub) / (1 + R_seq k) := by
                      rw [le_div_iff₀ h1Rk_pos]
                      calc (1 + ‖x‖) ^ N_sem * ‖G_sub x‖ * (1 + R_seq k)
                          ≤ (1 + ‖x‖) ^ N_sem * ‖G_sub x‖ * (1 + ‖x‖) :=
                            mul_le_mul_of_nonneg_left h1x_ge (by positivity)
                        _ = (1 + ‖x‖) ^ (N_sem + 1) * ‖G_sub x‖ := by rw [pow_succ]; ring
                        _ ≤ _ := hsch
                    have hpre_nn : 0 ≤ (q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂ :=
                      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hCB_nn a₁ a₂)
                    calc (1 + ‖x‖) ^ N_sem * ((q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂ * ‖G_sub x‖)
                        = ((q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂) * ((1 + ‖x‖) ^ N_sem * ‖G_sub x‖) := by ring
                      _ ≤ ((q.choose a₁ : ℝ) * (r.choose a₂ : ℝ) * C_B a₁ a₂) *
                            (((2 : ℝ) ^ (N_sem + 1) *
                              (Finset.Iic ((N_sem + 1, 0) : ℕ × ℕ)).sup
                                (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G_sub) / (1 + R_seq k)) :=
                          mul_le_mul_of_nonneg_left hdiv hpre_nn
                      _ = _ := (mul_div_assoc _ _ _).symm
                _ = C_qr q r / (1 + R_seq k) := by
                    dsimp [C_qr]
                    rw [Finset.sum_div]
                    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _).symm
          let C_tot1 : ℝ := C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2), C_qr q r
          have hnorm_W1 : ∀ k : ℕ, ‖W (G - mkBox G k)‖ ≤ C_tot1 / (1 + R_seq k) := fun k ↦ by
            calc ‖W (G - mkBox G k)‖
                ≤ C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
                    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
                      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
                      ((D_act ^ r) ((D_spec ^ q) (G - mkBox G k))) := hW_bd (G - mkBox G k)
              _ ≤ C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
                    C_qr q r / (1 + R_seq k) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦ hbox_sem k q r) hC₂_nn
              _ = C_tot1 / (1 + R_seq k) := by
                  dsimp [C_tot1]
                  have hs : (∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2), C_qr q r) /
                      (1 + R_seq k) =
                      ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
                        C_qr q r / (1 + R_seq k) := by
                    rw [Finset.sum_div]
                    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _
                  rw [← hs, ← mul_div_assoc]
          have ht_zero1 : Tendsto (fun k : ℕ ↦ C_tot1 / (1 + R_seq k)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun k : ℕ ↦ 1 + R_seq k) atTop atTop := by
              rw [Filter.tendsto_atTop]
              intro b
              obtain ⟨N, hN⟩ := exists_nat_gt b
              refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
              have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              dsimp [R_seq]; linarith
            exact tendsto_const_nhds.div_atTop h1
          exact squeeze_zero_norm hnorm_W1 ht_zero1
        · -- Piece 2: `W (mkBox G k - mkCut G k) → 0` (light-cone flatness at `N_flat = 3 * (K₂ + 1) + 1`!)
          let N_flat : ℕ := 3 * (K₂ + 1) + 1
          obtain ⟨C_quad, hCq1, hCquad⟩ := exists_norm_iteratedDeriv_comp_quad_bound
          have hCB_ex : ∀ a₁ a₂ : ℕ, ∃ C_B : ℝ, 0 ≤ C_B ∧
              ∀ k : ℕ, ∀ x : SpacetimeN (m + 1),
                ‖iteratedDeriv a₂ (fun t₂ : ℝ ↦
                  iteratedDeriv a₁ (fun t₁ : ℝ ↦
                    unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0‖ ≤ C_B := by
            intro a₁ a₂
            obtain ⟨C_B, hCB_nn, hCB⟩ := norm_iteratedDeriv2_unitBox_inv_le v_spec v_act a₁ a₂
            exact ⟨C_B, hCB_nn, fun k x ↦ hCB (hR_ge1 k) x⟩
          choose C_B hCB_nn hCB using hCB_ex
          have hflat_ex : ∀ b₁ b₂ : ℕ, ∃ C_fl : ℝ, 0 ≤ C_fl ∧ ∀ x : SpacetimeN (m + 1),
              minkowskiSq4 (x i₀.succ - x i₀.castSucc) < 0 →
              Real.sqrt (-minkowskiSq4 (x i₀.succ - x i₀.castSucc)) ≤ 1 →
              (1 + ‖x‖) ^ N_sem * ‖((D_act ^ b₂) ((D_spec ^ b₁) G)) x‖ ≤
                C_fl * (Real.sqrt (-minkowskiSq4 (x i₀.succ - x i₀.castSucc))) ^ N_flat :=
            fun b₁ b₂ ↦ spacelikeVanishN_flat_bound i₀ N_sem N_flat _
              (spacelikeVanishN_iter i₀ hG_sp b₁ b₂)
          choose C_fl hCfl_nn hCfl using hflat_ex
          -- Constant `K_cone q r` for `(mkBox G k - mkCut G k)`
          let K_cone : ℕ → ℕ → ℝ := fun q r ↦
            ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * ((1 + C_quad j) * (8 : ℝ) ^ j) *
              (∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                  C_fl (q - a₁) (r - j - a₂) * (2 : ℝ) ^ N_flat)
          have hKcone_nn : ∀ q r : ℕ, 0 ≤ K_cone q r := fun q r ↦
            Finset.sum_nonneg fun j _ ↦ mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith [hCq1 j]) (by positivity)))
              (Finset.sum_nonneg fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (hCB_nn a₁ a₂)) (hCfl_nn _ _)) (by positivity))
          have hcone_sem : ∀ (k q r : ℕ), r ≤ K₂ + 1 →
              (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
                ((D_act ^ r) ((D_spec ^ q) (mkBox G k - mkCut G k))) ≤
                K_cone q r / R_seq k := by
            intro k q r hr_le
            have hRk_pos := hR_pos k
            have hRk_ge2 := hR_ge2 k
            have hRk_ge1 := hR_ge1 k
            refine sup_seminorm_zero_le_of_one_add_pow N_sem _
              (div_nonneg (hKcone_nn q r) hRk_pos.le) fun x ↦ ?_
            -- First observe: `((D_spec^q) (mkBox G k - mkCut G k)) y = ((1 - coneCut m i₀ (R_seq k) y : ℝ) : ℂ) * ((D_spec^q) (mkBox G k)) y`!
            have hDspec_Hk : ∀ y : SpacetimeN (m + 1),
                ((D_spec ^ q) (mkBox G k - mkCut G k)) y =
                  ((1 - coneCut m i₀ (R_seq k) y : ℝ) : ℂ) * ((D_spec ^ q) (mkBox G k)) y := by
              intro y
              rw [pow_cumDerivCLM_apply, pow_cumDerivCLM_apply]
              have hconst_cone : ∀ t₁ : ℝ,
                  coneCut m i₀ (R_seq k) (y + t₁ • v_spec) = coneCut m i₀ (R_seq k) y := fun t₁ ↦ by
                unfold coneCut; congr 2
                have hdiff : (y + t₁ • v_spec) i₀.succ - (y + t₁ • v_spec) i₀.castSucc =
                    y i₀.succ - y i₀.castSucc := by
                  ext μ
                  have h := cumShiftVec_diff m (specSlotVec m i₀ η₀) y t₁ i₀ μ
                  dsimp [specSlotVec] at h; simpa [v_spec] using h
                rw [hdiff]
              have hfun : (fun t₁ : ℝ ↦ (mkBox G k - mkCut G k) (y + t₁ • v_spec)) =
                  fun t₁ : ℝ ↦ ((1 - coneCut m i₀ (R_seq k) y : ℝ) : ℂ) * mkBox G k (y + t₁ • v_spec) := by
                funext t₁
                change mkBox G k (y + t₁ • v_spec) -
                  ((coneCut m i₀ (R_seq k) (y + t₁ • v_spec) : ℝ) : ℂ) * mkBox G k (y + t₁ • v_spec) = _
                rw [hconst_cone t₁]
                push_cast; ring
              rw [hfun, iteratedDeriv_const_mul_field]
            -- Case 1: `2 * R_seq k < ‖x‖` (open exterior of `closedBall 0 (2 * R_seq k)`, where `mkBox G k = 0`!)
            by_cases hx_ext : 2 * R_seq k < ‖x‖
            · have hopen_ext : IsOpen {y : SpacetimeN (m + 1) | 2 * R_seq k < ‖y‖} :=
                isOpen_lt continuous_const continuous_norm
              have hev0 : (⇑(mkBox G k - mkCut G k) : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 x]
                  (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) := by
                refine eventually_of_mem (hopen_ext.mem_nhds hx_ext) fun y hy ↦ ?_
                have hy_not : (R_seq k)⁻¹ • y ∉ Metric.closedBall (0 : SpacetimeN (m + 1)) (2 * 1) := by
                  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr hRk_pos), mul_one, not_le]
                  exact (lt_inv_mul_iff₀ hRk_pos).mpr (by have : 2 * R_seq k < ‖y‖ := hy; linarith)
                have hb0 : locBoxBump (m + 1) 0 1 ((R_seq k)⁻¹ • y) = 0 := by
                  by_contra hne
                  exact hy_not ((locBoxBump_props (0 : SpacetimeN (m + 1)) one_pos).2.2.2 _ hne)
                have hbox0 : mkBox G k y = 0 := by
                  dsimp [mkBox]; rw [HasCompactSupport.toSchwartzMap_toFun, unitBoxSchwartz_apply,
                    hb0, Complex.ofReal_zero, zero_mul]
                change mkBox G k y - ((coneCut m i₀ (R_seq k) y : ℝ) : ℂ) * mkBox G k y = 0
                rw [hbox0, mul_zero, sub_self]
              -- Propagate `=ᶠ[𝓝 x] 0`
              have hev_iter : ∀ (p : ℕ) (V : Fin m → Spacetime4) (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ),
                  (⇑Q : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 x] (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) →
                  (⇑(((cumDerivCLM m V) ^ p) Q) : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 x]
                    (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) := by
                intro p V; induction p with
                | zero => intro Q hQ; simpa using hQ
                | succ p ih =>
                  intro Q hQ; rw [pow_succ']
                  obtain ⟨U, hU_zero, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.mp (ih Q hQ)
                  refine _root_.eventually_nhds_iff.mpr ⟨U, fun y hy ↦ ?_, hU_open, hU_mem⟩
                  have hev_y : (⇑(((cumDerivCLM m V) ^ p) Q) : SpacetimeN (m + 1) → ℂ) =ᶠ[𝓝 y]
                      (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) :=
                    _root_.eventually_nhds_iff.mpr ⟨U, hU_zero, hU_open, hy⟩
                  change fderiv ℝ (((cumDerivCLM m V) ^ p) Q) y (cumShiftVec m V) = 0
                  rw [hev_y.fderiv_eq, fderiv_const_apply, zero_apply]
              rw [(hev_iter r _ _ (hev_iter q _ _ hev0)).self_of_nhds, norm_zero, mul_zero]
              exact div_nonneg (hKcone_nn q r) hRk_pos.le
            · replace hx_ext : ‖x‖ ≤ 2 * R_seq k := not_lt.mp hx_ext
              -- Case 2: `minkowskiSq4 (x i₀.succ - x i₀.castSucc) < -(2 / R_seq k ^ 2)` (open deep spacelike interior where `coneCut = 1`!)
              by_cases hx_deep : minkowskiSq4 (x i₀.succ - x i₀.castSucc) < -(2 / (R_seq k) ^ 2)
              · have hopen_deep : IsOpen {y : SpacetimeN (m + 1) |
                    minkowskiSq4 (y i₀.succ - y i₀.castSucc) < -(2 / (R_seq k) ^ 2)} :=
                  isOpen_lt ((by unfold minkowskiSq4; fun_prop : Continuous minkowskiSq4).comp
                    ((continuous_apply i₀.succ).sub (continuous_apply i₀.castSucc))) continuous_const
                have hev_t : (fun t₂ : ℝ ↦ ((D_spec ^ q) (mkBox G k - mkCut G k)) (x + t₂ • v_act)) =ᶠ[𝓝 0]
                    (fun _ : ℝ ↦ (0 : ℂ)) := by
                  have hpre : (fun t₂ : ℝ ↦ x + t₂ • v_act) ⁻¹'
                      {y | minkowskiSq4 (y i₀.succ - y i₀.castSucc) < -(2 / (R_seq k) ^ 2)} ∈ 𝓝 (0 : ℝ) := by
                    refine (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds ?_
                    simpa using hopen_deep.mem_nhds hx_deep
                  refine eventually_of_mem hpre fun t₂ ht₂ ↦ ?_
                  dsimp only
                  rw [hDspec_Hk]
                  have hc1 : coneCut m i₀ (R_seq k) (x + t₂ • v_act) = 1 := by
                    unfold coneCut
                    apply Real.smoothTransition.one_of_one_le
                    have hlt : minkowskiSq4 ((x + t₂ • v_act) i₀.succ - (x + t₂ • v_act) i₀.castSucc) <
                        -(2 / (R_seq k) ^ 2) := ht₂
                    have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hRk_pos 2)
                    have hrhs : (R_seq k) ^ 2 * -(2 / (R_seq k) ^ 2) = -2 := by
                      field_simp [hRk_pos.ne']
                    linarith
                  rw [hc1, sub_self, Complex.ofReal_zero, zero_mul]
                rw [pow_cumDerivCLM_apply, (hev_t.iteratedDeriv r).eq_of_nhds, iteratedDeriv_const]
                simp only [ite_self, norm_zero, mul_zero]
                exact div_nonneg (hKcone_nn q r) hRk_pos.le
              · replace hx_deep : -(2 / (R_seq k) ^ 2) ≤ minkowskiSq4 (x i₀.succ - x i₀.castSucc) :=
                  not_lt.mp hx_deep
                -- Expand `((D_act^r) ((D_spec^q) H_k)) x` via 1D Leibniz in `t₂` + 2-step Leibniz on `mkBox G k`!
                rw [pow_cumDerivCLM_apply]
                simp_rw [hDspec_Hk]
                let c_fn : ℝ → ℂ := fun t₂ ↦ ((1 - coneCut m i₀ (R_seq k) (x + t₂ • v_act) : ℝ) : ℂ)
                let b_fn : ℝ → ℂ := fun t₂ ↦ ((D_spec ^ q) (mkBox G k)) (x + t₂ • v_act)
                have hc_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) c_fn :=
                  Complex.ofRealCLM.contDiff.comp
                    (contDiff_const.sub ((coneCut_contDiff m i₀ (R_seq k)).comp (by fun_prop)))
                have hb_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) b_fn :=
                  ((D_spec ^ q) (mkBox G k)).smooth'.comp (by fun_prop)
                have hleib1 : iteratedDeriv r (fun t₂ : ℝ ↦ c_fn t₂ * b_fn t₂) 0 =
                    ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
                      iteratedDeriv j c_fn 0 *
                      ((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x := by
                  have hm := iteratedDeriv_mul (x := (0 : ℝ)) (n := r)
                    (hc_cd.contDiffAt.of_le (by exact_mod_cast le_top))
                    (hb_cd.contDiffAt.of_le (by exact_mod_cast le_top))
                  change iteratedDeriv r (c_fn * b_fn) 0 = _
                  rw [hm]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [← pow_cumDerivCLM_apply]; push_cast; rfl
                -- Expand `((D_act ^ l) ((D_spec ^ q) (mkBox G k))) x` for every `l`!
                have hmkBox_exp : ∀ l : ℕ, ((D_act ^ l) ((D_spec ^ q) (mkBox G k))) x =
                    ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (l + 1),
                      (q.choose a₁ : ℝ) * (l.choose a₂ : ℝ) *
                        iteratedDeriv a₂ (fun t₂ : ℝ ↦
                          iteratedDeriv a₁ (fun t₁ : ℝ ↦
                            unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0 *
                        ((D_act ^ (l - a₂)) ((D_spec ^ (q - a₁)) G)) x := by
                  intro l
                  let u_fn : SpacetimeN (m + 1) → ℂ := fun y ↦ unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • y)
                  have hu_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) u_fn :=
                    (unitBoxSchwartz (m + 1)).smooth'.comp (contDiff_id.const_smul _)
                  have hs1 : ∀ y : SpacetimeN (m + 1), ((D_spec ^ q) (mkBox G k)) y =
                      ∑ a₁ ∈ Finset.range (q + 1), (q.choose a₁ : ℂ) *
                        (iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn (y + t₁ • v_spec)) 0 *
                          ((D_spec ^ (q - a₁)) G) y) := by
                    intro y; rw [pow_cumDerivCLM_apply]
                    have hv : (fun t₁ : ℝ ↦ mkBox G k (y + t₁ • v_spec)) =
                        (fun t₁ : ℝ ↦ u_fn (y + t₁ • v_spec)) * fun t₁ ↦ G (y + t₁ • v_spec) := by
                      funext t₁; dsimp [mkBox, u_fn]; rw [HasCompactSupport.toSchwartzMap_toFun]
                    have hm1 := iteratedDeriv_mul (x := (0 : ℝ)) (n := q)
                      (f := fun t₁ : ℝ ↦ u_fn (y + t₁ • v_spec))
                      (g := fun t₁ : ℝ ↦ G (y + t₁ • v_spec))
                      ((hu_cd.comp (by fun_prop)).contDiffAt.of_le (by exact_mod_cast le_top))
                      ((G.smooth'.comp (by fun_prop)).contDiffAt.of_le (by exact_mod_cast le_top))
                    rw [hv, hm1]
                    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
                    rw [← pow_cumDerivCLM_apply]; ring
                  rw [pow_cumDerivCLM_apply]
                  simp_rw [hs1]
                  let D₁ : SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
                    (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ v_spec).comp
                      (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)
                  have hp_ind : ∀ (p : ℕ) (Q : SchwartzMap (SpacetimeN (m + 1)) ℂ) (u : SpacetimeN (m + 1)),
                      iteratedDeriv p (fun t₁ : ℝ ↦ Q ((R_seq k)⁻¹ • (u + t₁ • v_spec))) 0 =
                        (((R_seq k)⁻¹ : ℝ) : ℂ) ^ p * ((D₁ ^ p) Q) ((R_seq k)⁻¹ • u) := by
                    intro p; induction p with
                    | zero => intro Q u; simp
                    | succ p ih =>
                      intro Q u; rw [iteratedDeriv_succ']
                      have hd : deriv (fun t₁ : ℝ ↦ Q ((R_seq k)⁻¹ • (u + t₁ • v_spec))) =
                          fun t₁ : ℝ ↦ (((R_seq k)⁻¹ : ℝ) : ℂ) * (D₁ Q) ((R_seq k)⁻¹ • (u + t₁ • v_spec)) := by
                        funext t₁
                        have hp1 : HasDerivAt (fun s : ℝ ↦ (R_seq k)⁻¹ • (u + s • v_spec)) ((R_seq k)⁻¹ • v_spec) t₁ := by
                          have h1 : HasDerivAt (fun s : ℝ ↦ u + s • v_spec) v_spec t₁ := by
                            simpa [one_smul] using ((hasDerivAt_id t₁).smul_const v_spec).const_add u
                          exact h1.const_smul (R_seq k)⁻¹
                        have hc := (Q.hasFDerivAt _).comp_hasDerivAt t₁ hp1
                        rw [map_smul, Complex.real_smul] at hc; exact hc.deriv
                      rw [hd, iteratedDeriv_const_mul_field, ih (D₁ Q) u, pow_succ]
                      change (((R_seq k)⁻¹ : ℝ) : ℂ) * ((((R_seq k)⁻¹ : ℝ) : ℂ) ^ p * ((D₁ ^ p) (D₁ Q)) ((R_seq k)⁻¹ • u)) =
                        ((((R_seq k)⁻¹ : ℝ) : ℂ) ^ p * (((R_seq k)⁻¹ : ℝ) : ℂ)) * ((D₁ ^ p) (D₁ Q)) ((R_seq k)⁻¹ • u)
                      ring
                  have hu_a1_cd : ∀ a₁ : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞))
                      (fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) := by
                    intro a₁
                    have heq : (fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) =
                        fun t₂ ↦ (((R_seq k)⁻¹ : ℝ) : ℂ) ^ a₁ *
                          ((D₁ ^ a₁) (unitBoxSchwartz (m + 1))) ((R_seq k)⁻¹ • (x + t₂ • v_act)) :=
                      funext fun t₂ ↦ hp_ind a₁ _ _
                    rw [heq]
                    exact contDiff_const.mul (((D₁ ^ a₁) (unitBoxSchwartz (m + 1))).smooth'.comp (by fun_prop))
                  have hterm_cd : ∀ a₁ : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞))
                      (fun t₂ : ℝ ↦ (q.choose a₁ : ℂ) *
                        (iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0 *
                          ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act))) := fun a₁ ↦
                    contDiff_const.mul ((hu_a1_cd a₁).mul (((D_spec ^ (q - a₁)) G).smooth'.comp (by fun_prop)))
                  change iteratedDeriv l (fun t₂ : ℝ ↦ ∑ a₁ ∈ Finset.range (q + 1),
                    (q.choose a₁ : ℂ) * (iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0 *
                      ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act))) 0 = _
                  rw [(iteratedDeriv_finset_sum _ _ (fun a₁ _ ↦ hterm_cd a₁) l 0).2]
                  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
                  rw [iteratedDeriv_const_mul_field]
                  have hm2 := iteratedDeriv_mul (x := (0 : ℝ)) (n := l)
                    (f := fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0)
                    (g := fun t₂ : ℝ ↦ ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act))
                    ((hu_a1_cd a₁).contDiffAt.of_le (by exact_mod_cast le_top))
                    ((((D_spec ^ (q - a₁)) G).smooth'.comp (by fun_prop)).contDiffAt.of_le (by exact_mod_cast le_top))
                  change (q.choose a₁ : ℂ) * iteratedDeriv l
                    ((fun t₂ : ℝ ↦ iteratedDeriv a₁ (fun t₁ : ℝ ↦ u_fn ((x + t₂ • v_act) + t₁ • v_spec)) 0) *
                      fun t₂ ↦ ((D_spec ^ (q - a₁)) G) (x + t₂ • v_act)) 0 = _
                  rw [hm2, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
                  rw [← pow_cumDerivCLM_apply]; push_cast; ring
                -- Subcase 2a: `0 ≤ minkowskiSq4 (x i₀.succ - x i₀.castSucc)` -> every `G` derivative vanishes at `x`!
                by_cases hx_causal : 0 ≤ minkowskiSq4 (x i₀.succ - x i₀.castSucc)
                · rw [hleib1]
                  have hz_sum : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
                      iteratedDeriv j c_fn 0 *
                      ((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x) = 0 := by
                    refine Finset.sum_eq_zero fun j _ ↦ ?_
                    rw [hmkBox_exp (r - j)]
                    have hz2 : (∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                        (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) *
                          iteratedDeriv a₂ (fun t₂ : ℝ ↦
                            iteratedDeriv a₁ (fun t₁ : ℝ ↦
                              unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0 *
                          ((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x) = 0 := by
                      refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
                      rw [spacelikeVanishN_iter i₀ hG_sp (q - a₁) (r - j - a₂) x hx_causal, mul_zero]
                    rw [hz2, mul_zero]
                  rw [hz_sum, norm_zero, mul_zero]
                  exact div_nonneg (hKcone_nn q r) hRk_pos.le
                · -- Subcase 2b: `-(2 / R_seq k ^ 2) ≤ minkowskiSq4 Δx < 0` AND `‖x‖ ≤ 2 * R_seq k`!
                  replace hx_causal : minkowskiSq4 (x i₀.succ - x i₀.castSucc) < 0 :=
                    not_le.mp hx_causal
                  let r_sp : ℝ := Real.sqrt (-minkowskiSq4 (x i₀.succ - x i₀.castSucc))
                  have hr_sp_le : r_sp ≤ Real.sqrt 2 / R_seq k := by
                    have h1 : -minkowskiSq4 (x i₀.succ - x i₀.castSucc) ≤ 2 / (R_seq k) ^ 2 := by
                      linarith [hx_deep]
                    calc r_sp ≤ Real.sqrt (2 / (R_seq k) ^ 2) := Real.sqrt_le_sqrt h1
                      _ = Real.sqrt 2 / R_seq k := by
                          rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hRk_pos.le]
                  have hr_sp_le1 : r_sp ≤ 1 := by
                    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
                      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                      exact Real.sqrt_le_sqrt (by norm_num)
                    exact hr_sp_le.trans ((div_le_one hRk_pos).mpr (hsqrt2_le2.trans hRk_ge2))
                  -- Bound `‖iteratedDeriv j c_fn 0‖ ≤ (1 + C_quad j) * (8 * R_seq k ^ 3) ^ j`
                  have hc_bd : ∀ j : ℕ, ‖iteratedDeriv j c_fn 0‖ ≤
                      ((1 + C_quad j) * (8 : ℝ) ^ j) * (R_seq k) ^ (3 * j) := by
                    intro j
                    let Δx : Spacetime4 := x i₀.succ - x i₀.castSucc
                    let c₀ : ℝ := -(R_seq k) ^ 2 * minkowskiSq4 Δx - 1
                    let c₁ : ℝ := -(2 * (R_seq k) ^ 2 * Δx 0)
                    let c₂ : ℝ := -((R_seq k) ^ 2)
                    let B : ℝ := 8 * (R_seq k) ^ 3
                    have hB1 : 1 ≤ B := by
                      have : (1 : ℝ) ≤ (R_seq k) ^ 3 := one_le_pow₀ hRk_ge1
                      dsimp [B]; linarith
                    have hΔx0_abs : |Δx 0| ≤ 4 * R_seq k := by
                      dsimp [Δx]
                      have h1 : |x i₀.succ 0| ≤ 2 * R_seq k :=
                        ((norm_le_pi_norm (x i₀.succ) 0).trans (norm_le_pi_norm x i₀.succ)).trans hx_ext
                      have h2 : |x i₀.castSucc 0| ≤ 2 * R_seq k :=
                        ((norm_le_pi_norm (x i₀.castSucc) 0).trans (norm_le_pi_norm x i₀.castSucc)).trans hx_ext
                      calc |x i₀.succ 0 - x i₀.castSucc 0|
                          = |x i₀.succ 0 + -(x i₀.castSucc 0)| := by ring_nf
                        _ ≤ |x i₀.succ 0| + |-(x i₀.castSucc 0)| := abs_add_le _ _
                        _ = |x i₀.succ 0| + |x i₀.castSucc 0| := by rw [abs_neg]
                        _ ≤ 4 * R_seq k := by linarith
                    have hc₁_le : |c₁| ≤ B := by
                      dsimp [c₁, B]
                      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * (R_seq k) ^ 2)]
                      calc 2 * (R_seq k) ^ 2 * |Δx 0|
                          ≤ 2 * (R_seq k) ^ 2 * (4 * R_seq k) :=
                            mul_le_mul_of_nonneg_left hΔx0_abs (by positivity)
                        _ = 8 * (R_seq k) ^ 3 := by ring
                    have hc₂_le : 2 * |c₂| ≤ B := by
                      dsimp [c₂, B]
                      rw [abs_neg, abs_of_pos (pow_pos hRk_pos 2)]
                      have : (R_seq k) ^ 2 ≤ (R_seq k) ^ 3 :=
                        pow_le_pow_right₀ hRk_ge1 (by decide)
                      linarith
                    have hcone_poly : ∀ t₂ : ℝ,
                        coneCut m i₀ (R_seq k) (x + t₂ • v_act) =
                          Real.smoothTransition (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) := by
                      intro t₂
                      unfold coneCut
                      congr 1
                      have hdiff : (x + t₂ • v_act) i₀.succ - (x + t₂ • v_act) i₀.castSucc =
                          ![Δx 0 + t₂, Δx 1, Δx 2, Δx 3] := by
                        ext μ
                        have h := cumShiftVec_diff m (actSlotVec m i₀ η₀) x t₂ i₀ μ
                        dsimp [actSlotVec, η₀] at h
                        simp only [↓reduceIte] at h
                        fin_cases μ <;> (dsimp [v_act, Δx, η₀, timeAxisEta] at h ⊢; simpa using h)
                      rw [hdiff]
                      dsimp [c₀, c₁, c₂]
                      unfold minkowskiSq4
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
                      ring
                    have hcfn_eq : c_fn = fun t₂ : ℝ ↦
                        (1 : ℂ) - ((Real.smoothTransition (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) : ℝ) : ℂ) := by
                      funext t₂; dsimp [c_fn]; rw [hcone_poly t₂]; push_cast; rfl
                    -- Relate complex `iteratedDeriv j (ofReal ∘ g)` to real `iteratedDeriv j g`
                    have hofReal_iter : ∀ (p : ℕ) (g : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) g →
                        ∀ t : ℝ, iteratedDeriv p (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) t =
                          ((iteratedDeriv p g t : ℝ) : ℂ) := by
                      intro p; induction p with
                      | zero => intro g _ t; rfl
                      | succ p ih =>
                        intro g hg t
                        rw [iteratedDeriv_succ, iteratedDeriv_succ]
                        have hfun : iteratedDeriv p (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) =
                            fun s : ℝ ↦ ((iteratedDeriv p g s : ℝ) : ℂ) := funext (ih g hg)
                        rw [hfun]
                        have hd : HasDerivAt (iteratedDeriv p g) (deriv (iteratedDeriv p g) t) t :=
                          ((contDiff_top_iteratedDeriv hg p).differentiable
                            (by decide)).differentiableAt.hasDerivAt
                        change deriv (⇑Complex.ofRealCLM ∘ iteratedDeriv p g) t = _
                        simpa using ((Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt t hd).deriv
                    have hquad_bd := hCquad j c₀ c₁ c₂ B hB1 hc₁_le hc₂_le
                    have hB_pow : B ^ j = (8 : ℝ) ^ j * (R_seq k) ^ (3 * j) := by
                      dsimp [B]; rw [mul_pow, ← pow_mul]
                    rcases j with _ | j'
                    · simp only [pow_zero, mul_one] at hquad_bd
                      simp only [iteratedDeriv_zero, mul_zero, pow_zero, mul_one]
                      rw [hcfn_eq]
                      calc ‖(1 : ℂ) - ((Real.smoothTransition (c₀ + c₁ * 0 + c₂ * 0 ^ 2) : ℝ) : ℂ)‖
                          ≤ 1 + ‖((Real.smoothTransition (c₀ + c₁ * 0 + c₂ * 0 ^ 2) : ℝ) : ℂ)‖ :=
                            (norm_sub_le _ _).trans (by rw [norm_one])
                        _ = 1 + ‖iteratedDeriv 0 (fun t : ℝ ↦ Real.smoothTransition (c₀ + c₁ * t + c₂ * t ^ 2)) 0‖ := by
                            rw [iteratedDeriv_zero, Complex.norm_real]
                        _ ≤ 1 + C_quad 0 := add_le_add_right hquad_bd 1
                    · rw [hcfn_eq, iteratedDeriv_const_sub (Nat.succ_pos j') (1 : ℂ), iteratedDeriv_neg,
                        norm_neg,
                        hofReal_iter (j' + 1) (fun t₂ : ℝ ↦ Real.smoothTransition (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2))
                          (Real.smoothTransition.contDiff.comp (by fun_prop)) 0,
                        Complex.norm_real]
                      calc ‖iteratedDeriv (j' + 1) (fun t : ℝ ↦ Real.smoothTransition (c₀ + c₁ * t + c₂ * t ^ 2)) 0‖
                          ≤ C_quad (j' + 1) * B ^ (j' + 1) := hquad_bd
                        _ ≤ (1 + C_quad (j' + 1)) * B ^ (j' + 1) :=
                            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                        _ = ((1 + C_quad (j' + 1)) * (8 : ℝ) ^ (j' + 1)) * (R_seq k) ^ (3 * (j' + 1)) := by
                            rw [hB_pow]; ring
                  -- Combine `hc_bd` with `hmkBox_exp` + `hCfl` + `r_sp^N_flat ≤ (√2)^N_flat / R_k^N_flat`!
                  have hr_pow_le : r_sp ^ N_flat ≤ (2 : ℝ) ^ N_flat * ((R_seq k) ^ N_flat)⁻¹ := by
                    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
                      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                      exact Real.sqrt_le_sqrt (by norm_num)
                    calc r_sp ^ N_flat ≤ (Real.sqrt 2 / R_seq k) ^ N_flat :=
                          pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_sp_le N_flat
                      _ ≤ (2 / R_seq k) ^ N_flat :=
                          pow_le_pow_left₀ (by positivity)
                            (div_le_div_of_nonneg_right hsqrt2_le2 hRk_pos.le) N_flat
                      _ = (2 : ℝ) ^ N_flat * ((R_seq k) ^ N_flat)⁻¹ := by
                          rw [div_eq_mul_inv, mul_pow, inv_pow]
                  rw [hleib1]
                  calc (1 + ‖x‖) ^ N_sem * ‖∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
                        iteratedDeriv j c_fn 0 *
                        ((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x‖
                      ≤ ∑ j ∈ Finset.range (r + 1),
                          (1 + ‖x‖) ^ N_sem * ((r.choose j : ℝ) * ‖iteratedDeriv j c_fn 0‖ *
                            ‖((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x‖) := by
                        calc _ ≤ (1 + ‖x‖) ^ N_sem * ∑ j ∈ Finset.range (r + 1),
                              ‖(r.choose j : ℝ) * iteratedDeriv j c_fn 0 *
                                ((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x‖ :=
                              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                          _ = _ := by
                              rw [Finset.mul_sum]
                              refine Finset.sum_congr rfl fun j _ ↦ ?_
                              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_natCast]
                    _ ≤ ∑ j ∈ Finset.range (r + 1),
                          ((r.choose j : ℝ) * ((1 + C_quad j) * (8 : ℝ) ^ j) *
                            (∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                              (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                C_fl (q - a₁) (r - j - a₂) * (2 : ℝ) ^ N_flat)) / R_seq k := by
                        refine Finset.sum_le_sum fun j hj ↦ ?_
                        have hj_le_r : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                        have h3j_le : 3 * j + 1 ≤ N_flat := by dsimp [N_flat]; omega
                        have hR_ratio : (R_seq k) ^ (3 * j) * ((R_seq k) ^ N_flat)⁻¹ ≤ (R_seq k)⁻¹ := by
                          have h1 : (R_seq k) ^ (3 * j + 1) ≤ (R_seq k) ^ N_flat :=
                            pow_le_pow_right₀ hRk_ge1 h3j_le
                          rw [pow_succ] at h1
                          have h2 := mul_le_mul_of_nonneg_right h1
                            (inv_nonneg.mpr (mul_nonneg (pow_pos hRk_pos N_flat).le hRk_pos.le))
                          have hcL : (R_seq k) ^ (3 * j) * R_seq k * (((R_seq k) ^ N_flat)⁻¹ * (R_seq k)⁻¹) =
                              (R_seq k) ^ (3 * j) * ((R_seq k) ^ N_flat)⁻¹ := by
                            field_simp [hRk_pos.ne']
                          have hcR : (R_seq k) ^ N_flat * (((R_seq k) ^ N_flat)⁻¹ * (R_seq k)⁻¹) =
                              (R_seq k)⁻¹ := by
                            field_simp [hRk_pos.ne']
                          rw [mul_inv] at h2
                          linarith
                        -- Bound `(1 + ‖x‖)^N_sem * ‖((D_act^(r-j)) ((D_spec^q) (mkBox G k))) x‖`
                        have hbox_pt : (1 + ‖x‖) ^ N_sem * ‖((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x‖ ≤
                            (∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                              (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                C_fl (q - a₁) (r - j - a₂) * (2 : ℝ) ^ N_flat) * ((R_seq k) ^ N_flat)⁻¹ := by
                          rw [hmkBox_exp (r - j), Finset.sum_mul]
                          calc (1 + ‖x‖) ^ N_sem * ‖∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                                (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) *
                                  iteratedDeriv a₂ (fun t₂ : ℝ ↦
                                    iteratedDeriv a₁ (fun t₁ : ℝ ↦
                                      unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0 *
                                  ((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖
                              ≤ ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                                  (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                    ((1 + ‖x‖) ^ N_sem * ‖((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖) := by
                                calc _ ≤ (1 + ‖x‖) ^ N_sem * ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                                      ‖(q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) *
                                        iteratedDeriv a₂ (fun t₂ : ℝ ↦
                                          iteratedDeriv a₁ (fun t₁ : ℝ ↦
                                            unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0 *
                                        ((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖ :=
                                      mul_le_mul_of_nonneg_left
                                        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
                                        (by positivity)
                                  _ = ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                                      (1 + ‖x‖) ^ N_sem * ‖(q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) *
                                        iteratedDeriv a₂ (fun t₂ : ℝ ↦
                                          iteratedDeriv a₁ (fun t₁ : ℝ ↦
                                            unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0 *
                                        ((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖ := by
                                      rw [Finset.mul_sum]
                                      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
                                  _ ≤ _ := by
                                      refine Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦ ?_
                                      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_natCast,
                                        Complex.norm_real, Real.norm_natCast]
                                      have hb_le := hCB a₁ a₂ k x
                                      calc (1 + ‖x‖) ^ N_sem *
                                            ((q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) *
                                              ‖iteratedDeriv a₂ (fun t₂ : ℝ ↦
                                                iteratedDeriv a₁ (fun t₁ : ℝ ↦
                                                  unitBoxSchwartz (m + 1)
                                                    ((R_seq k)⁻¹ • (x + t₂ • v_act + t₁ • v_spec))) 0) 0‖ *
                                              ‖((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖)
                                          ≤ (1 + ‖x‖) ^ N_sem *
                                              ((q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                                ‖((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖) :=
                                            mul_le_mul_of_nonneg_left
                                              (mul_le_mul_of_nonneg_right
                                                (mul_le_mul_of_nonneg_left hb_le (by positivity))
                                                (norm_nonneg _))
                                              (by positivity)
                                        _ = _ := by ring
                            _ ≤ ∑ a₁ ∈ Finset.range (q + 1),
                                  (∑ a₂ ∈ Finset.range (r - j + 1),
                                    (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                      C_fl (q - a₁) (r - j - a₂) * (2 : ℝ) ^ N_flat) * ((R_seq k) ^ N_flat)⁻¹ := by
                                refine Finset.sum_le_sum fun a₁ _ ↦ ?_
                                rw [Finset.sum_mul]
                                refine Finset.sum_le_sum fun a₂ _ ↦ ?_
                                have hfl := (hCfl (q - a₁) (r - j - a₂) x hx_causal hr_sp_le1).trans
                                  (mul_le_mul_of_nonneg_left hr_pow_le (hCfl_nn _ _))
                                have hpre_nn : 0 ≤ (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ :=
                                  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hCB_nn a₁ a₂)
                                calc (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                      ((1 + ‖x‖) ^ N_sem * ‖((D_act ^ (r - j - a₂)) ((D_spec ^ (q - a₁)) G)) x‖)
                                    ≤ (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                                        (C_fl (q - a₁) (r - j - a₂) * ((2 : ℝ) ^ N_flat * ((R_seq k) ^ N_flat)⁻¹)) :=
                                      mul_le_mul_of_nonneg_left hfl hpre_nn
                                  _ = _ := by ring
                        let S_inner : ℝ := ∑ a₁ ∈ Finset.range (q + 1), ∑ a₂ ∈ Finset.range (r - j + 1),
                          (q.choose a₁ : ℝ) * ((r - j).choose a₂ : ℝ) * C_B a₁ a₂ *
                            C_fl (q - a₁) (r - j - a₂) * (2 : ℝ) ^ N_flat
                        have hS_nn : 0 ≤ S_inner :=
                          Finset.sum_nonneg fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦
                            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                              (hCB_nn a₁ a₂)) (hCfl_nn _ _)) (by positivity)
                        have hc_j := hc_bd j
                        have hcoef_nn : 0 ≤ (r.choose j : ℝ) * ((1 + C_quad j) * (8 : ℝ) ^ j) :=
                          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith [hCq1 j]) (by positivity))
                        calc (1 + ‖x‖) ^ N_sem * ((r.choose j : ℝ) * ‖iteratedDeriv j c_fn 0‖ *
                              ‖((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x‖)
                            = ((r.choose j : ℝ) * ‖iteratedDeriv j c_fn 0‖) *
                                ((1 + ‖x‖) ^ N_sem * ‖((D_act ^ (r - j)) ((D_spec ^ q) (mkBox G k))) x‖) := by ring
                          _ ≤ ((r.choose j : ℝ) * (((1 + C_quad j) * (8 : ℝ) ^ j) * (R_seq k) ^ (3 * j))) *
                                (S_inner * ((R_seq k) ^ N_flat)⁻¹) :=
                              mul_le_mul (mul_le_mul_of_nonneg_left hc_j (Nat.cast_nonneg _)) hbox_pt
                                (mul_nonneg (by positivity) (norm_nonneg _))
                                (mul_nonneg (Nat.cast_nonneg _)
                                  (mul_nonneg (mul_nonneg (by linarith [hCq1 j]) (by positivity)) (by positivity)))
                          _ = ((r.choose j : ℝ) * ((1 + C_quad j) * (8 : ℝ) ^ j) * S_inner) *
                                ((R_seq k) ^ (3 * j) * ((R_seq k) ^ N_flat)⁻¹) := by ring
                          _ ≤ ((r.choose j : ℝ) * ((1 + C_quad j) * (8 : ℝ) ^ j) * S_inner) * (R_seq k)⁻¹ :=
                              mul_le_mul_of_nonneg_left hR_ratio (mul_nonneg hcoef_nn hS_nn)
                          _ = ((r.choose j : ℝ) * ((1 + C_quad j) * (8 : ℝ) ^ j) * S_inner) / R_seq k :=
                              (div_eq_mul_inv _ _).symm
                    _ = K_cone q r / R_seq k := by
                        dsimp [K_cone]; rw [Finset.sum_div]
          let C_tot2 : ℝ := C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2), K_cone q r
          have hnorm_W2 : ∀ k : ℕ, ‖W (mkBox G k - mkCut G k)‖ ≤ C_tot2 / R_seq k := fun k ↦ by
            calc ‖W (mkBox G k - mkCut G k)‖
                ≤ C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
                    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
                      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
                      ((D_act ^ r) ((D_spec ^ q) (mkBox G k - mkCut G k))) := hW_bd _
              _ ≤ C₂ * ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
                    K_cone q r / R_seq k :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r hr ↦
                      hcone_sem k q r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hC₂_nn
              _ = C_tot2 / R_seq k := by
                  dsimp [C_tot2]
                  have hs : (∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2), K_cone q r) /
                      R_seq k =
                      ∑ q ∈ Finset.range (K₁ + 2), ∑ r ∈ Finset.range (K₂ + 2),
                        K_cone q r / R_seq k := by
                    rw [Finset.sum_div]
                    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _
                  rw [← hs, ← mul_div_assoc]
          have ht_zero2 : Tendsto (fun k : ℕ ↦ C_tot2 / R_seq k) atTop (𝓝 0) := by
            refine tendsto_const_nhds.div_atTop ?_
            rw [Filter.tendsto_atTop]
            intro b
            obtain ⟨N, hN⟩ := exists_nat_gt b
            refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
            have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            dsimp [R_seq]; linarith
          exact squeeze_zero_norm hnorm_W2 ht_zero2
      -- Conclude `W (schwartzPermN (m + 1) σ F) = W F` from `mkCut` symmetry + `locality_of_compact_spacelike_support`!
      have hF_sp : SpacelikeVanishN m i₀ F := by
        intro x hx; by_contra hne
        have hlt := hF x hne
        have hisucc : i₀.succ = ⟨i.1 + 1, hi⟩ := Fin.ext rfl
        have hicast : i₀.castSucc = i := Fin.ext rfl
        have hsymm : minkowskiSq4 (x i₀.succ - x i₀.castSucc) = minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) := by
          rw [hisucc, hicast]; unfold minkowskiSq4; simp; ring
        linarith
      have hswapF_sp : SpacelikeVanishN m i₀ (schwartzPermN (m + 1) σ F) := by
        intro x hx
        have hisucc : i₀.succ = ⟨i.1 + 1, hi⟩ := Fin.ext rfl
        have hicast : i₀.castSucc = i := Fin.ext rfl
        have hdiff : (permEquivN (m + 1) σ x) i₀.succ - (permEquivN (m + 1) σ x) i₀.castSucc =
            -(x i₀.succ - x i₀.castSucc) := by
          ext μ; change x (σ i₀.succ) μ - x (σ i₀.castSucc) μ = -(x i₀.succ μ - x i₀.castSucc μ)
          rw [hisucc, hicast, Equiv.swap_apply_right, Equiv.swap_apply_left]; ring
        have hsq : minkowskiSq4 ((permEquivN (m + 1) σ x) i₀.succ - (permEquivN (m + 1) σ x) i₀.castSucc) =
            minkowskiSq4 (x i₀.succ - x i₀.castSucc) := by
          rw [hdiff]; unfold minkowskiSq4; simp; ring
        exact hF_sp (permEquivN (m + 1) σ x) (by linarith)
      have hmkCut_swap : ∀ k : ℕ,
          mkCut (schwartzPermN (m + 1) σ F) k = schwartzPermN (m + 1) σ (mkCut F k) := by
        intro k; ext x
        dsimp [mkCut, mkBox]
        change ((coneCut m i₀ (R_seq k) x : ℝ) : ℂ) *
            (unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • x) * F (permEquivN (m + 1) σ x)) =
          ((coneCut m i₀ (R_seq k) (permEquivN (m + 1) σ x) : ℝ) : ℂ) *
            (unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • permEquivN (m + 1) σ x) * F (permEquivN (m + 1) σ x))
        have hsmul_perm : (R_seq k)⁻¹ • permEquivN (m + 1) σ x = permEquivN (m + 1) σ ((R_seq k)⁻¹ • x) := rfl
        rw [coneCut_swap_eq m i hi (R_seq k) x, hsmul_perm, unitBoxSchwartz_perm]
      have hW_cut_eq : ∀ k : ℕ, W (schwartzPermN (m + 1) σ (mkCut F k)) = W (mkCut F k) := by
        intro k
        let K_k : Set (SpacetimeN (m + 1)) :=
          Metric.closedBall (0 : SpacetimeN (m + 1)) (2 * R_seq k) ∩
            {x : SpacetimeN (m + 1) | minkowskiSq4 (x i₀.succ - x i₀.castSucc) ≤ -(1 / (R_seq k) ^ 2)}
        have hKk_cpt : IsCompact K_k :=
          (isCompact_closedBall _ _).inter_right
            (isClosed_le ((by unfold minkowskiSq4; fun_prop : Continuous minkowskiSq4).comp
              ((continuous_apply i₀.succ).sub (continuous_apply i₀.castSucc))) continuous_const)
        have hKk_sp : ∀ x ∈ K_k, minkowskiSq4 (x i₀.succ - x i₀.castSucc) < 0 := fun x hx ↦
          lt_of_le_of_lt hx.2 (neg_neg_of_pos (div_pos one_pos (pow_pos (hR_pos k) 2)))
        refine locality_of_compact_spacelike_support hC₀ hlaws ho4 hreal i hi hKk_cpt hKk_sp
          (mkCut F k) fun x hx ↦ ?_
        change ((coneCut m i₀ (R_seq k) x : ℝ) : ℂ) *
          (unitBoxSchwartz (m + 1) ((R_seq k)⁻¹ • x) * F x) = 0
        by_cases hball : x ∈ Metric.closedBall (0 : SpacetimeN (m + 1)) (2 * R_seq k)
        · have hnot_cone : ¬ (minkowskiSq4 (x i₀.succ - x i₀.castSucc) ≤ -(1 / (R_seq k) ^ 2)) :=
            fun hc ↦ hx ⟨hball, hc⟩
          replace hnot_cone : -(1 / (R_seq k) ^ 2) < minkowskiSq4 (x i₀.succ - x i₀.castSucc) :=
            not_le.mp hnot_cone
          have hc0 : coneCut m i₀ (R_seq k) x = 0 := by
            unfold coneCut
            apply Real.smoothTransition.zero_of_nonpos
            have hmul := mul_lt_mul_of_pos_left hnot_cone (pow_pos (hR_pos k) 2)
            have hlhs : (R_seq k) ^ 2 * -(1 / (R_seq k) ^ 2) = -1 := by
              field_simp [(hR_pos k).ne']
            linarith
          rw [hc0, Complex.ofReal_zero, zero_mul]
        · have hsmul_not : (R_seq k)⁻¹ • x ∉ Metric.closedBall (0 : SpacetimeN (m + 1)) (2 * 1) := by
            intro hmem
            apply hball
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (hR_pos k)), mul_one] at hmem
            rw [Metric.mem_closedBall, dist_zero_right]
            have hm := mul_le_mul_of_nonneg_left hmem (hR_pos k).le
            have hc : (R_seq k) * ((R_seq k)⁻¹ * ‖x‖) = ‖x‖ :=
              mul_inv_cancel_left₀ (hR_pos k).ne' ‖x‖
            linarith
          have hb0 : locBoxBump (m + 1) 0 1 ((R_seq k)⁻¹ • x) = 0 := by
            by_contra hne
            exact hsmul_not ((locBoxBump_props (0 : SpacetimeN (m + 1)) one_pos).2.2.2 _ hne)
          rw [unitBoxSchwartz_apply, hb0, Complex.ofReal_zero, zero_mul, mul_zero]
      have ht_F := hcut_tendsto F hF_sp
      have ht_sw := hcut_tendsto (schwartzPermN (m + 1) σ F) hswapF_sp
      have hconst_diff : ∀ k : ℕ,
          W (schwartzPermN (m + 1) σ F) - W F =
            W (schwartzPermN (m + 1) σ F - mkCut (schwartzPermN (m + 1) σ F) k) -
              W (F - mkCut F k) := fun k ↦ by
        rw [map_sub, map_sub, hmkCut_swap k, hW_cut_eq k]; ring
      have ht_diff : Tendsto (fun _ : ℕ ↦ W (schwartzPermN (m + 1) σ F) - W F) atTop (𝓝 0) := by
        simpa only [← hconst_diff, sub_zero] using ht_sw.sub ht_F
      exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht_diff)


/-! ## Section 4. Known-Answer Evaluation of `wightmanOfOffDiag` on `modelS` (`TL4`) -/

/-- **TL4 (EXPLICIT KNOWN ANSWER ON THE FAIR SIGN `modelS`):**
    For every `m : ℕ` and `F : 𝓢(SpacetimeN (m + 1), ℂ)`,
      `wightmanOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F =
        evenWeight (m + 1) * ∫ x : SpacetimeN (m + 1), F x`
    (`= ∫ x, F x` when `m + 1` is even, and `0` when `m + 1` is odd). -/
theorem modelS_wightmanOfOffDiag_succ (m : ℕ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    wightmanOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F =
      evenWeight (m + 1) * ∫ x : SpacetimeN (m + 1), F x := by
  haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hbnd := wightmanOfOffDiag_boundary le_rfl coin_limitLaws modelS_o4 modelS_real m
    timeAxisEta_mem_forwardCone4D F
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ x : SpacetimeN (m + 1),
        F x * tubeKernel le_rfl coin_limitLaws modelS_o4 modelS_real m
          (minkowskiTubeDiff m timeAxisEta ε x)) =
      evenWeight (m + 1) * ∫ x : SpacetimeN (m + 1), F x := by
    refine eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hcongr : ∀ x : SpacetimeN (m + 1),
        F x * tubeKernel le_rfl coin_limitLaws modelS_o4 modelS_real m
          (minkowskiTubeDiff m timeAxisEta ε x) =
        evenWeight (m + 1) * F x := fun x ↦ by
      rw [modelS_tubeKernel_eq_evenWeight m
        (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε_pos x j), mul_comm]
    simp_rw [hcongr, integral_const_mul]
  exact tendsto_nhds_unique hbnd (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

end

end Aperanton.OffDiagTubePolyBoundAndLocality4D

