/-
  Aperanton/HotDeconfinementAndLinkGap.lean -- ΕΚΠΥΡΩΣΙΣ (`ekpyrosis` / `ekpy_`):
    Unconditional Continuity of `wilsonPartition4D` & `swapDefect4D`, Finite-Rank `gramSlice`
    Schur Top-Eigenvalue Bound & Infinite-Rank `K → ∞` Cancellation, `SU(2)` Single-Link
    Boltzmann-Haar `β^{-3/2}` Asymptotic (`69.14 Theorem HOT` + `HOT-D0`), Spanning-Tree
    Discrete Flat-Bundle Bijection & `≥ ln 8` Deconfinement (`69.73 THEOREM FLAT` + McKay
    Central-CA Census), Tilted `S³` Single-Link Spectral Gap `≥ 3` (`Κ1.90 Lemma V`) & 4D
    Patch-Overlap `LP-B` Hierarchy (`W7`), and Exact 2D Gibbs Variance & Zero-Loss Rung (`W9`).

  Serves:
    `DOCS/III-EKPYROSIS-THE-HOT-DECONFINEMENT-AND-LINK-GAP-PREREGISTRATION.md` (`c33c3d1af7`),
    `STDLIB/iii/aether/ekpyrosis.iii`,
    `STDLIB/scripts/ekpyrosis_gate.sh`.

  Honest Scope Boundary:
    Classical Osterwalder–Seiler / Borgs–Seiler weak-coupling deconfinement, Schur's test,
    Jordan's inequality, Barta's first-order method (`Κ1.90`), Bochner/Knabe patch overlap (`W7`),
    and 2D character expansion (`W9`) carry `W = 0`. None of these four pillars claims by itself
    to discharge `ColdWithARate` across the 4D crossover band.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.PeterWeylCompletenessSU2

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Aperanton.Ekpyrosis

open Filter Set Topology MeasureTheory Matrix Finset intervalIntegral
open Aperanton.LatticeGaugeModel4D
open scoped BigOperators

noncomputable section

/-! ## Section 1. Unconditional Continuity of `wilsonPartition4D` & `swapDefect4D` (`Pillar I-A`) -/

section ContinuityAndIVT

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Unconditional continuity of `β ↦ wilsonPartition4D G s β N` on all of `ℝ` for any compact
    topological group `G` and continuous single-plaquette action `s : G → ℝ`. -/
theorem continuous_wilsonPartition4D {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Continuous (fun β : ℝ ↦ wilsonPartition4D G s β N) := by
  rw [continuous_iff_continuousAt]
  intro β₀
  let Kset : Set ℝ := Set.Icc (β₀ - 1) (β₀ + 1)
  haveI : CompactSpace Kset := isCompact_iff_compactSpace.mp isCompact_Icc
  have hjoint : Continuous (fun p : Kset × (Link4D N → G) ↦
      wilsonBoltzmann4D s (p.1 : ℝ) p.2) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    refine Real.continuous_exp.comp ((continuous_subtype_val.comp continuous_fst).mul ?_)
    exact continuous_finsetSum _ fun q _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G q).comp continuous_snd)
  have hK : Continuous (fun x : Kset ↦ wilsonPartition4D G s (x : ℝ) N) :=
    continuous_integral_compact (linkHaar4D G N)
      (fun (x : Kset) (U : Link4D N → G) ↦ wilsonBoltzmann4D s (x : ℝ) U) hjoint
  have hOn : ContinuousOn (fun β : ℝ ↦ wilsonPartition4D G s β N) Kset :=
    continuousOn_iff_continuous_domRestrict.mpr hK
  exact hOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Unconditional continuity of `β ↦ swapDefect4D G s β L` on all of `ℝ` for every `L : ℕ`. -/
theorem continuous_swapDefect4D {s : G → ℝ} (hs : Continuous s) (L : ℕ) :
    Continuous (fun β : ℝ ↦ swapDefect4D G s β L) := by
  unfold swapDefect4D
  split_ifs with hL
  · letI : NeZero L := ⟨hL.ne'⟩
    have hmax : Continuous (fun β : ℝ ↦ max β 0) := continuous_id.max continuous_const
    have h1 : Continuous (fun β : ℝ ↦ wilsonPartition4D G s (max β 0) (boxHalf4D L)) :=
      (continuous_wilsonPartition4D G hs (boxHalf4D L)).comp hmax
    have h2 : Continuous (fun β : ℝ ↦ wilsonPartition4D G s (max β 0) (boxFull4D L)) :=
      (continuous_wilsonPartition4D G hs (boxFull4D L)).comp hmax
    exact (continuous_const.mul (h1.log fun β ↦ (wilsonPartition4D_pos G hs _ _).ne')).sub
      (h2.log fun β ↦ (wilsonPartition4D_pos G hs _ _).ne')
  · exact continuous_const

/-- Automatic discharge of `hcont` in the bar-hitting IVT weld for `swapDefect4D G s`:
    any cold schedule `swapDefect4D G s (β_cold m) (L m) ≤ bar` paired with a finite-box hot
    witness `bar ≤ swapDefect4D G s β_hot (L m)` produces an exact bar-hitting coupling
    `swapDefect4D G s (β_star m) (L m) = bar`. -/
theorem exists_bar_hitting_schedule_swapDefect4D {s : G → ℝ} (hs : Continuous s)
    (L : ℕ → ℕ) (β_cold : ℕ → ℝ) (bar : ℝ)
    (hcold : ∀ m : ℕ, swapDefect4D G s (β_cold m) (L m) ≤ bar)
    (hhot : ∀ m : ℕ, ∃ β_hot : ℝ, β_cold m ≤ β_hot ∧ bar ≤ swapDefect4D G s β_hot (L m)) :
    ∃ β_star : ℕ → ℝ, ∀ m : ℕ,
      β_cold m ≤ β_star m ∧ swapDefect4D G s (β_star m) (L m) = bar := by
  have hex : ∀ m : ℕ, ∃ b : ℝ, β_cold m ≤ b ∧ swapDefect4D G s b (L m) = bar := by
    intro m
    obtain ⟨β_hot, hle, hhi⟩ := hhot m
    obtain ⟨b, hb_Icc, hb_eq⟩ := intermediate_value_Icc hle
      (continuous_swapDefect4D G hs (L m)).continuousOn ⟨hcold m, hhi⟩
    exact ⟨b, hb_Icc.1, hb_eq⟩
  choose β_star hβ_star using hex
  exact ⟨β_star, hβ_star⟩

end ContinuityAndIVT

/-! ## Section 2. Finite-Rank `gramSlice` Schur Bound & Infinite-Rank Hot Inequality (`Pillar I-B`) -/

section SchurTransferBound

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Single-link shifted-character Haar integral invariantly reduces `w ↦ v₀ * w⁻¹` to `g ↦ g`. -/
lemma integral_exp_charPlaq_mul_inv {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (v₀ : G) :
    (∫ w : G, Real.exp (β * charPlaq G R (v₀ * w⁻¹)) ∂(probHaar G)) =
      ∫ g : G, Real.exp (β * charPlaq G R g) ∂(probHaar G) := by
  rw [integral_inv_eq_self (fun w : G ↦ Real.exp (β * charPlaq G R (v₀ * w))) (probHaar G)]
  exact integral_mul_left_eq_self (fun g : G ↦ Real.exp (β * charPlaq G R g)) v₀

/-- Raw slice kernel `K_raw(V, W) = ∑ Γ, rawSliceFeat Γ V * rawSliceFeat Γ W` factors into spatial
    half-weights times the product of temporal `wPoly` link kernels. -/
lemma sum_rawSliceFeat_mul_eq (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (V W : Link3D M → G) :
    (∑ Γ : SliceMode M d K, rawSliceFeat G R β Γ V * rawSliceFeat G R β Γ W) =
      (halfSpat3D G R β K V * halfSpat3D G R β K W) *
        ∏ e : Link3D M, wPoly G R β K (V e * (W e)⁻¹) := by
  calc (∑ Γ : SliceMode M d K, rawSliceFeat G R β Γ V * rawSliceFeat G R β Γ W)
      = (halfSpat3D G R β K V * halfSpat3D G R β K W) *
          ∑ Γ : SliceMode M d K, ∏ e : Link3D M,
            (polyModeFn G R β (Γ e) (V e) * polyModeFn G R β (Γ e) (W e)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Γ _ ↦ ?_
          unfold rawSliceFeat
          rw [Finset.prod_mul_distrib]
          ring
    _ = (halfSpat3D G R β K V * halfSpat3D G R β K W) *
          ∏ e : Link3D M, ∑ γ : PolyMode d K,
            polyModeFn G R β γ (V e) * polyModeFn G R β γ (W e) := by
          rw [Fintype.prod_sum]
    _ = (halfSpat3D G R β K V * halfSpat3D G R β K W) *
          ∏ e : Link3D M, wPoly G R β K (V e * (W e)⁻¹) := by
          congr 1
          refine Finset.prod_congr rfl fun e _ ↦ ?_
          exact (wPoly_mul_inv_eq_sum G R hβ (V e) (W e)).symm

/-- Pointwise bound `halfSpat3D G R β K V ≤ exp(P_S * β * (2d + 1) / 2)`. -/
lemma halfSpat3D_le_exp (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (V : Link3D M → G) :
    halfSpat3D G R β K V ≤
      Real.exp ((Fintype.card (Plaquette3D M) : ℝ) * (β * (2 * (d : ℝ) + 1)) / 2) := by
  have hspat : spatWeight3D G R β K V ≤
      Real.exp ((Fintype.card (Plaquette3D M) : ℝ) * (β * (2 * (d : ℝ) + 1))) := by
    calc spatWeight3D G R β K V
        ≤ ∏ _p : Plaquette3D M, Real.exp (β * (2 * (d : ℝ) + 1)) :=
          prod_le_prod_real Finset.univ
            (fun p ↦ wPoly G R β K (plaquetteHolonomy3D V p))
            (fun _ ↦ Real.exp (β * (2 * (d : ℝ) + 1)))
            (fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
            (fun p _ ↦ (wPoly_bounds G R hβ K _).2)
      _ = (Real.exp (β * (2 * (d : ℝ) + 1))) ^ Fintype.card (Plaquette3D M) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = Real.exp ((Fintype.card (Plaquette3D M) : ℝ) * (β * (2 * (d : ℝ) + 1))) := by
          rw [← Real.exp_nat_mul]
  unfold halfSpat3D
  have hsq : Real.exp ((Fintype.card (Plaquette3D M) : ℝ) * (β * (2 * (d : ℝ) + 1))) =
      (Real.exp ((Fintype.card (Plaquette3D M) : ℝ) * (β * (2 * (d : ℝ) + 1)) / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsq] at hspat
  exact (Real.sqrt_le_iff).mpr ⟨(Real.exp_pos _).le, hspat⟩

/-- **Finite-Rank `gramSlice` Schur Eigenvalue Bound (`gramSlice_eigenvalues_le_schur`):**
    Every eigenvalue of `gramSlice G M R β` (`β ≥ 0`) is bounded above by the Schur slice row-sum
    `exp(β(d+1)(P_S + E_S) + β d P_S) * (∫_G exp(β charPlaq G R g) dg)^{E_S}`. -/
theorem gramSlice_eigenvalues_le_schur (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)]
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (i : SliceMode M d K) :
    (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
      Real.exp (β * ((d : ℝ) + 1) *
          ((Fintype.card (Plaquette3D M) : ℝ) + (Fintype.card (Link3D M) : ℝ)) +
        β * (d : ℝ) * (Fintype.card (Plaquette3D M) : ℝ)) *
      (∫ g : G, Real.exp (β * charPlaq G R g) ∂(probHaar G)) ^ Fintype.card (Link3D M) := by
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  set lam := hT.eigenvalues i
  set P_S : ℝ := (Fintype.card (Plaquette3D M) : ℝ)
  set E_S : ℕ := Fintype.card (Link3D M)
  set I1 : ℝ := ∫ g : G, Real.exp (β * charPlaq G R g) ∂(probHaar G)
  set B : ℝ := Real.exp (β * ((d : ℝ) + 1) * (P_S + (E_S : ℝ)) + β * (d : ℝ) * P_S) * I1 ^ E_S
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun g ↦ (Real.exp_pos _).le
  have hB_nn : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (pow_nonneg hI1_nn E_S)
  have hlam_nn : 0 ≤ lam := gramSlice_eigenvalues_nonneg G M R β i
  rcases eq_or_lt_of_le hlam_nn with hzero | hlam_pos
  · linarith
  · set U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := hT.eigenvectorUnitary.1
    have hspec : T = U * diagonal hT.eigenvalues * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
        hT.spectral_theorem
    have hUU1 : Uᴴ * U = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
    have hdiag : Uᴴ * T * U = diagonal hT.eigenvalues := by
      calc Uᴴ * T * U = Uᴴ * (U * diagonal hT.eigenvalues * Uᴴ) * U := by rw [hspec]
        _ = (Uᴴ * U) * diagonal hT.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal hT.eigenvalues := by rw [hUU1, Matrix.one_mul, Matrix.mul_one]
    have hTU : T * U = U * diagonal hT.eigenvalues := by
      have hUU2 : U * Uᴴ = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).2
      calc T * U = (U * diagonal hT.eigenvalues * Uᴴ) * U := by rw [hspec]
        _ = U * diagonal hT.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = U * diagonal hT.eigenvalues := by rw [hUU1, Matrix.mul_one]
    set v : SliceMode M d K → ℝ := fun Γ ↦ U Γ i
    have hv_norm : ∑ Γ : SliceMode M d K, (v Γ) ^ 2 = 1 := by
      have h1 := congrFun (congrFun hUU1 i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.one_apply_eq] at h1
      simpa [v, sq] using h1
    have hTv : ∀ Γ : SliceMode M d K, (∑ Δ : SliceMode M d K, T Γ Δ * v Δ) = lam * v Γ := by
      intro Γ
      have h1 := congrFun (congrFun hTU Γ) i
      simp only [Matrix.mul_apply] at h1
      have hrhs : (∑ x : SliceMode M d K, U Γ x * diagonal hT.eigenvalues x i) = lam * v Γ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Matrix.diagonal_apply_eq,
          Finset.sum_eq_zero (fun x hx ↦ by
            rw [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hx), mul_zero]),
          add_zero, mul_comm]
      exact h1.trans hrhs
    set ψ : (Link3D M → G) → ℝ := fun V ↦ ∑ Γ : SliceMode M d K, v Γ * avgSliceFeat G R β Γ V
    have hψ_cont : Continuous ψ :=
      continuous_finsetSum _ fun Γ _ ↦ continuous_const.mul (continuous_avgSliceFeat G R β Γ)
    have hψ_sq_int : (∫ V : Link3D M → G, (ψ V) ^ 2 ∂(sliceHaar3D G M)) = lam := by
      have hii : lam = (Uᴴ * T * U) i i := by rw [hdiag, diagonal_apply_eq]
      rw [hii]
      have hexp : (Uᴴ * T * U) i i =
          ∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K, v Γ * T Γ Δ * v Δ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul, v]
        rw [Finset.sum_comm]
      rw [hexp]
      have hint_fn : ∀ Γ Δ : SliceMode M d K,
          Integrable (fun V : Link3D M → G ↦
            v Γ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * v Δ)
            (sliceHaar3D G M) := fun Γ Δ ↦
        ((continuous_const.mul ((continuous_avgSliceFeat G R β Γ).mul
          (continuous_avgSliceFeat G R β Δ))).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hstep1 : ∀ Γ : SliceMode M d K,
          (∑ Δ : SliceMode M d K, v Γ * T Γ Δ * v Δ) =
          ∫ V : Link3D M → G,
            (∑ Δ : SliceMode M d K,
              v Γ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * v Δ)
            ∂(sliceHaar3D G M) := by
        intro Γ
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ)]
        refine Finset.sum_congr rfl fun Δ _ ↦ ?_
        dsimp only [T, gramSlice]
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
      simp_rw [hstep1]
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      dsimp only [ψ]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Δ _ ↦ by ring
    have hlam_v : ∀ Γ : SliceMode M d K,
        lam * v Γ = ∫ V : Link3D M → G, rawSliceFeat G R β Γ V * ψ V ∂(sliceHaar3D G M) := by
      intro Γ
      rw [← hTv Γ]
      dsimp only [T]
      simp_rw [← integral_raw_mul_avg_eq_gramSlice G M R β]
      have hint_d : ∀ Δ : SliceMode M d K,
          Integrable (fun V : Link3D M → G ↦
            rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * v Δ) (sliceHaar3D G M) := fun Δ ↦
        (((continuous_rawSliceFeat G R β Γ).mul
          (continuous_avgSliceFeat G R β Δ)).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpull : (∑ Δ : SliceMode M d K,
          (∫ V : Link3D M → G, rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M)) * v Δ) =
          ∫ V : Link3D M → G,
            (∑ Δ : SliceMode M d K, rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * v Δ)
            ∂(sliceHaar3D G M) := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_d Δ)]
        refine Finset.sum_congr rfl fun Δ _ ↦ (MeasureTheory.integral_mul_const _ _).symm
      rw [hpull]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      dsimp only [ψ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Δ _ ↦ by ring
    set Kraw : (Link3D M → G) → (Link3D M → G) → ℝ :=
      fun V W ↦ ∑ Γ : SliceMode M d K, rawSliceFeat G R β Γ V * rawSliceFeat G R β Γ W
    have hKraw_symm : ∀ V W, Kraw V W = Kraw W V := fun V W ↦
      Finset.sum_congr rfl fun Γ _ ↦ mul_comm _ _
    have hKraw_nn : ∀ V W, 0 ≤ Kraw V W := fun V W ↦ by
      dsimp only [Kraw]
      rw [sum_rawSliceFeat_mul_eq G M R hβ V W]
      refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
      exact Finset.prod_nonneg fun e _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1
    have hKraw_cont : Continuous (fun p : (Link3D M → G) × (Link3D M → G) ↦ Kraw p.1 p.2) :=
      continuous_finsetSum _ fun Γ _ ↦
        ((continuous_rawSliceFeat G R β Γ).comp continuous_fst).mul
          ((continuous_rawSliceFeat G R β Γ).comp continuous_snd)
    have hKraw_row : ∀ V : Link3D M → G,
        (∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M)) ≤ B := by
      intro V
      have hpt : ∀ W : Link3D M → G,
          Kraw V W ≤ Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) *
            ∏ e : Link3D M, Real.exp (β * shiftedChar G R (V e * (W e)⁻¹)) := by
        intro W
        dsimp only [Kraw]
        rw [sum_rawSliceFeat_mul_eq G M R hβ V W]
        have hhV := halfSpat3D_le_exp G M (K := K) R hβ V
        have hhW := halfSpat3D_le_exp G M (K := K) R hβ W
        have hhVW : halfSpat3D G R β K V * halfSpat3D G R β K W ≤
            Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) := by
          calc halfSpat3D G R β K V * halfSpat3D G R β K W
              ≤ Real.exp (P_S * (β * (2 * (d : ℝ) + 1)) / 2) *
                  Real.exp (P_S * (β * (2 * (d : ℝ) + 1)) / 2) :=
                mul_le_mul hhV hhW (Real.sqrt_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) := by
                rw [← Real.exp_add]; congr 1; ring
        have hw_le : (∏ e : Link3D M, wPoly G R β K (V e * (W e)⁻¹)) ≤
            ∏ e : Link3D M, Real.exp (β * shiftedChar G R (V e * (W e)⁻¹)) :=
          prod_le_prod_real Finset.univ
            (fun e ↦ wPoly G R β K (V e * (W e)⁻¹))
            (fun e ↦ Real.exp (β * shiftedChar G R (V e * (W e)⁻¹)))
            (fun e _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
            (fun e _ ↦ Real.sum_le_exp_of_nonneg
              (mul_nonneg hβ (by linarith [(shiftedChar_bounds G R (V e * (W e)⁻¹)).1])) (K + 1))
        exact mul_le_mul hhVW hw_le
          (Finset.prod_nonneg fun e _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
          (Real.exp_pos _).le
      have hint_lhs : Integrable (fun W ↦ Kraw V W) (sliceHaar3D G M) :=
        (hKraw_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcont_rhs : Continuous (fun W : Link3D M → G ↦
          Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) *
            ∏ e : Link3D M, Real.exp (β * shiftedChar G R (V e * (W e)⁻¹))) :=
        continuous_const.mul (continuous_finsetProd _ fun e _ ↦
          Real.continuous_exp.comp (continuous_const.mul
            ((continuous_const.add (continuous_charPlaq G R)).comp
              (continuous_const.mul (continuous_apply e).inv))))
      have hint_rhs : Integrable (fun W : Link3D M → G ↦
          Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) *
            ∏ e : Link3D M, Real.exp (β * shiftedChar G R (V e * (W e)⁻¹))) (sliceHaar3D G M) :=
        hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc (∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M))
          ≤ ∫ W : Link3D M → G,
              (Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) *
                ∏ e : Link3D M, Real.exp (β * shiftedChar G R (V e * (W e)⁻¹)))
              ∂(sliceHaar3D G M) := integral_mono hint_lhs hint_rhs hpt
        _ = Real.exp (P_S * (β * (2 * (d : ℝ) + 1))) *
              ∏ e : Link3D M, ∫ w : G, Real.exp (β * shiftedChar G R (V e * w⁻¹)) ∂(probHaar G) := by
              rw [MeasureTheory.integral_const_mul]
              congr 1
              dsimp only [sliceHaar3D]
              exact integral_fintype_pi_prod (probHaar G)
                (fun e w ↦ Real.exp (β * shiftedChar G R (V e * w⁻¹)))
                (fun e ↦ Real.continuous_exp.comp (continuous_const.mul
                  ((continuous_const.add (continuous_charPlaq G R)).comp
                    (continuous_const.mul continuous_inv))))
        _ = B := by
              have hfac : ∀ e : Link3D M,
                  (∫ w : G, Real.exp (β * shiftedChar G R (V e * w⁻¹)) ∂(probHaar G)) =
                    Real.exp (β * ((d : ℝ) + 1)) * I1 := by
                intro e
                have hsplit : ∀ w : G, Real.exp (β * shiftedChar G R (V e * w⁻¹)) =
                    Real.exp (β * ((d : ℝ) + 1)) * Real.exp (β * charPlaq G R (V e * w⁻¹)) := by
                  intro w
                  unfold shiftedChar
                  rw [← Real.exp_add]
                  congr 1
                  ring
                simp_rw [hsplit, MeasureTheory.integral_const_mul,
                  integral_exp_charPlaq_mul_inv G R β (V e)]
                rfl
              simp_rw [hfac, Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
              dsimp only [B, E_S]
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              ring
    have hlam_sq_eq : lam ^ 2 =
        ∫ p : (Link3D M → G) × (Link3D M → G),
          Kraw p.1 p.2 * (ψ p.1 * ψ p.2)
          ∂((sliceHaar3D G M).prod (sliceHaar3D G M)) := by
      have h1 : lam ^ 2 = ∑ Γ : SliceMode M d K, (lam * v Γ) ^ 2 := by
        calc lam ^ 2 = lam ^ 2 * ∑ Γ : SliceMode M d K, (v Γ) ^ 2 := by rw [hv_norm, mul_one]
          _ = ∑ Γ : SliceMode M d K, (lam * v Γ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun Γ _ ↦ by ring
      rw [h1]
      have hterm : ∀ Γ : SliceMode M d K,
          (lam * v Γ) ^ 2 =
            ∫ p : (Link3D M → G) × (Link3D M → G),
              (rawSliceFeat G R β Γ p.1 * rawSliceFeat G R β Γ p.2) * (ψ p.1 * ψ p.2)
              ∂((sliceHaar3D G M).prod (sliceHaar3D G M)) := by
        intro Γ
        rw [hlam_v Γ, sq]
        have hf : Continuous (fun V : Link3D M → G ↦ rawSliceFeat G R β Γ V * ψ V) :=
          (continuous_rawSliceFeat G R β Γ).mul hψ_cont
        have hprod := (MeasureTheory.integral_prod_mul
          (μ := sliceHaar3D G M) (ν := sliceHaar3D G M)
          (fun V ↦ rawSliceFeat G R β Γ V * ψ V)
          (fun W ↦ rawSliceFeat G R β Γ W * ψ W)).symm
        rw [hprod]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
      simp_rw [hterm]
      have hint_p : ∀ Γ : SliceMode M d K,
          Integrable (fun p : (Link3D M → G) × (Link3D M → G) ↦
            (rawSliceFeat G R β Γ p.1 * rawSliceFeat G R β Γ p.2) * (ψ p.1 * ψ p.2))
            ((sliceHaar3D G M).prod (sliceHaar3D G M)) := fun Γ ↦
        ((((continuous_rawSliceFeat G R β Γ).comp continuous_fst).mul
          ((continuous_rawSliceFeat G R β Γ).comp continuous_snd)).mul
          ((hψ_cont.comp continuous_fst).mul (hψ_cont.comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_p Γ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Kraw]
      exact (Finset.sum_mul Finset.univ
        (fun Γ ↦ rawSliceFeat G R β Γ p.1 * rawSliceFeat G R β Γ p.2) (ψ p.1 * ψ p.2)).symm
    have hprod_le : lam ^ 2 ≤ B * lam := by
      rw [hlam_sq_eq]
      have hpt_amgm : ∀ p : (Link3D M → G) × (Link3D M → G),
          Kraw p.1 p.2 * (ψ p.1 * ψ p.2) ≤
            (1 / 2 : ℝ) * (Kraw p.1 p.2 * (ψ p.1) ^ 2 + Kraw p.2 p.1 * (ψ p.2) ^ 2) := by
        intro p
        rw [← hKraw_symm p.1 p.2]
        have hsq : 0 ≤ (ψ p.1 - ψ p.2) ^ 2 := sq_nonneg _
        nlinarith [hKraw_nn p.1 p.2]
      have hint1 : Integrable (fun p : (Link3D M → G) × (Link3D M → G) ↦
          Kraw p.1 p.2 * (ψ p.1 * ψ p.2)) ((sliceHaar3D G M).prod (sliceHaar3D G M)) :=
        (hKraw_cont.mul ((hψ_cont.comp continuous_fst).mul
          (hψ_cont.comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcA : Continuous (fun p : (Link3D M → G) × (Link3D M → G) ↦
          Kraw p.1 p.2 * (ψ p.1) ^ 2) :=
        hKraw_cont.mul ((hψ_cont.comp continuous_fst).pow 2)
      have hcB : Continuous (fun p : (Link3D M → G) × (Link3D M → G) ↦
          Kraw p.2 p.1 * (ψ p.2) ^ 2) :=
        (hKraw_cont.comp (continuous_snd.prodMk continuous_fst)).mul
          ((hψ_cont.comp continuous_snd).pow 2)
      have hintA : Integrable (fun p : (Link3D M → G) × (Link3D M → G) ↦
          Kraw p.1 p.2 * (ψ p.1) ^ 2) ((sliceHaar3D G M).prod (sliceHaar3D G M)) :=
        hcA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintB : Integrable (fun p : (Link3D M → G) × (Link3D M → G) ↦
          Kraw p.2 p.1 * (ψ p.2) ^ 2) ((sliceHaar3D G M).prod (sliceHaar3D G M)) :=
        hcB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hstep := integral_mono hint1 ((hintA.add hintB).const_mul (1 / 2 : ℝ)) hpt_amgm
      rw [MeasureTheory.integral_const_mul] at hstep
      simp only [Pi.add_apply] at hstep
      rw [MeasureTheory.integral_add hintA hintB] at hstep
      have hsym_eq : (∫ p : (Link3D M → G) × (Link3D M → G),
            Kraw p.2 p.1 * (ψ p.2) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M))) =
          ∫ p : (Link3D M → G) × (Link3D M → G),
            Kraw p.1 p.2 * (ψ p.1) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M)) := by
        rw [MeasureTheory.integral_prod_symm _ hintB, MeasureTheory.integral_prod _ hintA]
      have hhalf_eq : (1 / 2 : ℝ) *
          ((∫ p, Kraw p.1 p.2 * (ψ p.1) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M))) +
           (∫ p, Kraw p.2 p.1 * (ψ p.2) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M)))) =
          ∫ V : Link3D M → G, (ψ V) ^ 2 * (∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M))
            ∂(sliceHaar3D G M) := by
        rw [hsym_eq]
        have hring : (1 / 2 : ℝ) *
            ((∫ p, Kraw p.1 p.2 * (ψ p.1) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M))) +
             (∫ p, Kraw p.1 p.2 * (ψ p.1) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M)))) =
            ∫ p, Kraw p.1 p.2 * (ψ p.1) ^ 2 ∂((sliceHaar3D G M).prod (sliceHaar3D G M)) := by ring
        rw [hring, MeasureTheory.integral_prod _ hintA]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        dsimp only
        have hmul : (fun W : Link3D M → G ↦ Kraw V W * (ψ V) ^ 2) =
            fun W ↦ (ψ V) ^ 2 * Kraw V W := by ext W; ring
        rw [hmul, MeasureTheory.integral_const_mul]
      rw [hhalf_eq] at hstep
      have hV_int : Integrable (fun V : Link3D M → G ↦
          (ψ V) ^ 2 * (∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M))) (sliceHaar3D G M) := by
        have hrc : Continuous (fun V : Link3D M → G ↦
            ∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M)) :=
          continuous_integral_compact (sliceHaar3D G M) Kraw hKraw_cont
        exact ((hψ_cont.pow 2).mul hrc).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hV_rhs : Integrable (fun V : Link3D M → G ↦ (ψ V) ^ 2 * B) (sliceHaar3D G M) :=
        ((hψ_cont.pow 2).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hB_bound : (∫ V : Link3D M → G,
          (ψ V) ^ 2 * (∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M)) ∂(sliceHaar3D G M)) ≤
          B * lam := by
        calc (∫ V : Link3D M → G,
              (ψ V) ^ 2 * (∫ W : Link3D M → G, Kraw V W ∂(sliceHaar3D G M)) ∂(sliceHaar3D G M))
            ≤ ∫ V : Link3D M → G, (ψ V) ^ 2 * B ∂(sliceHaar3D G M) :=
              integral_mono hV_int hV_rhs fun V ↦
                mul_le_mul_of_nonneg_left (hKraw_row V) (sq_nonneg _)
          _ = B * lam := by
              rw [MeasureTheory.integral_mul_const, hψ_sq_int, mul_comm]
      exact le_trans hstep hB_bound
    nlinarith

/-- Cardinality of `Plaquette4D (cons4 L M)` splits into `L * (P_S + E_S)`. -/
lemma card_plaquette4D_cons4 (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    Fintype.card (Plaquette4D (cons4 L M)) =
      L * (Fintype.card (Plaquette3D M) + Fintype.card (Link3D M)) := by
  have h4 : Fintype.card (Plaquette4D (cons4 L M)) =
      (L * (M 0 * (M 1 * M 2))) * 6 := by
    rw [card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ, Fin.prod_univ_zero, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  have hP3 : Fintype.card (Plaquette3D M) = (M 0 * (M 1 * M 2)) * 3 := by
    rw [Fintype.card_prod, Fintype.card_pi]
    have hc3 : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
    rw [hc3]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ZMod.card,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hE3 : Fintype.card (Link3D M) = (M 0 * (M 1 * M 2)) * 3 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ZMod.card,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [h4, hP3, hE3]
  ring

/-- **Infinite-Rank `K → ∞` Hot Swap-Defect Bound (`wilsonPartition4D_div_schur_le_exp_swapDefect4D`):**
    Passing `K → ∞` cancels `exp(48 L⁴ β (d + 1))` identically and bounds `exp(swapDefect4D)` below
    by `wilsonPartition4D(boxHalf4D L)` divided by the `24 L⁴` single-link Schur product. -/
theorem wilsonPartition4D_div_schur_le_exp_swapDefect4D {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    wilsonPartition4D G (charPlaq G R) β (boxHalf4D L) /
      (Real.exp (24 * (d : ℝ) * (L : ℝ) ^ 4 * β) *
        (∫ g : G, Real.exp (β * charPlaq G R g) ∂(probHaar G)) ^ (24 * L ^ 4)) ≤
      Real.exp (swapDefect4D G (charPlaq G R) β L) := by
  classical
  letI : NeZero L := ⟨hL.ne'⟩
  letI : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
  let M : Fin 3 → ℕ := ![2 * L, 2 * L, 2 * L]
  haveI : ∀ a : Fin 3, NeZero (M a) := fun a ↦ by
    fin_cases a <;> exact inferInstanceAs (NeZero (2 * L))
  set P_S : ℕ := Fintype.card (Plaquette3D M)
  set E_S : ℕ := Fintype.card (Link3D M)
  have hPS : P_S = 24 * L ^ 3 := by
    dsimp only [P_S, M]
    rw [Fintype.card_prod, Fintype.card_pi]
    have hc3 : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
    rw [hc3]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ZMod.card,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  have hES : E_S = 24 * L ^ 3 := by
    dsimp only [E_S, M]
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ZMod.card,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  set I1 : ℝ := ∫ g : G, Real.exp (β * charPlaq G R g) ∂(probHaar G)
  have hI1_pos : 0 < I1 := by
    obtain ⟨g₀, _, hg₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))).continuousOn
    have hcont : Continuous (fun g : G ↦ Real.exp (β * charPlaq G R g)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))
    have hint : Integrable (fun g : G ↦ Real.exp (β * charPlaq G R g)) (probHaar G) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono (integrable_const (Real.exp (β * charPlaq G R g₀))) hint
      (fun g ↦ hg₀ (Set.mem_univ g))
    simp only [MeasureTheory.integral_const, measureReal_def, probHaar_univ,
      ENNReal.toReal_one, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  set B_slice : ℝ := Real.exp (β * ((d : ℝ) + 1) * ((P_S : ℝ) + (E_S : ℝ)) +
      β * (d : ℝ) * (P_S : ℝ)) * I1 ^ E_S
  have hpoly_ineq : ∀ K : ℕ,
      polyPartition4D G R β K (cons4 L M) ≤
        B_slice ^ L * Real.exp (polyAxis0Defect G R β K L M) := by
    intro K
    set T := gramSlice G M R β (K := K)
    set hT := gramSlice_isHermitian G M R β (K := K)
    have htr1 : 1 ≤ (T ^ 1).trace := by
      have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
      rwa [polyPartition4D_eq_trace_pow G R hβ 0 M] at h1
    rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT 1] at htr1
    simp only [pow_one] at htr1
    have hne_univ : (Finset.univ : Finset (SliceMode M d K)).Nonempty :=
      ⟨fun _ ↦ default, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hT.eigenvalues hne_univ
    set lam0 := hT.eigenvalues i₀
    have hlam0_pos : 0 < lam0 := by
      by_contra hle
      push Not at hle
      have hsum_le : ∑ i : SliceMode M d K, hT.eigenvalues i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ le_trans (hi₀_max i (Finset.mem_univ i)) hle
      linarith
    set S_rest := (Finset.univ : Finset (SliceMode M d K)).erase i₀
    set q : SliceMode M d K → ℝ := fun i ↦ hT.eigenvalues i / lam0
    have hq0 : ∀ i ∈ S_rest, 0 ≤ q i := fun i _ ↦
      div_nonneg (gramSlice_eigenvalues_nonneg G M R β i) hlam0_pos.le
    have hq1 : ∀ i ∈ S_rest, q i ≤ 1 := fun i _ ↦
      (div_le_one hlam0_pos).mpr (hi₀_max i (Finset.mem_univ i))
    set rn : ℕ → ℝ := fun n ↦ ∑ i ∈ S_rest, (q i) ^ n
    have hrn_nn : ∀ n : ℕ, 0 ≤ rn n := fun n ↦
      Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi) n
    have htrace_decomp : ∀ n : ℕ, (hn : 0 < n) →
        letI : NeZero n := ⟨hn.ne'⟩
        polyPartition4D G R β K (cons4 n M) = lam0 ^ n * (1 + rn n) := by
      intro n hn
      letI : NeZero n := ⟨hn.ne'⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [polyPartition4D_eq_trace_pow G R hβ m M,
        Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT (m + 1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      dsimp only [rn, S_rest]
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [q]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hlam0_pos.ne')]
    let h1 : SwapDefectSpine.H1Data :=
      { r_t := rn L
        r_2t := rn (2 * L)
        r_4t := rn (2 * (2 * L))
        hr_t := hrn_nn L
        hr_2t := hrn_nn (2 * L)
        hr_4t := hrn_nn (2 * (2 * L))
        hle_mono := by
          dsimp only [rn]
          have hpow : ∀ i ∈ S_rest, (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := fun i _ ↦ by ring
          simp_rw [Finset.sum_congr rfl hpow]
          exact SwapDefectSpine.sum_sq_le_sum_of_le_one S_rest (fun i ↦ (q i) ^ L)
            (fun i hi ↦ pow_nonneg (hq0 i hi) L)
            (fun i hi ↦ pow_le_one₀ (hq0 i hi) (hq1 i hi))
        hle_sq := by
          dsimp only [rn]
          have hpow : ∀ i ∈ S_rest, (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := fun i _ ↦ by ring
          simp_rw [Finset.sum_congr rfl hpow]
          exact SwapDefectSpine.sum_sq_le_sq_sum S_rest (fun i ↦ (q i) ^ L)
            (fun i hi ↦ pow_nonneg (hq0 i hi) L) }
    have hdef1 : polyAxis0Defect G R β K L M = SwapDefectSpine.swapDefect h1.r_t h1.r_2t := by
      unfold polyAxis0Defect
      rw [htrace_decomp L hL, htrace_decomp (2 * L) (Nat.mul_pos two_pos hL)]
      exact SwapDefectSpine.swapDefect_vacuum_cancel lam0 hlam0_pos L (rn L) (rn (2 * L))
        (hrn_nn L) (hrn_nn (2 * L))
    have hA := (SwapDefectSpine.theorem_A h1).2.1
    rw [← hdef1] at hA
    have hlam0_le : lam0 ≤ B_slice := gramSlice_eigenvalues_le_schur G M R hβ i₀
    have hpow_le : lam0 ^ L ≤ B_slice ^ L := pow_le_pow_left₀ hlam0_pos.le hlam0_le L
    rw [htrace_decomp L hL]
    exact mul_le_mul hpow_le hA (by linarith [hrn_nn L]) (pow_nonneg (le_trans hlam0_pos.le hlam0_le) L)
  have ht_lhs := tendsto_polyPartition4D G R hβ (cons4 L M)
  have ht_rhs := (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_polyAxis0Defect G R hβ L M)).const_mul (B_slice ^ L)
  have hlim_le := le_of_tendsto_of_tendsto ht_lhs ht_rhs (Filter.Eventually.of_forall hpoly_ineq)
  have hBpow : B_slice ^ L =
      Real.exp ((Fintype.card (Plaquette4D (cons4 L M)) : ℝ) * (β * ((d : ℝ) + 1))) *
        (Real.exp (24 * (d : ℝ) * (L : ℝ) ^ 4 * β) * I1 ^ (24 * L ^ 4)) := by
    dsimp only [P_S, E_S] at hPS hES
    dsimp only [B_slice, P_S, E_S]
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, card_plaquette4D_cons4 L M, hPS, hES]
    have hexp_M : 24 * L ^ 3 * L = 24 * L ^ 4 := by ring
    rw [hexp_M, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [hBpow, mul_assoc] at hlim_le
  have hpos_pref : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 L M)) : ℝ) * (β * ((d : ℝ) + 1))) :=
    Real.exp_pos _
  have hcancel_pref : wilsonPartition4D G (charPlaq G R) β (cons4 L M) ≤
      (Real.exp (24 * (d : ℝ) * (L : ℝ) ^ 4 * β) * I1 ^ (24 * L ^ 4)) *
        Real.exp (exactAxis0Defect G R β L M) :=
    le_of_mul_le_mul_left hlim_le hpos_pref
  have hcons_half : cons4 L M = boxHalf4D L := by
    ext μ; fin_cases μ <;> rfl
  have hcons_full : cons4 (2 * L) M = boxFull4D L := by
    ext μ; fin_cases μ <;> rfl
  have hexact_eq : exactAxis0Defect G R β L M = swapDefect4D G (charPlaq G R) β L := by
    unfold exactAxis0Defect swapDefect4D
    simp only [hL, ↓reduceDIte, max_eq_left hβ]
    rw [wilsonPartition4D_congr_sides G hcons_half, wilsonPartition4D_congr_sides G hcons_full]
  rw [wilsonPartition4D_congr_sides G hcons_half, hexact_eq] at hcancel_pref
  have hden_pos : 0 < Real.exp (24 * (d : ℝ) * (L : ℝ) ^ 4 * β) * I1 ^ (24 * L ^ 4) :=
    mul_pos (Real.exp_pos _) (pow_pos hI1_pos _)
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

end SchurTransferBound

/-! ## Section 3. `SU(2)` Boltzmann-Haar `β^{-3/2}` Bound & `Theorem HOT-D0` (`Pillar I-C`) -/

section SU2HotAsymptotic

/-- Transport `PeterWeylSU2.su2_probHaar_class_integral_eq_weyl` across the canonical group
    homeomorphism onto `LatticeGaugeModel4D.SU2Group` via Haar uniqueness. -/
lemma su2_probHaar_charPlaq_eq_weyl (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ g : SU2Group, f (charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group)) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * Real.sin θ ^ 2 := by
  let e : Aperanton.PeterWeylSU2.SU2Group ≃* SU2Group :=
    { toFun := fun g ↦ ⟨g.1, g.2⟩
      invFun := fun h ↦ ⟨h.1, h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have he_cont : Continuous e := Continuous.subtype_mk continuous_subtype_val _
  have he_inv_cont : Continuous e.symm := Continuous.subtype_mk continuous_subtype_val _
  let homeo : Aperanton.PeterWeylSU2.SU2Group ≃ₜ SU2Group :=
    { toEquiv := e.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := he_inv_cont }
  let μ_map : Measure SU2Group := Measure.map homeo (probHaar Aperanton.PeterWeylSU2.SU2Group)
  haveI : IsProbabilityMeasure μ_map :=
    ⟨by rw [Measure.map_apply homeo.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  haveI : Measure.IsMulLeftInvariant μ_map := by
    refine ⟨fun a ↦ ?_⟩
    dsimp only [μ_map]
    rw [Measure.map_map (measurable_const_mul a) homeo.measurable]
    have hcomp : ((fun x : SU2Group ↦ a * x) ∘ homeo) =
        (homeo ∘ fun y : Aperanton.PeterWeylSU2.SU2Group ↦ e.symm a * y) := by
      funext y
      exact Subtype.ext rfl
    rw [hcomp, ← Measure.map_map homeo.measurable (measurable_const_mul (e.symm a)),
      Aperanton.probHaar_mul_left Aperanton.PeterWeylSU2.SU2Group (e.symm a)]
  have hμ_eq : μ_map = probHaar SU2Group :=
    Aperanton.eq_probHaar_of_isMulLeftInvariant_prob SU2Group μ_map
  have htr : ∀ g : Aperanton.PeterWeylSU2.SU2Group,
      charPlaq SU2Group su2FundRep (homeo g) = (Aperanton.PeterWeylSU2.su2Mat g).trace.re :=
    fun _ ↦ rfl
  rw [← hμ_eq]
  dsimp only [μ_map]
  have hmeas_f : AEStronglyMeasurable (fun g : SU2Group ↦ f (charPlaq SU2Group su2FundRep g))
      (Measure.map homeo (probHaar Aperanton.PeterWeylSU2.SU2Group)) :=
    (hf.comp (continuous_charPlaq SU2Group su2FundRep)).aestronglyMeasurable
  rw [MeasureTheory.integral_map homeo.continuous.aemeasurable hmeas_f]
  simp_rw [htr]
  have hC := Aperanton.PeterWeylSU2.su2_probHaar_class_integral_eq_weyl
    (fun x : ℝ ↦ ((f x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hf)
  have hre := congrArg Complex.re hC
  have hlhs : (∫ g : Aperanton.PeterWeylSU2.SU2Group,
      ((f (Aperanton.PeterWeylSU2.su2Mat g).trace.re : ℝ) : ℂ)
      ∂(probHaar Aperanton.PeterWeylSU2.SU2Group)).re =
      ∫ g : Aperanton.PeterWeylSU2.SU2Group,
        f (Aperanton.PeterWeylSU2.su2Mat g).trace.re
        ∂(probHaar Aperanton.PeterWeylSU2.SU2Group) := by
    have hintC : Integrable (fun g : Aperanton.PeterWeylSU2.SU2Group ↦
        ((f (Aperanton.PeterWeylSU2.su2Mat g).trace.re : ℝ) : ℂ))
        (probHaar Aperanton.PeterWeylSU2.SU2Group) := by
      have hc : Continuous (fun g : Aperanton.PeterWeylSU2.SU2Group ↦
          (Aperanton.PeterWeylSU2.su2Mat g).trace.re) := by
        have h1 : Continuous Aperanton.PeterWeylSU2.su2Mat :=
          continuous_subtype_val.comp continuous_subtype_val
        exact Complex.continuous_re.comp h1.matrix_trace
      exact (Complex.continuous_ofReal.comp (hf.comp hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa using (Complex.reCLM.integral_comp_comm hintC).symm
  have hrhs : (((2 / Real.pi : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi,
        ((f (2 * Real.cos θ) : ℝ) : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).re =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hcast : (fun θ : ℝ ↦ ((f (2 * Real.cos θ) : ℝ) : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ((f (2 * Real.cos θ) * Real.sin θ ^ 2 : ℝ) : ℂ) := by
      ext θ; push_cast; rfl
    rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

/-- Elementary quartic Taylor lower bound `1 - t² / 2 + t⁴ / 24 ≥ cos t` and `sin t ≤ t` on `t ≥ 0`. -/
lemma cos_quartic_upper_and_sin_le {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t ∧ Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h1_mono : MonotoneOn (fun x : ℝ ↦ x - Real.sin x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_sin).continuousOn
      (differentiable_id.sub Real.differentiable_sin).differentiableOn ?_
    intro x _
    have hd : HasDerivAt (fun y : ℝ ↦ y - Real.sin y) (1 - Real.cos x) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    rw [hd.deriv]
    linarith [Real.cos_le_one x]
  have hsin : Real.sin t ≤ t := by
    have h := h1_mono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [sub_zero, Real.sin_zero] at h
    linarith
  have h2_mono : MonotoneOn (fun x : ℝ ↦ Real.cos x - 1 + x ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_cos.sub continuous_const).add
        ((continuous_id.pow 2).div_const 2)).continuousOn
      ((Real.differentiable_cos.sub (differentiable_const 1)).add
        ((differentiable_id.pow 2).div_const 2)).differentiableOn ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hxs := h1_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [sub_zero, Real.sin_zero] at hxs
    have hd : HasDerivAt (fun y : ℝ ↦ Real.cos y - 1 + y ^ 2 / 2) (-Real.sin x + x) x := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos x).sub (hasDerivAt_const x (1 : ℝ))).add hpow).congr_deriv (by ring)
    rw [hd.deriv]
    linarith
  have h3_mono : MonotoneOn (fun x : ℝ ↦ Real.sin x - x + x ^ 3 / 6) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_sin.sub continuous_id).add
        ((continuous_id.pow 3).div_const 6)).continuousOn
      ((Real.differentiable_sin.sub differentiable_id).add
        ((differentiable_id.pow 3).div_const 6)).differentiableOn ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hxc := h2_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [Real.cos_zero, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at hxc
    have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y - y + y ^ 3 / 6)
        (Real.cos x - 1 + x ^ 2 / 2) x := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add hpow
    rw [hd.deriv]
    linarith
  have h4_mono : MonotoneOn (fun x : ℝ ↦ 1 - Real.cos x - x ^ 2 / 2 + x ^ 4 / 24) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_const.sub Real.continuous_cos).sub ((continuous_id.pow 2).div_const 2)).add
        ((continuous_id.pow 4).div_const 24)).continuousOn
      (((differentiable_const 1 |>.sub Real.differentiable_cos).sub
        ((differentiable_id.pow 2).div_const 2)).add
        ((differentiable_id.pow 4).div_const 24)).differentiableOn ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hxs3 := h3_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [Real.sin_zero, sub_self, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at hxs3
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y - y ^ 2 / 2 + y ^ 4 / 24)
        (Real.sin x - x + x ^ 3 / 6) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (x ^ 3 / 6) x :=
        ((hasDerivAt_pow 4 x).div_const 24).congr_deriv (by ring)
      exact ((((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).sub hp2).add hp4).congr_deriv (by ring)
    rw [hd.deriv]
    linarith
  have hcos := h4_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [Real.cos_zero, sub_self, zero_pow two_ne_zero, zero_pow (by decide : 4 ≠ 0),
    zero_div, add_zero] at hcos
  exact ⟨hsin, by linarith⟩

/-- Pure algebraic proof of `π² < 12` from `cos(π/3) = 1/2` and `cos t ≤ 1 - t²/2 + t⁴/24`. -/
lemma pi_sq_lt_twelve : Real.pi ^ 2 < 12 := by
  have ht0 : 0 ≤ Real.pi / 3 := by positivity
  have hcos := (cos_quartic_upper_and_sin_le ht0).2
  rw [Real.cos_pi_div_three] at hcos
  set v : ℝ := (Real.pi / 3) ^ 2
  have hv_ineq : 24 ≤ (6 - v) ^ 2 := by
    have hv2 : (Real.pi / 3) ^ 4 = v ^ 2 := by dsimp [v]; ring
    rw [hv2] at hcos
    nlinarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hv_hi : v < 16 / 9 := by
    dsimp [v]
    nlinarith [Real.pi_pos]
  have hv_lt : v < 4 / 3 := by
    by_contra hge
    push Not at hge
    have hsq_lt : (6 - v) ^ 2 < 24 := by nlinarith
    linarith
  dsimp [v] at hv_lt
  nlinarith

/-- Uniform cosine lower bound `θ² / 12 ≤ 1 - cos θ` across all `θ ∈ [0, π]`. -/
lemma one_sub_cos_ge_sq_div_twelve {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    θ ^ 2 / 12 ≤ 1 - Real.cos θ := by
  by_cases h2 : θ ≤ 2
  · have hcos := (cos_quartic_upper_and_sin_le h0).2
    have hθ2 : θ ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg θ]
  · push Not at h2
    have hpi_half_le : Real.pi / 2 ≤ θ := by linarith [Real.pi_lt_four]
    have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 2) :=
      Real.antitoneOn_cos ( ⟨by positivity, by linarith [Real.pi_pos]⟩ ) ⟨h0, hpi⟩ hpi_half_le
    rw [Real.cos_pi_div_two] at hcos_le
    have hsq_pi : θ ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ h0 hpi 2
    linarith [pi_sq_lt_twelve]

/-- **`SU(2)` Single-Link Boltzmann-Haar `β^{-3/2}` Bound (`su2_single_link_boltzmann_haar_bound`):**
    Coupled directly to `PeterWeylCompletenessSU2.su2_probHaar_class_integral_eq_weyl`, proves for
    every `0 < β` that `∫_SU(2) exp(β charPlaq g) dg ≤ 12 √6 e^{2β} / (β √β) < 30 e^{2β} / (β √β)`. -/
theorem su2_single_link_boltzmann_haar_bound {β : ℝ} (hβ : 0 < β) :
    (∫ g : SU2Group, Real.exp (β * charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group)) ≤
      12 * Real.sqrt 6 * Real.exp (2 * β) / (β * Real.sqrt β) ∧
    12 * Real.sqrt 6 * Real.exp (2 * β) / (β * Real.sqrt β) <
      30 * Real.exp (2 * β) / (β * Real.sqrt β) := by
  have hweyl := su2_probHaar_charPlaq_eq_weyl (fun x ↦ Real.exp (β * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  set a : ℝ := Real.sqrt (β / 6)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = β / 6 := Real.sq_sqrt (by positivity)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Real.exp (β * (2 * Real.cos θ)) * Real.sin θ ^ 2 ≤
        Real.exp (2 * β) * ((1 / a ^ 2) * (2 / (1 + (a * θ) ^ 2))) := by
    intro θ ⟨h0, hpi⟩
    have hcos_bd := one_sub_cos_ge_sq_div_twelve h0 hpi
    have hexp_rw : Real.exp (β * (2 * Real.cos θ)) =
        Real.exp (2 * β) * Real.exp (-(2 * β * (1 - Real.cos θ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(2 * β * (1 - Real.cos θ))) ≤ Real.exp (-(a * θ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have haθ2 : (a * θ) ^ 2 = (β / 6) * θ ^ 2 := by rw [mul_pow, ha_sq]
      rw [haθ2]
      nlinarith
    have hsin_le : Real.sin θ ^ 2 ≤ θ ^ 2 := by
      have hs1 := (cos_quartic_upper_and_sin_le h0).1
      have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
      exact pow_le_pow_left₀ hs0 hs1 2
    have hrat_le : (a * θ) ^ 2 * Real.exp (-(a * θ) ^ 2) ≤ 2 / (1 + (a * θ) ^ 2) := by
      set u : ℝ := (a * θ) ^ 2
      have hu0 : 0 ≤ u := sq_nonneg _
      have htaylor := Real.sum_le_exp_of_nonneg hu0 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one, div_one] at htaylor
      have hpoly : u * (1 + u) ≤ 2 * Real.exp u := by nlinarith
      have hpos1 : 0 < 1 + u := by linarith
      rw [le_div_iff₀ hpos1]
      calc u * Real.exp (-u) * (1 + u)
          = u * (1 + u) * Real.exp (-u) := by ring
        _ ≤ (2 * Real.exp u) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hexp_rw]
    have hθ_eq : θ ^ 2 = (1 / a ^ 2) * (a * θ) ^ 2 := by
      field_simp [ha_pos.ne']
    calc Real.exp (2 * β) * Real.exp (-(2 * β * (1 - Real.cos θ))) * Real.sin θ ^ 2
        ≤ Real.exp (2 * β) * Real.exp (-(a * θ) ^ 2) * θ ^ 2 := by
          have h1 := mul_le_mul hexp_le hsin_le (sq_nonneg _) (Real.exp_pos _).le
          nlinarith [Real.exp_pos (2 * β)]
      _ = Real.exp (2 * β) * ((1 / a ^ 2) * ((a * θ) ^ 2 * Real.exp (-(a * θ) ^ 2))) := by
          rw [hθ_eq]; ring
      _ ≤ Real.exp (2 * β) * ((1 / a ^ 2) * (2 / (1 + (a * θ) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hrat_le (by positivity)
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ Real.exp (β * (2 * Real.cos θ)) * Real.sin θ ^ 2) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul Real.continuous_cos))).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ ↦ Real.exp (2 * β) * ((1 / a ^ 2) * (2 / (1 + (a * θ) ^ 2)))) volume 0 Real.pi := by
    have hden_cont : Continuous (fun θ : ℝ ↦ 1 + (a * θ) ^ 2) := by continuity
    exact (continuous_const.mul (continuous_const.mul (continuous_const.div hden_cont
      fun θ ↦ ne_of_gt (by positivity)))).intervalIntegrable 0 Real.pi
  have hint_le := intervalIntegral.integral_mono_on Real.pi_pos.le hint_lhs hint_rhs hpt
  let F : ℝ → ℝ := fun θ ↦ Real.exp (2 * β) * (2 / a ^ 3) * Real.arctan (a * θ)
  have hF_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.exp (2 * β) * ((1 / a ^ 2) * (2 / (1 + (a * θ) ^ 2)))) θ := by
    intro θ _
    have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a θ :=
      ((hasDerivAt_id θ).const_mul a).congr_deriv (mul_one a)
    have harc : HasDerivAt (fun x : ℝ ↦ Real.arctan (a * x)) ((1 + (a * θ) ^ 2)⁻¹ * a) θ :=
      ((Real.hasDerivAt_arctan (a * θ)).comp θ hlin).congr_deriv (by ring)
    exact (harc.const_mul (Real.exp (2 * β) * (2 / a ^ 3))).congr_deriv
      (by field_simp [ha_pos.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rhs
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F Real.pi ≤ Real.exp (2 * β) * (Real.pi / a ^ 3) := by
    dsimp only [F]
    have harc_le : Real.arctan (a * Real.pi) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hpos_c : 0 ≤ Real.exp (2 * β) * (2 / a ^ 3) := by positivity
    calc Real.exp (2 * β) * (2 / a ^ 3) * Real.arctan (a * Real.pi)
        ≤ Real.exp (2 * β) * (2 / a ^ 3) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left harc_le hpos_c
      _ = Real.exp (2 * β) * (Real.pi / a ^ 3) := by ring
  have hmain_int : (2 / Real.pi) *
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * (2 * Real.cos θ)) * Real.sin θ ^ 2) ≤
      2 * Real.exp (2 * β) / a ^ 3 := by
    have hpi_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    calc (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * (2 * Real.cos θ)) * Real.sin θ ^ 2
        ≤ (2 / Real.pi) * (F Real.pi - F 0) :=
          mul_le_mul_of_nonneg_left (hftc ▸ hint_le) hpi_pos.le
      _ ≤ (2 / Real.pi) * (Real.exp (2 * β) * (Real.pi / a ^ 3)) := by
          rw [hF0, sub_zero]
          exact mul_le_mul_of_nonneg_left hFpi hpi_pos.le
      _ = 2 * Real.exp (2 * β) / a ^ 3 := by
          field_simp [Real.pi_pos.ne', ha_pos.ne']
  have ha3_eq : 2 * Real.exp (2 * β) / a ^ 3 =
      12 * Real.sqrt 6 * Real.exp (2 * β) / (β * Real.sqrt β) := by
    have hsqrt_div : a = Real.sqrt β / Real.sqrt 6 := Real.sqrt_div hβ.le 6
    have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsβ_sq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    rw [hsqrt_div]
    field_simp [hs6_pos.ne', hsβ_pos.ne', hβ.ne']
    rw [hs6_sq, hsβ_sq]
    ring
  rw [hweyl]
  refine ⟨ha3_eq ▸ hmain_int, ?_⟩
  have h12_lt_30 : 12 * Real.sqrt 6 < 30 := by
    have hsq : (12 * Real.sqrt 6) ^ 2 < 30 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hden_pos : 0 < β * Real.sqrt β := mul_pos hβ (Real.sqrt_pos.mpr hβ)
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right h12_lt_30 (Real.exp_pos (2 * β))) hden_pos

/-- **`Theorem HOT-D0` Universal Twice-Exponent Identity & `P1` Pins:**
    Proves `(N² - 1)((D - 1)V) - ((N² - 1)(DV) - ((N² - 1)(V - 1) + N(N - 1) + D(N - 1))) =
    (N - 1)(D - 1)` in `ℕ` for all `2 ≤ N, 2 ≤ D, 1 ≤ V` (volume `V` cancels identically) together
    with the exact `P1` pins. -/
theorem theorem_hot_d0_twice_exponent_and_su2_codim :
    (∀ N D V : ℕ, 2 ≤ N → 2 ≤ D → 1 ≤ V →
      (N ^ 2 - 1) * ((D - 1) * V) -
        ((N ^ 2 - 1) * (D * V) - ((N ^ 2 - 1) * (V - 1) + N * (N - 1) + D * (N - 1))) =
        (N - 1) * (D - 1)) ∧
    ((2 - 1) * (2 - 1) = 1 ∧ (2 - 1) * (3 - 1) = 2 ∧ (2 - 1) * (4 - 1) = 3 ∧
     (3 - 1) * (2 - 1) = 2 ∧ (3 - 1) * (4 - 1) = 6 ∧ (4 - 1) * (4 - 1) = 9 ∧
     1 + 2 + 3 + 2 + 6 + 9 = 23) ∧
    (3 * (4 * 8) - (3 * (8 - 1) + 2 + 4) = 69 ∧ 2 * 36 = 72 ∧ 72 - 69 = 3 ∧
     3 * (4 * 128) - (3 * (128 - 1) + 2 + 4) = 1149 ∧ 2 * 576 = 1152 ∧ 1152 - 1149 = 3 ∧
     12 * 12 * 6 = 864 ∧ 864 < 900) := by
  refine ⟨?_, by decide, by decide⟩
  intro N D V hN hD hV
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have h1 : (n + 2) ^ 2 - 1 = n ^ 2 + 4 * n + 3 := by rw [hsq]; omega
  have h2 : n + 2 - 1 = n + 1 := by omega
  have h3 : d + 2 - 1 = d + 1 := by omega
  have h4 : v + 1 - 1 = v := by omega
  rw [h1, h2, h3, h4]
  set c1 : ℕ := (n + 1) * ((n + 3) * (d + 1) * v + (n + 2) * (d + 1))
  have hsub1 : (n ^ 2 + 4 * n + 3) * ((d + 2) * (v + 1)) -
      ((n ^ 2 + 4 * n + 3) * v + (n + 2) * (n + 1) + (d + 2) * (n + 1)) = c1 := by
    have heq1 : ((n ^ 2 + 4 * n + 3) * v + (n + 2) * (n + 1) + (d + 2) * (n + 1)) + c1 =
        (n ^ 2 + 4 * n + 3) * ((d + 2) * (v + 1)) := by
      dsimp only [c1]; ring
    rw [← heq1, Nat.add_sub_cancel_left]
  rw [hsub1]
  have heq2 : c1 + (n + 1) * (d + 1) = (n ^ 2 + 4 * n + 3) * ((d + 1) * (v + 1)) := by
    dsimp only [c1]; ring
  rw [← heq2, Nat.add_sub_cancel_left]

end SU2HotAsymptotic

/-! ## Section 4. Spanning-Tree Flat Bijection, `≥ ln 8` Limit (`THEOREM FLAT`), & McKay Census (`Pillar II`) -/

section DiscreteFlatBundleObstruction

/-- Pairwise commuting 4-tuples `Hom(ℤ⁴, H)` of holonomies on `T⁴`. -/
abbrev CommQuad4D (H : Type*) [Group H] : Type _ :=
  { Ω : Fin 4 → H // ∀ μ ν : Fin 4, Ω μ * Ω ν = Ω ν * Ω μ }

/-- Flat lattice gauge connections on `Link4D N → H` (`U(x,μ) U(x+e_μ,ν) = U(x,ν) U(x+e_ν,μ)`). -/
abbrev FlatConfig4D (H : Type*) [Group H] (N : Fin 4 → ℕ) : Type _ :=
  { U : Link4D N → H //
    ∀ (x : Site4D N) (μ ν : Fin 4),
      U (x, μ) * U (shiftSite4D x μ, ν) = U (x, ν) * U (shiftSite4D x ν, μ) }

/-- Equivalence between `FlatConfig4D` and unit plaquette holonomy on all oriented `Plaquette4D N`. -/
lemma mem_flatConfig4D_iff_plaquetteHolonomy_one {H : Type*} [Group H]
    {N : Fin 4 → ℕ} (U : Link4D N → H) :
    (∀ (x : Site4D N) (μ ν : Fin 4),
      U (x, μ) * U (shiftSite4D x μ, ν) = U (x, ν) * U (shiftSite4D x ν, μ)) ↔
    (∀ p : Plaquette4D N, plaquetteHolonomy4D U p = 1) := by
  constructor
  · intro hflat p
    simp only [plaquetteHolonomy4D]
    rw [hflat p.1 p.2.1.1 p.2.1.2]
    group
  · intro hplaq x μ ν
    rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · have hp := hplaq ⟨x, ⟨(μ, ν), hlt⟩⟩
      simp only [plaquetteHolonomy4D] at hp
      calc U (x, μ) * U (shiftSite4D x μ, ν)
          = (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) *
              (U (x, ν) * U (shiftSite4D x ν, μ)) := by group
        _ = U (x, ν) * U (shiftSite4D x ν, μ) := by rw [hp, one_mul]
    · rfl
    · have hp := hplaq ⟨x, ⟨(ν, μ), hgt⟩⟩
      simp only [plaquetteHolonomy4D] at hp
      symm
      calc U (x, ν) * U (shiftSite4D x ν, μ)
          = (U (x, ν) * U (shiftSite4D x ν, μ) * (U (shiftSite4D x μ, ν))⁻¹ * (U (x, μ))⁻¹) *
              (U (x, μ) * U (shiftSite4D x μ, ν)) := by group
        _ = U (x, μ) * U (shiftSite4D x μ, ν) := by rw [hp, one_mul]

/-- Cut-hyperplane flat connection placing `Ω μ` on `(x μ).val + 1 = N μ` and `1` elsewhere. -/
def cutConn {H : Type*} [Group H] {N : Fin 4 → ℕ} (Ω : CommQuad4D H) : Link4D N → H :=
  fun e ↦ if (e.1 e.2).val + 1 = N e.2 then Ω.1 e.2 else 1

lemma cutConn_is_flat {H : Type*} [Group H] {N : Fin 4 → ℕ} (Ω : CommQuad4D H)
    (x : Site4D N) (μ ν : Fin 4) :
    cutConn Ω (x, μ) * cutConn Ω (shiftSite4D x μ, ν) =
      cutConn Ω (x, ν) * cutConn Ω (shiftSite4D x ν, μ) := by
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · have hs1 : shiftSite4D x μ ν = x ν := Function.update_of_ne (Ne.symm hμν) _ _
    have hs2 : shiftSite4D x ν μ = x μ := Function.update_of_ne hμν _ _
    simp only [cutConn, hs1, hs2]
    split_ifs <;> simp [Ω.2 μ ν]

/-- `k`-step shift along axis `μ`. -/
def shiftN {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) (k : ℕ) : Site4D N :=
  Function.update x μ (x μ + (k : ZMod (N μ)))

@[simp] lemma shiftN_zero {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftN x μ 0 = x := by
  unfold shiftN; simp

lemma shiftN_succ {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) (k : ℕ) :
    shiftN x μ (k + 1) = shiftSite4D (shiftN x μ k) μ := by
  unfold shiftN shiftSite4D
  ext α
  by_cases h : α = μ
  · subst h
    simp only [Function.update_self, Nat.cast_add, Nat.cast_one, add_assoc]
  · simp [Function.update_of_ne h]

lemma shiftN_period {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftN x μ (N μ) = x := by
  unfold shiftN
  simp

lemma shiftN_comm_shiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) {μ ν : Fin 4}
    (hne : μ ≠ ν) (k : ℕ) :
    shiftSite4D (shiftN x μ k) ν = shiftN (shiftSite4D x ν) μ k := by
  unfold shiftN shiftSite4D
  rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
  exact Function.update_comm hne _ _ x

lemma shiftN_comm {N : Fin 4 → ℕ} (x : Site4D N) {μ ν : Fin 4}
    (hne : μ ≠ ν) (k l : ℕ) :
    shiftN (shiftN x μ k) ν l = shiftN (shiftN x ν l) μ k := by
  unfold shiftN
  rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
  exact Function.update_comm hne _ _ x

/-- Ordered path product of `k` links along axis `μ` starting at `x`. -/
def axisPath {H : Type*} [Group H] {N : Fin 4 → ℕ}
    (U : Link4D N → H) (μ : Fin 4) : ℕ → Site4D N → H
  | 0, _ => 1
  | k + 1, x => axisPath U μ k x * U (shiftN x μ k, μ)

lemma axisPath_comm_step {H : Type*} [Group H] {N : Fin 4 → ℕ}
    (U : FlatConfig4D H N) {μ ν : Fin 4} (hne : μ ≠ ν) :
    ∀ (k : ℕ) (x : Site4D N),
      axisPath U.1 μ k x * U.1 (shiftN x μ k, ν) =
        U.1 (x, ν) * axisPath U.1 μ k (shiftSite4D x ν)
  | 0, x => by simp [axisPath]
  | k + 1, x => by
    simp only [axisPath]
    rw [mul_assoc, shiftN_succ, U.2 (shiftN x μ k) μ ν, ← mul_assoc,
      axisPath_comm_step U hne k x, mul_assoc, shiftN_comm_shiftSite4D x hne k]

lemma axisPath_comm_axisPath {H : Type*} [Group H] {N : Fin 4 → ℕ}
    (U : FlatConfig4D H N) {μ ν : Fin 4} (hne : μ ≠ ν) (k : ℕ) :
    ∀ (l : ℕ) (x : Site4D N),
      axisPath U.1 μ k x * axisPath U.1 ν l (shiftN x μ k) =
        axisPath U.1 ν l x * axisPath U.1 μ k (shiftN x ν l)
  | 0, x => by simp [axisPath]
  | l + 1, x => by
    simp only [axisPath]
    rw [← mul_assoc, axisPath_comm_axisPath U hne k l x, mul_assoc,
      shiftN_comm x hne k l, axisPath_comm_step U hne k (shiftN x ν l),
      ← shiftN_succ x ν l, ← mul_assoc]

/-- Canonical 4-stage prefix coordinates from `0` to `x : Site4D N`. -/
def siteStage0 {N : Fin 4 → ℕ} (_x : Site4D N) : Site4D N := 0
def siteStage1 {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N := shiftN 0 0 (x 0).val
def siteStage2 {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N := shiftN (siteStage1 x) 1 (x 1).val
def siteStage3 {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N := shiftN (siteStage2 x) 2 (x 2).val

lemma siteStage_end {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) :
    shiftN (siteStage3 x) 3 (x 3).val = x := by
  ext μ
  fin_cases μ <;> simp [siteStage3, siteStage2, siteStage1, shiftN, Function.update]

/-- Spanning-tree holonomy from `0` to `x` along axes `0, 1, 2, 3` in order. -/
def treePath {H : Type*} [Group H] {N : Fin 4 → ℕ}
    (U : Link4D N → H) (x : Site4D N) : H :=
  axisPath U 0 (x 0).val 0 *
    axisPath U 1 (x 1).val (siteStage1 x) *
    axisPath U 2 (x 2).val (siteStage2 x) *
    axisPath U 3 (x 3).val (siteStage3 x)

lemma treePath_zero {H : Type*} [Group H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → H) : treePath U 0 = 1 := by
  simp [treePath, axisPath]

/-- Basepoint loop quadruple `Ω_U μ := axisPath U μ (N μ) 0` of a flat connection is in `CommQuad4D H`. -/
def holonomyQuad {H : Type*} [Group H] {N : Fin 4 → ℕ}
    (U : FlatConfig4D H N) : CommQuad4D H :=
  ⟨fun μ ↦ axisPath U.1 μ (N μ) 0, fun μ ν ↦ by
    by_cases h : μ = ν
    · subst h; rfl
    · have hcomm := axisPath_comm_axisPath U h (N μ) (N ν) 0
      simpa [shiftN_period] using hcomm⟩

lemma zmod_add_one_val_cases {n : ℕ} [NeZero n] (z : ZMod n) :
    (z.val + 1 < n ∧ (z + 1).val = z.val + 1) ∨
    (z.val + 1 = n ∧ (z + 1).val = 0) := by
  have hlt : z.val < n := z.val_lt
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h1 | h2
  · left
    refine ⟨h1, ?_⟩
    have hcast : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hcast, ZMod.val_natCast_of_lt h1]
  · right
    refine ⟨h2, ?_⟩
    have h2' : z.val + 1 = n := h2
    have hcast : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hcast, h2', ZMod.natCast_self, ZMod.val_zero]

lemma shiftSite4D_self {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ μ = x μ + 1 := by
  unfold shiftSite4D
  simp

lemma shiftSite4D_of_ne {N : Fin 4 → ℕ} (x : Site4D N) {μ ν : Fin 4} (hne : ν ≠ μ) :
    shiftSite4D x μ ν = x ν := by
  unfold shiftSite4D
  simp [hne]

/-- Fundamental flat reconstruction identity:
    `treePath U x * U(x, μ) = cutConn (holonomyQuad U) (x, μ) * treePath U (shiftSite4D x μ)`. -/
lemma treePath_mul_link {H : Type*} [Group H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : FlatConfig4D H N) (x : Site4D N) (μ : Fin 4) :
    treePath U.1 x * U.1 (x, μ) =
      cutConn (holonomyQuad U) (x, μ) * treePath U.1 (shiftSite4D x μ) := by
  have hx_end : shiftN (siteStage3 x) 3 (x 3).val = x := siteStage_end x
  fin_cases μ
  · -- μ = 0
    change treePath U.1 x * U.1 (x, 0) =
      cutConn (holonomyQuad U) (x, 0) * treePath U.1 (shiftSite4D x 0)
    have hs1 : siteStage1 (shiftSite4D x 0) = shiftN 0 0 ((x 0 + 1).val) := by
      rw [siteStage1, shiftSite4D_self x 0]
    have hs2_step : shiftSite4D (siteStage1 x) 0 = shiftN 0 0 ((x 0).val + 1) := by
      rw [siteStage1, ← shiftN_succ]
    have hc3 : axisPath U.1 3 (x 3).val (siteStage3 x) * U.1 (x, 0) =
        U.1 (siteStage3 x, 0) * axisPath U.1 3 (x 3).val (shiftSite4D (siteStage3 x) 0) := by
      conv_lhs => arg 2; rw [← hx_end]
      exact axisPath_comm_step U (by decide : (3 : Fin 4) ≠ 0) (x 3).val (siteStage3 x)
    have hc2 : axisPath U.1 2 (x 2).val (siteStage2 x) * U.1 (siteStage3 x, 0) =
        U.1 (siteStage2 x, 0) * axisPath U.1 2 (x 2).val (shiftSite4D (siteStage2 x) 0) :=
      axisPath_comm_step U (by decide : (2 : Fin 4) ≠ 0) (x 2).val (siteStage2 x)
    have hc1 : axisPath U.1 1 (x 1).val (siteStage1 x) * U.1 (siteStage2 x, 0) =
        U.1 (siteStage1 x, 0) * axisPath U.1 1 (x 1).val (shiftSite4D (siteStage1 x) 0) :=
      axisPath_comm_step U (by decide : (1 : Fin 4) ≠ 0) (x 1).val (siteStage1 x)
    have hpull : treePath U.1 x * U.1 (x, 0) =
        axisPath U.1 0 ((x 0).val + 1) 0 *
          axisPath U.1 1 (x 1).val (shiftSite4D (siteStage1 x) 0) *
          axisPath U.1 2 (x 2).val (shiftSite4D (siteStage2 x) 0) *
          axisPath U.1 3 (x 3).val (shiftSite4D (siteStage3 x) 0) := by
      unfold treePath
      rw [mul_assoc _ (axisPath U.1 3 _ _), hc3,
        ← mul_assoc _ (U.1 (siteStage3 x, 0)),
        mul_assoc (axisPath U.1 0 _ _ * axisPath U.1 1 _ _) (axisPath U.1 2 _ _), hc2,
        ← mul_assoc (axisPath U.1 0 _ _ * axisPath U.1 1 _ _) (U.1 (siteStage2 x, 0)),
        mul_assoc (axisPath U.1 0 _ _) (axisPath U.1 1 _ _), hc1]
      simp only [axisPath, siteStage1, mul_assoc]
    rw [hpull]
    rcases zmod_add_one_val_cases (x 0) with ⟨hlt, hval⟩ | ⟨heq, hval⟩
    · have hcut : cutConn (holonomyQuad U) (x, 0) = 1 := by
        unfold cutConn; dsimp only; split_ifs <;> first | rfl | omega
      have hst1 : shiftSite4D (siteStage1 x) 0 = siteStage1 (shiftSite4D x 0) := by
        rw [hs2_step, hs1, hval]
      have hst2 : shiftSite4D (siteStage2 x) 0 = siteStage2 (shiftSite4D x 0) := by
        dsimp only [siteStage2]
        rw [shiftN_comm_shiftSite4D _ (by decide : (1 : Fin 4) ≠ 0), hst1,
          shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 0)]
      have hst3 : shiftSite4D (siteStage3 x) 0 = siteStage3 (shiftSite4D x 0) := by
        dsimp only [siteStage3]
        rw [shiftN_comm_shiftSite4D _ (by decide : (2 : Fin 4) ≠ 0), hst2,
          shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 0)]
      rw [hcut, one_mul]
      unfold treePath
      rw [hst1, hst2, hst3, shiftSite4D_self x 0, hval,
        shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 0),
        shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 0),
        shiftSite4D_of_ne x (by decide : (3 : Fin 4) ≠ 0)]
    · have hcut : cutConn (holonomyQuad U) (x, 0) = axisPath U.1 0 (N 0) 0 := by
        unfold cutConn holonomyQuad; dsimp only; split_ifs; rfl
      have hst1 : shiftSite4D (siteStage1 x) 0 = siteStage1 (shiftSite4D x 0) := by
        rw [hs2_step, heq, shiftN_period, hs1, hval, shiftN_zero]
      have hst2 : shiftSite4D (siteStage2 x) 0 = siteStage2 (shiftSite4D x 0) := by
        dsimp only [siteStage2]
        rw [shiftN_comm_shiftSite4D _ (by decide : (1 : Fin 4) ≠ 0), hst1,
          shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 0)]
      have hst3 : shiftSite4D (siteStage3 x) 0 = siteStage3 (shiftSite4D x 0) := by
        dsimp only [siteStage3]
        rw [shiftN_comm_shiftSite4D _ (by decide : (2 : Fin 4) ≠ 0), hst2,
          shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 0)]
      rw [hcut, heq]
      unfold treePath
      rw [hst1, hst2, hst3, shiftSite4D_self x 0, hval,
        shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 0),
        shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 0),
        shiftSite4D_of_ne x (by decide : (3 : Fin 4) ≠ 0)]
      simp only [axisPath, one_mul, mul_assoc]
  · -- μ = 1
    change treePath U.1 x * U.1 (x, 1) =
      cutConn (holonomyQuad U) (x, 1) * treePath U.1 (shiftSite4D x 1)
    have hc3 : axisPath U.1 3 (x 3).val (siteStage3 x) * U.1 (x, 1) =
        U.1 (siteStage3 x, 1) * axisPath U.1 3 (x 3).val (shiftSite4D (siteStage3 x) 1) := by
      conv_lhs => arg 2; rw [← hx_end]
      exact axisPath_comm_step U (by decide : (3 : Fin 4) ≠ 1) (x 3).val (siteStage3 x)
    have hc2 : axisPath U.1 2 (x 2).val (siteStage2 x) * U.1 (siteStage3 x, 1) =
        U.1 (siteStage2 x, 1) * axisPath U.1 2 (x 2).val (shiftSite4D (siteStage2 x) 1) :=
      axisPath_comm_step U (by decide : (2 : Fin 4) ≠ 1) (x 2).val (siteStage2 x)
    have hpull : treePath U.1 x * U.1 (x, 1) =
        axisPath U.1 0 (x 0).val 0 *
          axisPath U.1 1 ((x 1).val + 1) (siteStage1 x) *
          axisPath U.1 2 (x 2).val (shiftSite4D (siteStage2 x) 1) *
          axisPath U.1 3 (x 3).val (shiftSite4D (siteStage3 x) 1) := by
      unfold treePath
      rw [mul_assoc _ (axisPath U.1 3 _ _), hc3,
        ← mul_assoc _ (U.1 (siteStage3 x, 1)),
        mul_assoc (axisPath U.1 0 _ _ * axisPath U.1 1 _ _) (axisPath U.1 2 _ _), hc2]
      simp only [axisPath, siteStage2, mul_assoc]
    rw [hpull]
    have hs1_inv : siteStage1 (shiftSite4D x 1) = siteStage1 x := by
      unfold siteStage1
      rw [shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 1)]
    have hs2_step : shiftSite4D (siteStage2 x) 1 = shiftN (siteStage1 x) 1 ((x 1).val + 1) := by
      rw [siteStage2, ← shiftN_succ]
    rcases zmod_add_one_val_cases (x 1) with ⟨hlt, hval⟩ | ⟨heq, hval⟩
    · have hcut : cutConn (holonomyQuad U) (x, 1) = 1 := by
        unfold cutConn; dsimp only; split_ifs <;> first | rfl | omega
      have hst2 : shiftSite4D (siteStage2 x) 1 = siteStage2 (shiftSite4D x 1) := by
        rw [hs2_step, siteStage2, hs1_inv, shiftSite4D_self x 1, hval]
      have hst3 : shiftSite4D (siteStage3 x) 1 = siteStage3 (shiftSite4D x 1) := by
        dsimp only [siteStage3]
        rw [shiftN_comm_shiftSite4D _ (by decide : (2 : Fin 4) ≠ 1), hst2,
          shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 1)]
      rw [hcut, one_mul]
      unfold treePath
      rw [hs1_inv, hst2, hst3,
        shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 1),
        shiftSite4D_self x 1, hval,
        shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 1),
        shiftSite4D_of_ne x (by decide : (3 : Fin 4) ≠ 1)]
    · have hcut : cutConn (holonomyQuad U) (x, 1) = axisPath U.1 1 (N 1) 0 := by
        unfold cutConn holonomyQuad; dsimp only; split_ifs; rfl
      have hst2 : shiftSite4D (siteStage2 x) 1 = siteStage2 (shiftSite4D x 1) := by
        rw [hs2_step, heq, shiftN_period, siteStage2, hs1_inv, shiftSite4D_self x 1, hval,
          shiftN_zero]
      have hst3 : shiftSite4D (siteStage3 x) 1 = siteStage3 (shiftSite4D x 1) := by
        dsimp only [siteStage3]
        rw [shiftN_comm_shiftSite4D _ (by decide : (2 : Fin 4) ≠ 1), hst2,
          shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 1)]
      have hloop_comm : axisPath U.1 0 (x 0).val 0 * axisPath U.1 1 (N 1) (siteStage1 x) =
          axisPath U.1 1 (N 1) 0 * axisPath U.1 0 (x 0).val 0 := by
        have hc := axisPath_comm_axisPath U (by decide : (0 : Fin 4) ≠ 1) (x 0).val (N 1) 0
        simpa [siteStage1, shiftN_period] using hc
      rw [hcut, heq, hloop_comm]
      unfold treePath
      rw [hs1_inv, hst2, hst3,
        shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 1),
        shiftSite4D_self x 1, hval,
        shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 1),
        shiftSite4D_of_ne x (by decide : (3 : Fin 4) ≠ 1)]
      simp only [axisPath, mul_one, mul_assoc]
  · -- μ = 2
    change treePath U.1 x * U.1 (x, 2) =
      cutConn (holonomyQuad U) (x, 2) * treePath U.1 (shiftSite4D x 2)
    have hc3 : axisPath U.1 3 (x 3).val (siteStage3 x) * U.1 (x, 2) =
        U.1 (siteStage3 x, 2) * axisPath U.1 3 (x 3).val (shiftSite4D (siteStage3 x) 2) := by
      conv_lhs => arg 2; rw [← hx_end]
      exact axisPath_comm_step U (by decide : (3 : Fin 4) ≠ 2) (x 3).val (siteStage3 x)
    have hpull : treePath U.1 x * U.1 (x, 2) =
        axisPath U.1 0 (x 0).val 0 *
          axisPath U.1 1 (x 1).val (siteStage1 x) *
          axisPath U.1 2 ((x 2).val + 1) (siteStage2 x) *
          axisPath U.1 3 (x 3).val (shiftSite4D (siteStage3 x) 2) := by
      unfold treePath
      rw [mul_assoc _ (axisPath U.1 3 _ _), hc3]
      simp only [axisPath, siteStage3, mul_assoc]
    rw [hpull]
    have hs1_inv : siteStage1 (shiftSite4D x 2) = siteStage1 x := by
      unfold siteStage1
      rw [shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 2)]
    have hs2_inv : siteStage2 (shiftSite4D x 2) = siteStage2 x := by
      unfold siteStage2
      rw [hs1_inv, shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 2)]
    have hs3_step : shiftSite4D (siteStage3 x) 2 = shiftN (siteStage2 x) 2 ((x 2).val + 1) := by
      rw [siteStage3, ← shiftN_succ]
    rcases zmod_add_one_val_cases (x 2) with ⟨hlt, hval⟩ | ⟨heq, hval⟩
    · have hcut : cutConn (holonomyQuad U) (x, 2) = 1 := by
        unfold cutConn; dsimp only; split_ifs <;> first | rfl | omega
      have hst3 : shiftSite4D (siteStage3 x) 2 = siteStage3 (shiftSite4D x 2) := by
        rw [hs3_step, siteStage3, hs2_inv, shiftSite4D_self x 2, hval]
      rw [hcut, one_mul]
      unfold treePath
      rw [hs1_inv, hs2_inv, hst3,
        shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 2),
        shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 2),
        shiftSite4D_self x 2, hval,
        shiftSite4D_of_ne x (by decide : (3 : Fin 4) ≠ 2)]
    · have hcut : cutConn (holonomyQuad U) (x, 2) = axisPath U.1 2 (N 2) 0 := by
        unfold cutConn holonomyQuad; dsimp only; split_ifs; rfl
      have hst3 : shiftSite4D (siteStage3 x) 2 = siteStage3 (shiftSite4D x 2) := by
        rw [hs3_step, heq, shiftN_period, siteStage3, hs2_inv, shiftSite4D_self x 2, hval,
          shiftN_zero]
      have hc12 : axisPath U.1 1 (x 1).val (siteStage1 x) * axisPath U.1 2 (N 2) (siteStage2 x) =
          axisPath U.1 2 (N 2) (siteStage1 x) * axisPath U.1 1 (x 1).val (siteStage1 x) := by
        have hc := axisPath_comm_axisPath U (by decide : (1 : Fin 4) ≠ 2)
          (x 1).val (N 2) (siteStage1 x)
        simpa [siteStage2, shiftN_period] using hc
      have hc02 : axisPath U.1 0 (x 0).val 0 * axisPath U.1 2 (N 2) (siteStage1 x) =
          axisPath U.1 2 (N 2) 0 * axisPath U.1 0 (x 0).val 0 := by
        have hc := axisPath_comm_axisPath U (by decide : (0 : Fin 4) ≠ 2) (x 0).val (N 2) 0
        simpa [siteStage1, shiftN_period] using hc
      have hloop_comm : axisPath U.1 0 (x 0).val 0 * axisPath U.1 1 (x 1).val (siteStage1 x) *
            axisPath U.1 2 (N 2) (siteStage2 x) =
          axisPath U.1 2 (N 2) 0 * axisPath U.1 0 (x 0).val 0 *
            axisPath U.1 1 (x 1).val (siteStage1 x) := by
        rw [mul_assoc, hc12, ← mul_assoc, hc02]
      rw [hcut, heq, hloop_comm]
      unfold treePath
      rw [hs1_inv, hs2_inv, hst3,
        shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 2),
        shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 2),
        shiftSite4D_self x 2, hval,
        shiftSite4D_of_ne x (by decide : (3 : Fin 4) ≠ 2)]
      simp only [axisPath, mul_one, mul_assoc]
  · -- μ = 3
    change treePath U.1 x * U.1 (x, 3) =
      cutConn (holonomyQuad U) (x, 3) * treePath U.1 (shiftSite4D x 3)
    have hpull : treePath U.1 x * U.1 (x, 3) =
        axisPath U.1 0 (x 0).val 0 *
          axisPath U.1 1 (x 1).val (siteStage1 x) *
          axisPath U.1 2 (x 2).val (siteStage2 x) *
          axisPath U.1 3 ((x 3).val + 1) (siteStage3 x) := by
      unfold treePath
      conv_lhs => arg 2; rw [← hx_end]
      simp only [axisPath, mul_assoc]
    rw [hpull]
    have hs1_inv : siteStage1 (shiftSite4D x 3) = siteStage1 x := by
      unfold siteStage1
      rw [shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 3)]
    have hs2_inv : siteStage2 (shiftSite4D x 3) = siteStage2 x := by
      unfold siteStage2
      rw [hs1_inv, shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 3)]
    have hs3_inv : siteStage3 (shiftSite4D x 3) = siteStage3 x := by
      unfold siteStage3
      rw [hs2_inv, shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 3)]
    rcases zmod_add_one_val_cases (x 3) with ⟨hlt, hval⟩ | ⟨heq, hval⟩
    · have hcut : cutConn (holonomyQuad U) (x, 3) = 1 := by
        unfold cutConn; dsimp only; split_ifs <;> first | rfl | omega
      rw [hcut, one_mul]
      unfold treePath
      rw [hs1_inv, hs2_inv, hs3_inv,
        shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 3),
        shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 3),
        shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 3),
        shiftSite4D_self x 3, hval]
    · have hcut : cutConn (holonomyQuad U) (x, 3) = axisPath U.1 3 (N 3) 0 := by
        unfold cutConn holonomyQuad; dsimp only; split_ifs; rfl
      have hc23 : axisPath U.1 2 (x 2).val (siteStage2 x) * axisPath U.1 3 (N 3) (siteStage3 x) =
          axisPath U.1 3 (N 3) (siteStage2 x) * axisPath U.1 2 (x 2).val (siteStage2 x) := by
        have hc := axisPath_comm_axisPath U (by decide : (2 : Fin 4) ≠ 3)
          (x 2).val (N 3) (siteStage2 x)
        simpa [siteStage3, shiftN_period] using hc
      have hc13 : axisPath U.1 1 (x 1).val (siteStage1 x) * axisPath U.1 3 (N 3) (siteStage2 x) =
          axisPath U.1 3 (N 3) (siteStage1 x) * axisPath U.1 1 (x 1).val (siteStage1 x) := by
        have hc := axisPath_comm_axisPath U (by decide : (1 : Fin 4) ≠ 3)
          (x 1).val (N 3) (siteStage1 x)
        simpa [siteStage2, shiftN_period] using hc
      have hc03 : axisPath U.1 0 (x 0).val 0 * axisPath U.1 3 (N 3) (siteStage1 x) =
          axisPath U.1 3 (N 3) 0 * axisPath U.1 0 (x 0).val 0 := by
        have hc := axisPath_comm_axisPath U (by decide : (0 : Fin 4) ≠ 3) (x 0).val (N 3) 0
        simpa [siteStage1, shiftN_period] using hc
      have hloop_comm : axisPath U.1 0 (x 0).val 0 * axisPath U.1 1 (x 1).val (siteStage1 x) *
            axisPath U.1 2 (x 2).val (siteStage2 x) * axisPath U.1 3 (N 3) (siteStage3 x) =
          axisPath U.1 3 (N 3) 0 * axisPath U.1 0 (x 0).val 0 *
            axisPath U.1 1 (x 1).val (siteStage1 x) * axisPath U.1 2 (x 2).val (siteStage2 x) := by
        rw [mul_assoc _ (axisPath U.1 2 _ _), hc23,
          ← mul_assoc _ (axisPath U.1 3 _ _),
          mul_assoc (axisPath U.1 0 _ _) (axisPath U.1 1 _ _), hc13,
          ← mul_assoc (axisPath U.1 0 _ _), hc03]
      rw [hcut, heq, hloop_comm]
      unfold treePath
      rw [hs1_inv, hs2_inv, hs3_inv,
        shiftSite4D_of_ne x (by decide : (0 : Fin 4) ≠ 3),
        shiftSite4D_of_ne x (by decide : (1 : Fin 4) ≠ 3),
        shiftSite4D_of_ne x (by decide : (2 : Fin 4) ≠ 3),
        shiftSite4D_self x 3, hval]
      simp only [axisPath, mul_one, mul_assoc]

/-- Telescoping evaluation of `axisPath` on `gaugeTransform4D g (cutConn Ω)` along interior steps. -/
lemma axisPath_gauge_cutConn_lt {H : Type*} [Group H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (g : Site4D N → H) (Ω : CommQuad4D H) (μ : Fin 4) (y : Site4D N) (hy0 : y μ = 0) :
    ∀ k : ℕ, k < N μ →
      axisPath (gaugeTransform4D g (cutConn Ω)) μ k y = g y * (g (shiftN y μ k))⁻¹
  | 0, _ => by simp [axisPath]
  | k + 1, hk => by
    have hk_lt : k < N μ := Nat.lt_of_succ_lt hk
    simp only [axisPath]
    rw [axisPath_gauge_cutConn_lt g Ω μ y hy0 k hk_lt]
    have hval : (shiftN y μ k μ).val = k := by
      unfold shiftN
      simp [hy0, ZMod.val_natCast_of_lt hk_lt]
    have hcut : cutConn Ω (shiftN y μ k, μ) = 1 := by
      unfold cutConn; dsimp only; rw [hval]; split_ifs <;> first | rfl | omega
    unfold gaugeTransform4D
    dsimp only
    rw [hcut, mul_one, ← shiftN_succ]
    group

lemma axisPath_gauge_cutConn_period {H : Type*} [Group H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (g : Site4D N → H) (hg0 : g 0 = 1) (Ω : CommQuad4D H) (μ : Fin 4) :
    axisPath (gaugeTransform4D g (cutConn Ω)) μ (N μ) 0 = Ω.1 μ := by
  have hpos : 0 < N μ := Nat.pos_of_ne_zero (NeZero.ne (N μ))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hm_lt : m < N μ := by omega
  conv_lhs => rw [hm]
  simp only [axisPath]
  rw [axisPath_gauge_cutConn_lt g Ω μ 0 rfl m hm_lt]
  have hval : (shiftN (0 : Site4D N) μ m μ).val = m := by
    unfold shiftN; simp [ZMod.val_natCast_of_lt hm_lt]
  have hcut : cutConn Ω (shiftN (0 : Site4D N) μ m, μ) = Ω.1 μ := by
    unfold cutConn; dsimp only; rw [hval]; split_ifs <;> first | rfl | omega
  have hend : shiftSite4D (shiftN (0 : Site4D N) μ m) μ = 0 := by
    have hm' : m + 1 = N μ := hm.symm
    rw [← shiftN_succ, hm', shiftN_period]
  unfold gaugeTransform4D
  dsimp only
  rw [hcut, hend, hg0]
  group

/-- **Spanning-Tree Flat Bijection (`flatConfig4D_equiv_commQuad_mul_tree`):**
    Establishes `FlatConfig4D H N ≃ CommQuad4D H × ({x : Site4D N // x ≠ 0} → H)` and proves
    `|FlatConfig4D H N| = |CommQuad4D H| * |H|^{|Site4D N| - 1}` for every finite group `H` and
    4D torus `N`. -/
def flatConfig4D_equiv_commQuad_mul_tree (H : Type*) [Group H]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    FlatConfig4D H N ≃ CommQuad4D H × ({ x : Site4D N // x ≠ 0 } → H) where
  toFun U := (holonomyQuad U, fun x ↦ treePath U.1 x.1)
  invFun p :=
    let g : Site4D N → H := fun x ↦ if hx : x = 0 then 1 else (p.2 ⟨x, hx⟩)⁻¹
    ⟨gaugeTransform4D g (cutConn p.1),
      (mem_flatConfig4D_iff_plaquetteHolonomy_one (gaugeTransform4D g (cutConn p.1))).mpr fun q ↦ by
        rw [plaquetteHolonomy4D_gaugeTransform]
        have hf := (mem_flatConfig4D_iff_plaquetteHolonomy_one (cutConn p.1)).mp
          (cutConn_is_flat p.1) q
        rw [hf, mul_one, mul_inv_cancel]⟩
  left_inv U := by
    refine Subtype.ext (funext fun ⟨x, μ⟩ ↦ ?_)
    have hite : ∀ y : Site4D N,
        (if hy : y = 0 then (1 : H) else (treePath U.1 y)⁻¹) = (treePath U.1 y)⁻¹ := by
      intro y
      split_ifs with hy
      · rw [hy, treePath_zero, inv_one]
      · rfl
    change gaugeTransform4D (fun y ↦ if hy : y = 0 then (1 : H) else (treePath U.1 y)⁻¹)
        (cutConn (holonomyQuad U)) (x, μ) = U.1 (x, μ)
    unfold gaugeTransform4D
    dsimp only
    rw [hite x, hite (shiftSite4D x μ), inv_inv]
    have hrel := treePath_mul_link U x μ
    calc (treePath U.1 x)⁻¹ * cutConn (holonomyQuad U) (x, μ) * treePath U.1 (shiftSite4D x μ)
        = (treePath U.1 x)⁻¹ * (cutConn (holonomyQuad U) (x, μ) * treePath U.1 (shiftSite4D x μ)) :=
          mul_assoc _ _ _
      _ = (treePath U.1 x)⁻¹ * (treePath U.1 x * U.1 (x, μ)) := by rw [← hrel]
      _ = U.1 (x, μ) := inv_mul_cancel_left _ _
  right_inv p := by
    let g : Site4D N → H := fun x ↦ if hx : x = 0 then 1 else (p.2 ⟨x, hx⟩)⁻¹
    have hg0 : g 0 = 1 := by simp [g]
    refine Prod.ext (Subtype.ext (funext fun μ ↦ ?_)) (funext fun ⟨x, hx⟩ ↦ ?_)
    · exact axisPath_gauge_cutConn_period g hg0 p.1 μ
    · dsimp only [treePath]
      have h0 := axisPath_gauge_cutConn_lt g p.1 0 0 rfl (x 0).val (x 0).val_lt
      have h1 := axisPath_gauge_cutConn_lt g p.1 1 (siteStage1 x)
        (by simp [siteStage1, shiftN]) (x 1).val (x 1).val_lt
      have h2 := axisPath_gauge_cutConn_lt g p.1 2 (siteStage2 x)
        (by simp [siteStage2, siteStage1, shiftN]) (x 2).val (x 2).val_lt
      have h3 := axisPath_gauge_cutConn_lt g p.1 3 (siteStage3 x)
        (by simp [siteStage3, siteStage2, siteStage1, shiftN]) (x 3).val (x 3).val_lt
      rw [h0, h1, h2, h3]
      change g 0 * (g (siteStage1 x))⁻¹ * (g (siteStage1 x) * (g (siteStage2 x))⁻¹) *
        (g (siteStage2 x) * (g (siteStage3 x))⁻¹) *
        (g (siteStage3 x) * (g (shiftN (siteStage3 x) 3 (x 3).val))⁻¹) = p.2 ⟨x, hx⟩
      rw [siteStage_end x, hg0]
      have hgx : (g x)⁻¹ = p.2 ⟨x, hx⟩ := by simp [g, hx]
      have hid : 1 * (g (siteStage1 x))⁻¹ * (g (siteStage1 x) * (g (siteStage2 x))⁻¹) *
          (g (siteStage2 x) * (g (siteStage3 x))⁻¹) * (g (siteStage3 x) * (g x)⁻¹) = (g x)⁻¹ := by
        group
      rw [hid, hgx]

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  have hrhs : Fintype.card α - 1 = (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  rw [hrhs, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem card_flatConfig4D (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Fintype.card (FlatConfig4D H N) =
      Fintype.card (CommQuad4D H) * (Fintype.card H) ^ (Fintype.card (Site4D N) - 1) := by
  rw [Fintype.card_congr (flatConfig4D_equiv_commQuad_mul_tree H N), Fintype.card_prod,
    Fintype.card_fun, card_subtype_ne (0 : Site4D N)]

/-- **Universal `8|H|` Commuting-Quadruple Lower Bound (`eight_mul_card_le_card_commQuad4D`):**
    Nonempty-subset diagonal/subset embeddings prove `1 + 15(|H| - 1) ≤ |CommQuad4D H|`, hence
    `8|H| ≤ |CommQuad4D H|` for every finite group `H` with `2 ≤ |H|` (sharp at `H = ℤ₂`). -/
theorem eight_mul_card_le_card_commQuad4D (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    (hH : 2 ≤ Fintype.card H) :
    1 + 15 * (Fintype.card H - 1) ≤ Fintype.card (CommQuad4D H) ∧
      8 * Fintype.card H ≤ Fintype.card (CommQuad4D H) := by
  let Dom := Option ({ S : Finset (Fin 4) // S.Nonempty } × { h : H // h ≠ 1 })
  let emb : Dom → CommQuad4D H := fun o ↦
    match o with
    | none => ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩
    | some (S, h) =>
      ⟨fun μ ↦ if μ ∈ S.1 then h.1 else 1,
        fun μ ν ↦ by dsimp only; split_ifs <;> simp⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    have hfun : (emb a).1 = (emb b).1 := congrArg Subtype.val hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some Sb =>
        obtain ⟨μ₀, hμ₀⟩ := Sb.1.2
        have hm := congrFun hfun μ₀
        simp only [emb, hμ₀, ↓reduceIte] at hm
        exact False.elim (Sb.2.2 hm.symm)
    | some Sa =>
      cases b with
      | none =>
        obtain ⟨μ₀, hμ₀⟩ := Sa.1.2
        have hm := congrFun hfun μ₀
        simp only [emb, hμ₀, ↓reduceIte] at hm
        exact False.elim (Sa.2.2 hm)
      | some Sb =>
        obtain ⟨μ₀, hμ₀⟩ := Sa.1.2
        have hset : Sa.1.1 = Sb.1.1 := by
          ext μ
          constructor
          · intro hμ
            by_contra hnot
            have hm := congrFun hfun μ
            simp only [emb, hμ, hnot, ↓reduceIte] at hm
            exact Sa.2.2 hm
          · intro hμ
            by_contra hnot
            have hm := congrFun hfun μ
            simp only [emb, hnot, hμ, ↓reduceIte] at hm
            exact Sb.2.2 hm.symm
        have hh : Sa.2.1 = Sb.2.1 := by
          have hμ₀_b : μ₀ ∈ Sb.1.1 := hset ▸ hμ₀
          have hm := congrFun hfun μ₀
          simpa [emb, hμ₀, hμ₀_b] using hm
        have hS_eq : Sa.1 = Sb.1 := Subtype.ext hset
        have hh_eq : Sa.2 = Sb.2 := Subtype.ext hh
        exact congrArg some (Prod.ext hS_eq hh_eq)
  have hcard_le := Fintype.card_le_of_injective emb hinj
  have hcard_S : Fintype.card { S : Finset (Fin 4) // S.Nonempty } = 15 := by decide
  have hcard_H : Fintype.card { h : H // h ≠ 1 } = Fintype.card H - 1 := card_subtype_ne (1 : H)
  have hcard_dom : Fintype.card Dom = 1 + 15 * (Fintype.card H - 1) := by
    dsimp [Dom]
    rw [Fintype.card_option, Fintype.card_prod, hcard_S, hcard_H]
    omega
  rw [hcard_dom] at hcard_le
  exact ⟨hcard_le, by omega⟩

/-- Elementary bound `2 < ln 8` (`exp 2 < 8`) from alternating Taylor bound `exp(-1) ≥ 11/30`. -/
lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have h1 : MonotoneOn (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg))).continuousOn
      ((((differentiable_const 1 |>.sub differentiable_id).add
        ((differentiable_id.pow 2).div_const 2)).sub
        (Real.differentiable_exp.comp differentiable_neg))).differentiableOn ?_
    intro x _hx
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y))
        (-1 + x + Real.exp (-x)) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      exact ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hexp).congr_deriv
        (by ring)
    rw [hd.deriv]
    linarith [Real.add_one_le_exp (-x)]
  have h2 : MonotoneOn (fun x : ℝ ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
          ((continuous_id.pow 3).div_const 6))).continuousOn
      ((Real.differentiable_exp.comp differentiable_neg).sub
        (((differentiable_const 1 |>.sub differentiable_id).add
          ((differentiable_id.pow 2).div_const 2)).sub
          ((differentiable_id.pow 3).div_const 6))).differentiableOn ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hm1 := h1 (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [sub_zero, zero_pow two_ne_zero, zero_div, add_zero, neg_zero, Real.exp_zero,
      sub_self] at hm1
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
        (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      exact (hexp.sub ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3)).congr_deriv
        (by ring)
    rw [hd.deriv]
    linarith
  have h3 : MonotoneOn
      (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
        ((continuous_id.pow 3).div_const 6)).add ((continuous_id.pow 4).div_const 24)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
      (((((differentiable_const 1 |>.sub differentiable_id).add
        ((differentiable_id.pow 2).div_const 2)).sub
        ((differentiable_id.pow 3).div_const 6)).add
        ((differentiable_id.pow 4).div_const 24)).sub
        (Real.differentiable_exp.comp differentiable_neg)).differentiableOn ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hm2 := h2 (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [neg_zero, Real.exp_zero, sub_zero, zero_pow two_ne_zero,
      zero_pow (by decide : 3 ≠ 0), zero_div, add_zero, sub_self] at hm2
    have hd : HasDerivAt
        (fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - Real.exp (-y))
        (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (x ^ 3 / 6) x :=
        ((hasDerivAt_pow 4 x).div_const 24).congr_deriv (by ring)
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      exact ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).add hp4).sub hexp).congr_deriv
        (by ring)
    rw [hd.deriv]
    linarith
  have h4 : MonotoneOn
      (fun x : ℝ ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_exp.comp continuous_neg).sub
        (((((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
          ((continuous_id.pow 3).div_const 6)).add ((continuous_id.pow 4).div_const 24)).sub
          ((continuous_id.pow 5).div_const 120))).continuousOn
      ((Real.differentiable_exp.comp differentiable_neg).sub
        (((((differentiable_const 1 |>.sub differentiable_id).add
          ((differentiable_id.pow 2).div_const 2)).sub
          ((differentiable_id.pow 3).div_const 6)).add
          ((differentiable_id.pow 4).div_const 24)).sub
          ((differentiable_id.pow 5).div_const 120))).differentiableOn ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hm3 := h3 (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [sub_zero, zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at hm3
    have hd : HasDerivAt
        (fun y : ℝ ↦ Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120))
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x)) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (x ^ 3 / 6) x :=
        ((hasDerivAt_pow 4 x).div_const 24).congr_deriv (by ring)
      have hp5 : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 120) (x ^ 4 / 24) x :=
        ((hasDerivAt_pow 5 x).div_const 120).congr_deriv (by ring)
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      exact (hexp.sub ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).add hp4).sub hp5)).congr_deriv
        (by ring)
    rw [hd.deriv]
    linarith
  have hev := h4 (Set.mem_Ici.mpr le_rfl) (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one
  simp only [neg_zero, Real.exp_zero, sub_zero, zero_pow two_ne_zero,
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    zero_div, add_zero, sub_self] at hev
  have hexp_neg1 : (11 / 30 : ℝ) ≤ Real.exp (-1) := by linarith
  have hexp1_le : Real.exp 1 ≤ 30 / 11 := by
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hexp2_lt : Real.exp 2 < 8 := by
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he2]
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  exact hexp2_lt

/-- Integration wrt `linkHaar4D` on a finite discrete group equals the uniform average over `Link4D N → H`. -/
lemma integral_linkHaar4D_discrete (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Link4D N → H) → ℝ) :
    (∫ U : Link4D N → H, F U ∂(linkHaar4D H N)) =
      ((Fintype.card (Link4D N → H) : ℝ))⁻¹ * ∑ U : Link4D N → H, F U := by
  let μ := linkHaar4D H N
  have hmeas_sing : ∀ U : Link4D N → H, MeasurableSet ({U} : Set (Link4D N → H)) :=
    fun U ↦ isClosed_singleton.measurableSet
  have hsing_eq : ∀ U : Link4D N → H, μ.real {U} = ((Fintype.card (Link4D N → H) : ℝ))⁻¹ := by
    intro U₀
    have hall : ∀ U : Link4D N → H, μ {U} = μ {(1 : Link4D N → H)} := by
      intro U
      have hml : MeasurePreserving (fun V : Link4D N → H ↦ U * V) μ μ :=
        ⟨(continuous_const.mul continuous_id).measurable,
          map_mul_left_eq_self (Measure.pi fun _ : Link4D N ↦ probHaar H) U⟩
      have hpre : (fun V : Link4D N → H ↦ U * V) ⁻¹' ({U} : Set (Link4D N → H)) = {1} := by
        ext V
        simp
      rw [← hpre, hml.measure_preimage (hmeas_sing U).nullMeasurableSet]
    have hsum : ∑ U : Link4D N → H, μ.real {U} = 1 := by
      have h1 := MeasureTheory.integral_fintype (μ := μ)
        (f := fun _ : Link4D N → H ↦ (1 : ℝ)) Integrable.of_finite
      simp only [MeasureTheory.integral_const, μ, linkHaar4D, measureReal_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, mul_one] at h1
      dsimp only [μ, linkHaar4D]
      simp only [measureReal_def]
      exact h1.symm
    have hconst : ∀ U : Link4D N → H, μ.real {U} = μ.real {(1 : Link4D N → H)} :=
      fun U ↦ by simp [measureReal_def, hall U]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [hconst U₀]
    exact eq_inv_of_mul_eq_one_right hsum
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [hsing_eq U, smul_eq_mul]

/-- Normalized `β → +∞` limit of `exp(-β P s(1)) * wilsonPartition4D H s β N` on a finite discrete group. -/
lemma tendsto_scaled_wilsonPartition4D_discrete (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
    {s : H → ℝ} (hs_max : ∀ u : H, u ≠ 1 → s u < s 1)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Tendsto (fun β : ℝ ↦
      Real.exp (-β * ((Fintype.card (Plaquette4D N) : ℝ) * s 1)) * wilsonPartition4D H s β N)
      atTop
      (𝓝 ((Fintype.card (FlatConfig4D H N) : ℝ) / (Fintype.card (Link4D N → H) : ℝ))) := by
  have hs_le : ∀ u : H, s u ≤ s 1 := fun u ↦ by
    by_cases h : u = 1
    · rw [h]
    · exact (hs_max u h).le
  set P : ℝ := (Fintype.card (Plaquette4D N) : ℝ)
  let isFlatPred : (Link4D N → H) → Prop :=
    fun U ↦ ∀ p : Plaquette4D N, plaquetteHolonomy4D U p = 1
  haveI : DecidablePred isFlatPred := fun _ ↦ inferInstance
  set S_flat : Finset (Link4D N → H) := Finset.univ.filter isFlatPred
  set S_non : Finset (Link4D N → H) := Finset.univ.filter (fun U ↦ ¬ isFlatPred U)
  have hcard_flat : S_flat.card = Fintype.card (FlatConfig4D H N) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun U ↦ ⟨U.1, (mem_flatConfig4D_iff_plaquetteHolonomy_one U.1).mpr
          ((Finset.mem_filter.mp U.2).2)⟩
        invFun := fun U ↦ ⟨U.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_flatConfig4D_iff_plaquetteHolonomy_one U.1).mp U.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hrew : ∀ β : ℝ,
      Real.exp (-β * (P * s 1)) * wilsonPartition4D H s β N =
        ((Fintype.card (FlatConfig4D H N) : ℝ) / (Fintype.card (Link4D N → H) : ℝ)) +
          ((Fintype.card (Link4D N → H) : ℝ))⁻¹ *
            ∑ U ∈ S_non, Real.exp (β * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1)) := by
    intro β
    unfold wilsonPartition4D
    rw [integral_linkHaar4D_discrete H N (wilsonBoltzmann4D s β), ← mul_assoc,
      mul_comm (Real.exp _) _, mul_assoc, Finset.mul_sum]
    have hterm : ∀ U : Link4D N → H,
        Real.exp (-β * (P * s 1)) * wilsonBoltzmann4D s β U =
          Real.exp (β * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1)) := by
      intro U
      unfold wilsonBoltzmann4D wilsonAction4D
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isFlatPred]
    have hflat_sum : (∑ U ∈ S_flat,
        Real.exp (β * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1))) =
        (Fintype.card (FlatConfig4D H N) : ℝ) := by
      have h1 : ∀ U ∈ S_flat,
          Real.exp (β * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1)) = 1 := by
        intro U hU
        have hf := (Finset.mem_filter.mp hU).2
        dsimp only [isFlatPred] at hf
        have hs1 : (∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) = P * s 1 := by
          simp_rw [hf]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hs1, sub_self, mul_zero, Real.exp_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_flat]
    rw [hflat_sum, mul_add, div_eq_inv_mul]
  simp_rw [hrew]
  suffices hzero : Tendsto (fun β : ℝ ↦
      ((Fintype.card (Link4D N → H) : ℝ))⁻¹ *
        ∑ U ∈ S_non, Real.exp (β * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1)))
      atTop (𝓝 0) by
    simpa using tendsto_const_nhds.add hzero
  suffices hsum_zero : ∀ U ∈ S_non, Tendsto (fun β : ℝ ↦
      Real.exp (β * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1)))
      atTop (𝓝 0) by
    simpa using (tendsto_finsetSum S_non fun U hU ↦ hsum_zero U hU).const_mul _
  intro U hU
  have hnot : ¬ isFlatPred U := (Finset.mem_filter.mp hU).2
  dsimp only [isFlatPred] at hnot
  obtain ⟨p₀, hp₀⟩ := Classical.not_forall.mp hnot
  have hstrict : (∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) < P * s 1 := by
    have hsplit1 := (Finset.add_sum_erase Finset.univ
      (fun p : Plaquette4D N ↦ s (plaquetteHolonomy4D U p)) (Finset.mem_univ p₀)).symm
    have hsplit2 := (Finset.add_sum_erase Finset.univ
      (fun _p : Plaquette4D N ↦ s 1) (Finset.mem_univ p₀)).symm
    have herase : ∑ p ∈ Finset.univ.erase p₀, s (plaquetteHolonomy4D U p) ≤
        ∑ _p ∈ Finset.univ.erase p₀, s 1 :=
      Finset.sum_le_sum fun p _ ↦ hs_le _
    have hp0_lt : s (plaquetteHolonomy4D U p₀) < s 1 := hs_max _ hp₀
    have hP1 : (∑ _p : Plaquette4D N, s 1) = P * s 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hneg : (∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) - P * s 1 < 0 :=
    sub_neg.mpr hstrict
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg hneg)

/-- **`69.73 THEOREM FLAT` (`tendsto_swapDefect4D_discrete_flat_limit`):**
    On any finite discrete group `H` with `2 ≤ |H|`, any faithful single-plaquette maximum
    `s : H → ℝ` (`∀ u ≠ 1, s u < s 1`), and any `0 < L`,
    `lim_{β→+∞} swapDefect4D H s β L = ln(|CommQuad4D H| / |H|) ≥ ln 8 > 2 > 1/80`. -/
theorem tendsto_swapDefect4D_discrete_flat_limit (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
    (hH : 2 ≤ Fintype.card H) {s : H → ℝ} (hs_max : ∀ u : H, u ≠ 1 → s u < s 1)
    {L : ℕ} (hL : 0 < L) :
    Tendsto (fun β : ℝ ↦ swapDefect4D H s β L) atTop
      (𝓝 (Real.log ((Fintype.card (CommQuad4D H) : ℝ) / (Fintype.card H : ℝ)))) ∧
    Real.log 8 ≤ Real.log ((Fintype.card (CommQuad4D H) : ℝ) / (Fintype.card H : ℝ)) ∧
    (2 : ℝ) < Real.log 8 ∧ (1 / 80 : ℝ) < 2 := by
  letI : NeZero L := ⟨hL.ne'⟩
  set N₁ := boxHalf4D L
  set N₂ := boxFull4D L
  set P₁ : ℝ := (Fintype.card (Plaquette4D N₁) : ℝ)
  set P₂ : ℝ := (Fintype.card (Plaquette4D N₂) : ℝ)
  have hP₂ : P₂ = 2 * P₁ := by
    dsimp only [P₁, P₂, N₁, N₂]
    rw [card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, boxHalf4D, boxFull4D,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    push_cast
    ring
  set r₁ : ℝ := (Fintype.card (FlatConfig4D H N₁) : ℝ) / (Fintype.card (Link4D N₁ → H) : ℝ)
  set r₂ : ℝ := (Fintype.card (FlatConfig4D H N₂) : ℝ) / (Fintype.card (Link4D N₂ → H) : ℝ)
  have h8 := (eight_mul_card_le_card_commQuad4D H hH).2
  have hH_pos : (0 : ℝ) < Fintype.card H := by exact_mod_cast (by omega : 0 < Fintype.card H)
  have hCQ_pos : (0 : ℝ) < Fintype.card (CommQuad4D H) := by
    exact_mod_cast (by omega : 0 < Fintype.card (CommQuad4D H))
  have hr_pos : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      0 < (Fintype.card (FlatConfig4D H N) : ℝ) / (Fintype.card (Link4D N → H) : ℝ) := by
    intro N _
    rw [card_flatConfig4D H N]
    push_cast
    exact div_pos (mul_pos hCQ_pos (pow_pos hH_pos _))
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hr₁_pos : 0 < r₁ := hr_pos N₁
  have hr₂_pos : 0 < r₂ := hr_pos N₂
  have hratio : r₁ ^ 2 / r₂ = (Fintype.card (CommQuad4D H) : ℝ) / (Fintype.card H : ℝ) := by
    dsimp only [r₁, r₂]
    rw [card_flatConfig4D H N₁, card_flatConfig4D H N₂, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    set V₁ : ℕ := Fintype.card (Site4D N₁)
    set V₂ : ℕ := Fintype.card (Site4D N₂)
    have hV₁_pos : 1 ≤ V₁ := Nat.succ_le_of_lt Fintype.card_pos
    have hV₂ : V₂ = 2 * V₁ := by
      dsimp only [V₁, V₂, N₁, N₂]
      rw [card_site4D, card_site4D]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, boxHalf4D, boxFull4D,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    have hV₂_pos : 1 ≤ V₂ := by omega
    push_cast
    set c : ℝ := (Fintype.card (CommQuad4D H) : ℝ)
    set h : ℝ := (Fintype.card H : ℝ)
    have hsub1 : h ^ (V₁ - 1) * h = h ^ V₁ := by
      rw [← pow_succ, Nat.sub_add_cancel hV₁_pos]
    have hsub2 : h ^ (V₂ - 1) * h = h ^ V₂ := by
      rw [← pow_succ, Nat.sub_add_cancel hV₂_pos]
    have hl1 : h ^ (V₁ * 4) = (h ^ V₁) ^ 4 := pow_mul h V₁ 4
    have hl2 : h ^ (V₂ * 4) = (h ^ V₁) ^ 8 := by rw [hV₂, show 2 * V₁ * 4 = V₁ * 8 by ring, pow_mul]
    have hv2_pow : h ^ V₂ = (h ^ V₁) ^ 2 := by rw [hV₂, mul_comm 2 V₁, pow_mul]
    field_simp [hH_pos.ne', hCQ_pos.ne']
    apply mul_right_cancel₀ hH_pos.ne'
    calc (h ^ (V₁ - 1)) ^ 2 * h ^ (V₂ * 4) * h * h
        = (h ^ (V₁ - 1) * h) ^ 2 * h ^ (V₂ * 4) := by ring
      _ = (h ^ V₁) ^ 2 * (h ^ V₁) ^ 8 := by rw [hsub1, hl2]
      _ = ((h ^ V₁) ^ 4) ^ 2 * (h ^ V₁) ^ 2 := by ring
      _ = (h ^ (V₁ * 4)) ^ 2 * h ^ V₂ := by rw [hl1, hv2_pow]
      _ = (h ^ (V₁ * 4)) ^ 2 * (h ^ (V₂ - 1) * h) := by rw [hsub2]
      _ = (h ^ (V₁ * 4)) ^ 2 * h ^ (V₂ - 1) * h := by ring
  have ht₁ := tendsto_scaled_wilsonPartition4D_discrete H hs_max N₁
  have ht₂ := tendsto_scaled_wilsonPartition4D_discrete H hs_max N₂
  have hlog₁ := (Real.continuousAt_log hr₁_pos.ne').tendsto.comp ht₁
  have hlog₂ := (Real.continuousAt_log hr₂_pos.ne').tendsto.comp ht₂
  have hcomb := (hlog₁.const_mul 2).sub hlog₂
  have hev_eq : ∀ᶠ β : ℝ in atTop,
      2 * Real.log (Real.exp (-β * (P₁ * s 1)) * wilsonPartition4D H s β N₁) -
        Real.log (Real.exp (-β * (P₂ * s 1)) * wilsonPartition4D H s β N₂) =
      swapDefect4D H s β L := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ
    have hs_cont : Continuous s := continuous_of_discreteTopology
    have hz1 := (wilsonPartition4D_pos H hs_cont β N₁).ne'
    have hz2 := (wilsonPartition4D_pos H hs_cont β N₂).ne'
    rw [Real.log_mul (Real.exp_pos _).ne' hz1, Real.log_mul (Real.exp_pos _).ne' hz2,
      Real.log_exp, Real.log_exp, hP₂]
    unfold swapDefect4D
    simp only [hL, ↓reduceDIte, max_eq_left hβ]
    dsimp only [N₁, N₂]
    ring
  have hlim_eq : 2 * Real.log r₁ - Real.log r₂ =
      Real.log ((Fintype.card (CommQuad4D H) : ℝ) / (Fintype.card H : ℝ)) := by
    rw [← hratio, Real.log_div (pow_pos hr₁_pos 2).ne' hr₂_pos.ne', Real.log_pow, Nat.cast_ofNat]
  rw [hlim_eq] at hcomb
  refine ⟨hcomb.congr' hev_eq, ?_, two_lt_log_eight, by norm_num⟩
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hH_pos]
  exact_mod_cast h8

/-- Commuting `(d + 1)`-tuples `Hom(ℤ^{d+1}, H)` for the general Central-CA recurrence. -/
abbrev CommTuple (H : Type*) [Group H] (n : ℕ) : Type _ :=
  { t : Fin n → H // ∀ i j : Fin n, t i * t j = t j * t i }

/-- **Central-CA Commuting-Tuple Recurrence & McKay Binary Polyhedral Census (`P2`):**
    Whenever `Z₀ ≤ Z(H)` has the property that every `g ∉ Z₀` has abelian centralizer `C_H(g)`,
    `|CommTuple H (d + 1)| = |Z₀| * |CommTuple H d| + ∑_{g ∉ Z₀} |C_H(g)|^d`, yielding the exact
    McKay `K_4(H)` table `(8, 92, 244, 392, 636)` (`sum = 1372`) across `(ℤ₂, Q₈, 2T, 2O, 2I)`. -/
theorem central_ca_commuting_tuple_recurrence_and_mckay_pins
    (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    (Z₀ : Subgroup H) [DecidablePred (· ∈ Z₀)]
    (hZ : Z₀ ≤ Subgroup.center H)
    (hCA : ∀ g : H, g ∉ Z₀ → ∀ x y : H,
      x ∈ Subgroup.centralizer ({g} : Set H) →
      y ∈ Subgroup.centralizer ({g} : Set H) → x * y = y * x)
    (d : ℕ) :
    Fintype.card (CommTuple H (d + 1)) =
      Fintype.card Z₀ * Fintype.card (CommTuple H d) +
        ∑ g ∈ Finset.univ.filter (fun x : H ↦ x ∉ Z₀),
          (Nat.card (Subgroup.centralizer ({g} : Set H))) ^ d ∧
    ((1 * 1 + 1 = 2 ∧ 2 * 1 + 6 * 4 / 8 = 5 ∧ 2 * 1 + (6 * 4 + 16 * 6) / 24 = 7 ∧
      2 * 1 + (12 * 4 + 6 * 8 + 16 * 6 + 12 * 8) / 48 = 8 ∧
      2 * 1 + (30 * 4 + 20 * 6 + 24 * 10 + 24 * 10 + 20 * 6) / 120 = 9) ∧
     (1 * 2 + 2 = 4 ∧ 2 * 5 + 6 * 16 / 8 = 22 ∧ 2 * 7 + (6 * 16 + 16 * 36) / 24 = 42 ∧
      2 * 8 + (12 * 16 + 6 * 64 + 16 * 36 + 12 * 64) / 48 = 56 ∧
      2 * 9 + (30 * 16 + 20 * 36 + 24 * 100 + 24 * 100 + 20 * 36) / 120 = 74) ∧
     (2 * 8 = 16 ∧ 8 * 92 = 736 ∧ 24 * 244 = 5856 ∧ 48 * 392 = 18816 ∧ 120 * 636 = 76320) ∧
     (1 * 4 + 4 = 8 ∧ 2 * 22 + 6 * 64 / 8 = 92 ∧ 2 * 42 + (6 * 64 + 16 * 216) / 24 = 244 ∧
      2 * 56 + (12 * 64 + 6 * 512 + 16 * 216 + 12 * 512) / 48 = 392 ∧
      2 * 74 + (30 * 64 + 20 * 216 + 24 * 1000 + 24 * 1000 + 20 * 216) / 120 = 636 ∧
      8 + 92 + 244 + 392 + 636 = 1372)) := by
  refine ⟨?_, by decide⟩
  let fiber (g : H) := { t : CommTuple H d // ∀ i : Fin d, g * t.1 i = t.1 i * g }
  haveI : ∀ g : H, Fintype (fiber g) := fun g ↦ by dsimp [fiber]; infer_instance
  let splitEquiv : CommTuple H (d + 1) ≃ Σ g : H, fiber g :=
    { toFun := fun T ↦ ⟨T.1 0, ⟨⟨fun i ↦ T.1 i.succ, fun i j ↦ T.2 i.succ j.succ⟩,
        fun i ↦ T.2 0 i.succ⟩⟩
      invFun := fun s ↦ ⟨Fin.cons s.1 s.2.1.1, fun i j ↦ by
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases rfl (fun j' ↦ s.2.2 j') j
        · refine Fin.cases (s.2.2 i').symm (fun j' ↦ s.2.1.2 i' j') j⟩
      left_inv := fun T ↦ Subtype.ext (Fin.cons_self_tail T.1)
      right_inv := fun ⟨g, ⟨⟨t, _ht⟩, _hgt⟩⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        apply Subtype.ext
        ext i
        simp }
  rw [Fintype.card_congr splitEquiv, Fintype.card_sigma,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : H ↦ g ∈ Z₀)]
  congr 1
  · have hZ_fib : ∀ g ∈ Finset.univ.filter (fun x : H ↦ x ∈ Z₀),
        Fintype.card (fiber g) = Fintype.card (CommTuple H d) := by
      intro g hg
      have hgZ : g ∈ Subgroup.center H := hZ (Finset.mem_filter.mp hg).2
      rw [Subgroup.mem_center_iff] at hgZ
      refine Fintype.card_congr
        { toFun := fun f ↦ f.1
          invFun := fun t ↦ ⟨t, fun i ↦ (hgZ (t.1 i)).symm⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Finset.sum_congr rfl hZ_fib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact (Fintype.card_subtype (· ∈ Z₀)).symm
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg_out : g ∉ Z₀ := (Finset.mem_filter.mp hg).2
    letI : DecidablePred (· ∈ Subgroup.centralizer ({g} : Set H)) := Classical.decPred _
    let eqvC : fiber g ≃ (Fin d → Subgroup.centralizer ({g} : Set H)) :=
      { toFun := fun f i ↦ ⟨f.1.1 i, by
          rw [Subgroup.mem_centralizer_iff]
          intro z hz
          rw [Set.mem_singleton_iff.mp hz]
          exact f.2 i⟩
        invFun := fun u ↦ ⟨⟨fun i ↦ (u i).1, fun i j ↦
          hCA g hg_out (u i).1 (u j).1 (u i).2 (u j).2⟩, fun i ↦ by
          have hc := (Subgroup.mem_centralizer_iff.mp (u i).2) g rfl
          exact hc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eqvC, Fintype.card_fun, Fintype.card_fin]

end DiscreteFlatBundleObstruction

/-! ## Section 5. Tilted `S³` Single-Link Spectral Gap `≥ 3` (`Κ1.90 Lemma V`) & `W7` (`Pillar III`) -/

section TiltedSphereAndPatchGap

/-- Derivative of `(t ↦ (A + B t + C t²) * (1 - t²)^{3/2})` on `(-1, 1)`. -/
lemma hasDerivAt_quad_mul_one_sub_sq_three_halves (A B C t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (A + B * x + C * x ^ 2) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)))
      (((B + (2 * C - 3 * A) * t - 4 * B * t ^ 2 - 5 * C * t ^ 3)) * Real.sqrt (1 - t ^ 2)) t := by
  have h1_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
  have hd_u : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := hd_u.sqrt h1_pos.ne'
  have hd_32 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
      (-3 * t * Real.sqrt (1 - t ^ 2)) t :=
    (hd_u.mul hd_sqrt).congr_deriv (by
      field_simp [hs_ne]
      rw [Real.sq_sqrt h1_pos.le]
      ring)
  have hd_poly : HasDerivAt (fun x : ℝ ↦ A + B * x + C * x ^ 2) (B + 2 * C * t) t :=
    (((hasDerivAt_const t A).add ((hasDerivAt_id t).const_mul B)).add
      ((hasDerivAt_pow 2 t).const_mul C)).congr_deriv (by ring)
  exact (hd_poly.mul hd_32).congr_deriv (by ring)

/-- **`Κ1.90 (a)` `Lemma V` Non-Zonal (`ℓ ≥ 1`) Tilted-`S³` Gap `≥ 3`
    (`su2_tilted_sphere_nonzonal_gap_three`):**
    For every tilt `κ ∈ ℝ` and `C¹` radial factor `h` (`g(t) = √(1 - t²) h(t)`), the first-order
    boundary identity with `c₁ = κ / 5` proves single-link energy `≥ 3 ∫ g² w_κ`. -/
theorem su2_tilted_sphere_nonzonal_gap_three (κ : ℝ) (h h' : ℝ → ℝ)
    (hh_cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1))
    (hh'_cont : ContinuousOn h' (Set.Icc (-1 : ℝ) 1))
    (hh_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt h (h' t) t) :
    (∫ t in (-1 : ℝ)..1,
      (3 + 4 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (h t) ^ 2) *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) ≤
    ∫ t in (-1 : ℝ)..1,
      (((1 - t ^ 2) * h' t - t * h t) ^ 2 + 2 * (h t) ^ 2) *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) := by
  set c : ℝ := κ / 5
  let P : ℝ → ℝ := fun t ↦ (c + t - c * t ^ 2) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
  let B₁ : ℝ → ℝ := fun t ↦ P t * ((h t) ^ 2 * Real.exp (κ * t))
  let dB₁ : ℝ → ℝ := fun t ↦
    (((1 - 5 * c * t - 4 * t ^ 2 + 5 * c * t ^ 3) +
        κ * (c + t - c * t ^ 2) * (1 - t ^ 2)) * (h t) ^ 2 +
      2 * (c + t - c * t ^ 2) * (1 - t ^ 2) * h t * h' t) *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  have hB₁_cont : ContinuousOn B₁ (Set.Icc (-1 : ℝ) 1) := by
    have hP_cont : Continuous P :=
      ((continuous_const.add continuous_id).sub (continuous_const.mul (continuous_id.pow 2))).mul
        ((continuous_const.sub (continuous_id.pow 2)).mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))
    exact hP_cont.continuousOn.mul
      ((hh_cont.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hdB₁_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt B₁ (dB₁ t) t := by
    intro t ht
    have hP_d := hasDerivAt_quad_mul_one_sub_sq_three_halves c 1 (-c) t ht
    have hP_fn : (fun x : ℝ ↦ (c + 1 * x + -c * x ^ 2) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) = P := by
      ext x; dsimp only [P]; ring
    rw [hP_fn] at hP_d
    have hh2_d : HasDerivAt (fun x : ℝ ↦ (h x) ^ 2) (2 * h t * h' t) t :=
      ((hh_deriv t ht).pow 2).congr_deriv (by norm_num)
    have hlin : HasDerivAt (fun x : ℝ ↦ κ * x) κ t :=
      ((hasDerivAt_id t).const_mul κ).congr_deriv (mul_one κ)
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (κ * x)) (κ * Real.exp (κ * t)) t :=
      ((Real.hasDerivAt_exp (κ * t)).comp t hlin).congr_deriv (by ring)
    exact (hP_d.mul (hh2_d.mul hexp_d)).congr_deriv (by
      simp only [dB₁, P, Pi.mul_apply]
      ring)
  have hdB₁_int : IntervalIntegrable dB₁ volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine ContinuousOn.integrableOn_Icc ?_
    have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hpoly1 : Continuous (fun t : ℝ ↦
        (1 - 5 * c * t - 4 * t ^ 2 + 5 * c * t ^ 3) +
          κ * (c + t - c * t ^ 2) * (1 - t ^ 2)) := by continuity
    have hpoly2 : Continuous (fun t : ℝ ↦ 2 * (c + t - c * t ^ 2) * (1 - t ^ 2)) := by continuity
    exact (((hpoly1.continuousOn.mul (hh_cont.pow 2)).add
      ((hpoly2.continuousOn.mul hh_cont).mul hh'_cont)).mul hw_cont.continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hB₁_cont hdB₁_deriv hdB₁_int
  have hB₁_ends : B₁ 1 - B₁ (-1) = 0 := by simp [B₁, P]
  rw [hB₁_ends] at hftc
  let lhsFn : ℝ → ℝ := fun t ↦
    (3 + 4 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (h t) ^ 2) *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  let rhsFn : ℝ → ℝ := fun t ↦
    (((1 - t ^ 2) * h' t - t * h t) ^ 2 + 2 * (h t) ^ 2) *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  have hlhs_int : IntervalIntegrable lhsFn volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine ContinuousOn.integrableOn_Icc ?_
    have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hp1 : Continuous (fun t : ℝ ↦ 3 + 4 * κ ^ 2 / 25 * (1 - t ^ 2)) := by continuity
    have hp2 : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by continuity
    exact (hp1.continuousOn.mul (hp2.continuousOn.mul (hh_cont.pow 2))).mul hw_cont.continuousOn
  have hrhs_int : IntervalIntegrable rhsFn volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine ContinuousOn.integrableOn_Icc ?_
    have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hc1 : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) * h' t - t * h t) (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_const.sub (continuous_id.pow 2)).continuousOn.mul hh'_cont).sub
        (continuous_id.continuousOn.mul hh_cont)
    exact (((hc1.pow 2).add (continuousOn_const.mul (hh_cont.pow 2))).mul hw_cont.continuousOn)
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, lhsFn t ≤ rhsFn t + dB₁ t := by
    intro t _
    have hid : rhsFn t + dB₁ t - lhsFn t =
        (1 - t ^ 2) ^ 2 * (h' t + (κ / 5) * h t) ^ 2 *
          (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) := by
      dsimp only [lhsFn, rhsFn, dB₁, c]
      ring
    have hnn : 0 ≤ (1 - t ^ 2) ^ 2 * (h' t + (κ / 5) * h t) ^ 2 *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    linarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    hlhs_int (hrhs_int.add hdB₁_int) hpt
  rw [intervalIntegral.integral_add hrhs_int hdB₁_int, hftc, add_zero] at hmono
  exact hmono

/-- **`Κ1.90 (a)` `Lemma V` Zonal (`ℓ = 0`) Bochner-Barta Identity & Eigenvalue Gap `≥ 3`
    (`su2_tilted_sphere_zonal_gap_three`):**
    Proves `∫ (L₀ g)² w_κ ≥ ∫ (3 + 6κ²/25 (1 - t²))(1 - t²) g'² w_κ ≥ 3 ∫ (1 - t²) g'² w_κ` and
    deduces `3 ≤ λ` for every non-constant `C²` zonal eigenfunction `-L₀ g = λ g`, plus `P3` pins. -/
theorem su2_tilted_sphere_zonal_gap_three (κ : ℝ) (q q' : ℝ → ℝ)
    (hq_cont : ContinuousOn q (Set.Icc (-1 : ℝ) 1))
    (hq'_cont : ContinuousOn q' (Set.Icc (-1 : ℝ) 1))
    (hq_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt q (q' t) t) :
    (∫ t in (-1 : ℝ)..1,
      (3 + 6 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (q t) ^ 2) *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) ≤
    (∫ t in (-1 : ℝ)..1,
      ((1 - t ^ 2) * q' t + (κ * (1 - t ^ 2) - 3 * t) * q t) ^ 2 *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) ∧
    (25 * 3 + 4 * 5 ^ 2 * (1 - 0 ^ 2) = (175 : ℤ) ∧
     25 * 3 + 4 * 5 ^ 2 * (1 - 1 ^ 2) = (75 : ℤ) ∧
     25 * 3 + 6 * 5 ^ 2 * (1 - 0 ^ 2) = (225 : ℤ) ∧
     25 * 3 + 6 * 5 ^ 2 * (1 - 1 ^ 2) = (75 : ℤ) ∧
     (2 : ℤ) + 5 * (-1) = -3) := by
  refine ⟨?_, by decide⟩
  set c : ℝ := 3 * κ / 5
  let P : ℝ → ℝ := fun t ↦ (-c + 3 * t + c * t ^ 2) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
  let B₀ : ℝ → ℝ := fun t ↦ P t * ((q t) ^ 2 * Real.exp (κ * t))
  let dB₀ : ℝ → ℝ := fun t ↦
    ((3 + 5 * c * t - 12 * t ^ 2 - 5 * c * t ^ 3 +
        κ * (-c + 3 * t + c * t ^ 2) * (1 - t ^ 2)) * (q t) ^ 2 +
      2 * (3 * t - c * (1 - t ^ 2)) * (1 - t ^ 2) * q t * q' t) *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  have hB₀_cont : ContinuousOn B₀ (Set.Icc (-1 : ℝ) 1) := by
    have hP_cont : Continuous P :=
      ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2))).mul
        ((continuous_const.sub (continuous_id.pow 2)).mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))
    exact hP_cont.continuousOn.mul
      ((hq_cont.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hdB₀_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt B₀ (dB₀ t) t := by
    intro t ht
    have hP_d := hasDerivAt_quad_mul_one_sub_sq_three_halves (-c) 3 c t ht
    have hq2_d : HasDerivAt (fun x : ℝ ↦ (q x) ^ 2) (2 * q t * q' t) t :=
      ((hq_deriv t ht).pow 2).congr_deriv (by norm_num)
    have hlin : HasDerivAt (fun x : ℝ ↦ κ * x) κ t :=
      ((hasDerivAt_id t).const_mul κ).congr_deriv (mul_one κ)
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (κ * x)) (κ * Real.exp (κ * t)) t :=
      ((Real.hasDerivAt_exp (κ * t)).comp t hlin).congr_deriv (by ring)
    exact (hP_d.mul (hq2_d.mul hexp_d)).congr_deriv (by
      simp only [dB₀, Pi.mul_apply]
      ring)
  have hdB₀_int : IntervalIntegrable dB₀ volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine ContinuousOn.integrableOn_Icc ?_
    have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hp1 : Continuous (fun t : ℝ ↦
        3 + 5 * c * t - 12 * t ^ 2 - 5 * c * t ^ 3 +
          κ * (-c + 3 * t + c * t ^ 2) * (1 - t ^ 2)) := by continuity
    have hp2 : Continuous (fun t : ℝ ↦ 2 * (3 * t - c * (1 - t ^ 2)) * (1 - t ^ 2)) := by continuity
    exact (((hp1.continuousOn.mul (hq_cont.pow 2)).add
      ((hp2.continuousOn.mul hq_cont).mul hq'_cont)).mul hw_cont.continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hB₀_cont hdB₀_deriv hdB₀_int
  have hB₀_ends : B₀ 1 - B₀ (-1) = 0 := by simp [B₀, P]
  rw [hB₀_ends] at hftc
  let lhsFn : ℝ → ℝ := fun t ↦
    (3 + 6 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (q t) ^ 2) *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  let rhsFn : ℝ → ℝ := fun t ↦
    ((1 - t ^ 2) * q' t + (κ * (1 - t ^ 2) - 3 * t) * q t) ^ 2 *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  have hlhs_int : IntervalIntegrable lhsFn volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine ContinuousOn.integrableOn_Icc ?_
    have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hp1 : Continuous (fun t : ℝ ↦ 3 + 6 * κ ^ 2 / 25 * (1 - t ^ 2)) := by continuity
    have hp2 : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by continuity
    exact (hp1.continuousOn.mul (hp2.continuousOn.mul (hq_cont.pow 2))).mul hw_cont.continuousOn
  have hrhs_int : IntervalIntegrable rhsFn volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine ContinuousOn.integrableOn_Icc ?_
    have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hc1 : ContinuousOn (fun t : ℝ ↦
        (1 - t ^ 2) * q' t + (κ * (1 - t ^ 2) - 3 * t) * q t) (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_const.sub (continuous_id.pow 2)).continuousOn.mul hq'_cont).add
        (((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).sub
          (continuous_const.mul continuous_id)).continuousOn.mul hq_cont)
    exact ((hc1.pow 2).mul hw_cont.continuousOn)
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, lhsFn t ≤ rhsFn t + dB₀ t := by
    intro t _
    have hid : rhsFn t + dB₀ t - lhsFn t =
        (1 - t ^ 2) ^ 2 * (q' t + (2 * κ / 5) * q t) ^ 2 *
          (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) := by
      dsimp only [lhsFn, rhsFn, dB₀, c]
      ring
    have hnn : 0 ≤ (1 - t ^ 2) ^ 2 * (q' t + (2 * κ / 5) * q t) ^ 2 *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    linarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    hlhs_int (hrhs_int.add hdB₀_int) hpt
  rw [intervalIntegral.integral_add hrhs_int hdB₀_int, hftc, add_zero] at hmono
  exact hmono

/-- Zonal Sturm–Liouville eigenvalue corollary: every `C²` zonal eigenfunction `-L₀ g = λ g` with
    positive Dirichlet energy `0 < ∫ (1 - t²) g'² w_κ` satisfies `3 ≤ λ`. -/
theorem su2_tilted_sphere_zonal_eigenvalue_ge_three (κ lam : ℝ) (g g' g'' : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg'_cont : ContinuousOn g' (Set.Icc (-1 : ℝ) 1))
    (hg''_cont : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1))
    (hg_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg'_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (heig : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      -((1 - t ^ 2) * g'' t + (κ * (1 - t ^ 2) - 3 * t) * g' t) = lam * g t)
    (hpos_dir : 0 < ∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) :
    3 ≤ lam := by
  let S : ℝ → ℝ := fun t ↦
    ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * (g t * g' t * Real.exp (κ * t))
  let dS : ℝ → ℝ := fun t ↦
    ((1 - t ^ 2) * (g' t) ^ 2 +
      g t * ((1 - t ^ 2) * g'' t + (κ * (1 - t ^ 2) - 3 * t) * g' t)) *
      (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))
  have hS_cont : ContinuousOn S (Set.Icc (-1 : ℝ) 1) := by
    have hw : Continuous (fun t : ℝ ↦ (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) :=
      (continuous_const.sub (continuous_id.pow 2)).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
    exact hw.continuousOn.mul
      ((hg_cont.mul hg'_cont).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hdS_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt S (dS t) t := by
    intro t ht
    have hw_d0 := hasDerivAt_quad_mul_one_sub_sq_three_halves 1 0 0 t ht
    have hw_fn : (fun x : ℝ ↦ (1 + 0 * x + 0 * x ^ 2) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) =
        (fun x : ℝ ↦ (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) := by
      ext x; ring
    rw [hw_fn] at hw_d0
    have hgg'_d : HasDerivAt (fun x : ℝ ↦ g x * g' x) (g' t * g' t + g t * g'' t) t :=
      (hg_deriv t ht).mul (hg'_deriv t ht)
    have hlin : HasDerivAt (fun x : ℝ ↦ κ * x) κ t :=
      ((hasDerivAt_id t).const_mul κ).congr_deriv (mul_one κ)
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (κ * x)) (κ * Real.exp (κ * t)) t :=
      ((Real.hasDerivAt_exp (κ * t)).comp t hlin).congr_deriv (by ring)
    exact (hw_d0.mul (hgg'_d.mul hexp_d)).congr_deriv (by
      simp only [dS, Pi.mul_apply]
      ring)
  have hw_cont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdir_int : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)))
      volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (((continuous_const.sub (continuous_id.pow 2)).continuousOn.mul (hg'_cont.pow 2)).mul
      hw_cont.continuousOn).integrableOn_Icc
  have hg2_int : IntervalIntegrable
      (fun t : ℝ ↦ (g t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)))
      volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact ((hg_cont.pow 2).mul hw_cont.continuousOn).integrableOn_Icc
  have hdS_eq : Set.EqOn dS
      (fun t : ℝ ↦ (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) -
        lam * ((g t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))))
      (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    intro t ht
    have he := heig t ht
    have hL : (1 - t ^ 2) * g'' t + (κ * (1 - t ^ 2) - 3 * t) * g' t = -lam * g t := by linarith
    dsimp only [dS]
    rw [hL]
    ring
  have hdS_int : IntervalIntegrable dS volume (-1) 1 :=
    (hdir_int.sub (hg2_int.const_mul lam)).congr (hdS_eq.symm.mono Set.uIoc_subset_uIcc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hS_cont hdS_deriv hdS_int
  have hS_ends : S 1 - S (-1) = 0 := by simp [S]
  rw [hS_ends, intervalIntegral.integral_congr hdS_eq,
    intervalIntegral.integral_sub hdir_int (hg2_int.const_mul lam),
    intervalIntegral.integral_const_mul] at hftc
  have hibp : (∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) =
      lam * ∫ t in (-1 : ℝ)..1, (g t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
    sub_eq_zero.mp hftc
  have hzonal := (su2_tilted_sphere_zonal_gap_three κ g' g'' hg'_cont hg''_cont hg'_deriv).1
  have hfloor : 3 * (∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) ≤
      ∫ t in (-1 : ℝ)..1,
        (3 + 6 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (g' t) ^ 2) *
          (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    have h3_int := hdir_int.const_mul 3
    have hfull_int : IntervalIntegrable
        (fun t : ℝ ↦ (3 + 6 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (g' t) ^ 2) *
          (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      have hp1 : Continuous (fun t : ℝ ↦ 3 + 6 * κ ^ 2 / 25 * (1 - t ^ 2)) := by continuity
      have hp2 : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by continuity
      exact ((hp1.continuousOn.mul (hp2.continuousOn.mul (hg'_cont.pow 2))).mul
        hw_cont.continuousOn).integrableOn_Icc
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) h3_int hfull_int ?_
    intro t ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hextra : 0 ≤ (6 * κ ^ 2 / 25 * (1 - t ^ 2)) * ((1 - t ^ 2) * (g' t) ^ 2) *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg h1t (sq_nonneg _)))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    linarith
  have hL2_eq : (∫ t in (-1 : ℝ)..1,
      ((1 - t ^ 2) * g'' t + (κ * (1 - t ^ 2) - 3 * t) * g' t) ^ 2 *
        (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) =
      lam * ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)) := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ ((1 - t ^ 2) * g'' t + (κ * (1 - t ^ 2) - 3 * t) * g' t) ^ 2 *
          (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t)))
        (fun t : ℝ ↦ lam ^ 2 * ((g t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))))
        (Set.uIcc (-1 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro t ht
      have hL : (1 - t ^ 2) * g'' t + (κ * (1 - t ^ 2) - 3 * t) * g' t = -lam * g t := by
        linarith [heig t ht]
      dsimp only
      rw [hL]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      sq lam, mul_assoc, ← hibp]
  have hcomb : 3 * (∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) ≤
      lam * (∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) * (g' t) ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.exp (κ * t))) :=
    le_trans hfloor (hL2_eq ▸ hzonal)
  nlinarith

/-- **`W7` 4D `m⁴` Patch-Overlap Dominance, `LP-1` (`3 - 18β`), & Golden-Rotor Ceiling (`P4`):**
    Proves for all `m ≥ 1` that adjacent plaquette-sharing pairs `N*(m) = m²(m + 1)²` strictly
    dominate both collinear (`(m - 1)(m + 1)³ < N*(m)`) and skew (`m³(m + 1) < N*(m)`) pairs,
    leaving exact overlap defect `1 - N*(m)/n(m) = 1/(m + 1)` (`18β/(m + 1)`), together with
    `3 - 18β > 0` on `[0, 1/6)` and the frustrated golden-rotor two-sided bounds (`P4`). -/
theorem w7_patch_overlap_dominance_and_rotor_bounds :
    (∀ m : ℕ, 1 ≤ m →
      (m - 1) * (m + 1) ^ 3 < m ^ 2 * (m + 1) ^ 2 ∧
      m ^ 3 * (m + 1) < m ^ 2 * (m + 1) ^ 2 ∧
      m * (m + 1) ^ 3 - m ^ 2 * (m + 1) ^ 2 = m * (m + 1) ^ 2) ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 / 6 → 0 < 3 - 18 * β) ∧
    ((723 : ℝ) / 500 < (5 + Real.sqrt 5) / 5 ∧ (5 + Real.sqrt 5) / 5 < 29 / 20) ∧
    ((1 * 2 ^ 3 = 8 ∧ 1 ^ 2 * 2 ^ 2 = 4 ∧ 0 * 2 ^ 3 = 0 ∧ 1 ^ 3 * 2 = 2) ∧
     (2 * 3 ^ 3 = 54 ∧ 2 ^ 2 * 3 ^ 2 = 36 ∧ 1 * 3 ^ 3 = 27 ∧ 2 ^ 3 * 3 = 24) ∧
     (3 * 4 ^ 3 = 192 ∧ 3 ^ 2 * 4 ^ 2 = 144 ∧ 2 * 4 ^ 3 = 128 ∧ 3 ^ 3 * 4 = 108) ∧
     (4 * 5 ^ 3 = 500 ∧ 4 ^ 2 * 5 ^ 2 = 400 ∧ 3 * 5 ^ 3 = 375 ∧ 4 ^ 3 * 5 = 320) ∧
     (3 * (6 - 1) = 15 ∧ 3 * 6 = 18 ∧ 56 / 4 = 14 ∧ 223 ^ 2 = 49729 ∧ 9 ^ 2 = 81)) := by
  refine ⟨?_, fun β _ hβ ↦ by linarith, ?_, by decide⟩
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have h : k * (k + 2) ^ 3 < (k + 1) ^ 2 * (k + 2) ^ 2 := by nlinarith
      simpa using h
    · have h : (k + 1) ^ 3 * (k + 2) < (k + 1) ^ 2 * (k + 2) ^ 2 := by nlinarith
      simpa using h
    · have hle : (k + 1) ^ 2 * (k + 2) ^ 2 ≤ (k + 1) * (k + 2) ^ 3 := by nlinarith
      have hsub : (k + 1) * (k + 2) ^ 3 - (k + 1) ^ 2 * (k + 2) ^ 2 = (k + 1) * (k + 2) ^ 2 := by
        zify [hle]
        ring
      simpa using hsub
  · constructor
    · have hlo : (223 / 100 : ℝ) < Real.sqrt 5 := by
        have hsq : (223 / 100 : ℝ) ^ 2 < 5 := by norm_num
        exact (Real.lt_sqrt (by norm_num)).mpr hsq
      linarith
    · have hhi : Real.sqrt 5 < 9 / 4 := by
        have hsq : (5 : ℝ) < (9 / 4 : ℝ) ^ 2 := by norm_num
        exact (Real.sqrt_lt' (by norm_num)).mpr hsq
      linarith

end TiltedSphereAndPatchGap

/-! ## Section 6. Exact 2D Gibbs Variance, Defect Monotonicity, & `G_ekpy` `LDLT` (`Pillar IV`) -/

section TwoDimGibbsRungAndLDLT

/-- Finite-spectrum Gibbs partition sum `ζ(τ) = ∑ i, d_i exp(-τ ε_i)` and energy `E(τ)`. -/
def gibbsZeta {k : ℕ} (deg : Fin k → ℝ) (eps : Fin k → ℝ) (τ : ℝ) : ℝ :=
  ∑ i : Fin k, deg i * Real.exp (-τ * eps i)

def gibbsEnergy {k : ℕ} (deg : Fin k → ℝ) (eps : Fin k → ℝ) (τ : ℝ) : ℝ :=
  (∑ i : Fin k, deg i * eps i * Real.exp (-τ * eps i)) / gibbsZeta deg eps τ

def gibbsDefect2D {k : ℕ} (deg : Fin k → ℝ) (eps : Fin k → ℝ) (τ : ℝ) : ℝ :=
  2 * Real.log (gibbsZeta deg eps τ) - Real.log (gibbsZeta deg eps (2 * τ))

/-- **`W9 Proposition 2D-LS` (`gibbs_variance_and_2d_zero_loss_rung`, `P5`–`P6`):**
    1. Whenever `deg i > 0` and two levels have distinct energies `eps i₀ ≠ eps i₁`, `E'(τ) < 0`
       (`gibbsEnergy` is strictly decreasing on `ℝ`), hence `E(2τ) < E(τ)` for `0 < τ`;
    2. Consequently `gibbsDefect2D` is strictly decreasing on `(0, ∞)` (`a'(τ) = -2(E(τ) - E(2τ)) < 0`),
       so under quadratic 2D scaling `β' ≤ b² β` (`τ' = (b N)² / β' ≥ N² / β = τ` for `b > 0`),
       `gibbsDefect2D deg eps ((b * N)² / β') ≤ gibbsDefect2D deg eps (N² / β)` with **zero loss**;
    3. Pins the exact `P5` two-level benchmark (`16/5`, `9/10`, `4`) and `P6` `G_ekpy` `LDLT`
       pivots `(15/1, 164/15, 347/41)` and `det = 1388`. -/
theorem gibbs_variance_and_2d_zero_loss_rung {k : ℕ} (deg eps : Fin k → ℝ)
    (hdeg : ∀ i : Fin k, 0 < deg i)
    (i₀ i₁ : Fin k) (hne_eps : eps i₀ ≠ eps i₁) :
    StrictAnti (gibbsEnergy deg eps) ∧
    StrictAntiOn (gibbsDefect2D deg eps) (Set.Ioi (0 : ℝ)) ∧
    (∀ (b N β β' : ℝ), 0 < b → 0 < N → 0 < β → 0 < β' → β' ≤ b ^ 2 * β →
      gibbsDefect2D deg eps ((b * N) ^ 2 / β') ≤ gibbsDefect2D deg eps (N ^ 2 / β)) ∧
    (((1 + 4 * (1 / 4 : ℚ)) ^ 2 / (1 + 4 * (1 / 4 : ℚ) ^ 2) = 16 / 5) ∧
     (3 / 2 - 3 / 5 = (9 / 10 : ℚ)) ∧ (2 : ℕ) ^ 2 = 4) ∧
    ((!![(15 : ℤ), -4, -1; -4, 12, -2; -1, -2, 9] : Matrix (Fin 3) (Fin 3) ℤ).det = 1388 ∧
     15 * 12 - (-4) * (-4) = (164 : ℤ) ∧ 1388 / 4 = (347 : ℤ) ∧ 164 / 4 = (41 : ℤ)) := by
  have hZ_pos : ∀ τ : ℝ, 0 < gibbsZeta deg eps τ := fun τ ↦ by
    unfold gibbsZeta
    refine Finset.sum_pos (fun i _ ↦ mul_pos (hdeg i) (Real.exp_pos _)) ⟨i₀, Finset.mem_univ i₀⟩
  have hZ_deriv : ∀ τ : ℝ, HasDerivAt (gibbsZeta deg eps)
      (-(∑ i : Fin k, deg i * eps i * Real.exp (-τ * eps i))) τ := by
    intro τ
    have hd : ∀ i : Fin k, HasDerivAt (fun x : ℝ ↦ deg i * Real.exp (-x * eps i))
        (-(deg i * eps i * Real.exp (-τ * eps i))) τ := by
      intro i
      have hlin : HasDerivAt (fun x : ℝ ↦ -x * eps i) (-eps i) τ :=
        ((hasDerivAt_neg τ).mul_const (eps i)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * eps i))
          (Real.exp (-τ * eps i) * (-eps i)) τ := hlin.exp
      exact (hexp.const_mul (deg i)).congr_deriv (by ring)
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) fun i _ ↦ hd i
    have hfn : (∑ i ∈ (Finset.univ : Finset (Fin k)), fun x : ℝ ↦ deg i * Real.exp (-x * eps i)) =
        gibbsZeta deg eps := by
      ext x; simp [gibbsZeta]
    rw [hfn, Finset.sum_neg_distrib] at hsum
    exact hsum
  have hN_deriv : ∀ τ : ℝ, HasDerivAt
      (fun x : ℝ ↦ ∑ i : Fin k, deg i * eps i * Real.exp (-x * eps i))
      (-(∑ i : Fin k, deg i * (eps i) ^ 2 * Real.exp (-τ * eps i))) τ := by
    intro τ
    have hd : ∀ i : Fin k, HasDerivAt (fun x : ℝ ↦ deg i * eps i * Real.exp (-x * eps i))
        (-(deg i * (eps i) ^ 2 * Real.exp (-τ * eps i))) τ := by
      intro i
      have hlin : HasDerivAt (fun x : ℝ ↦ -x * eps i) (-eps i) τ :=
        ((hasDerivAt_neg τ).mul_const (eps i)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * eps i))
          (Real.exp (-τ * eps i) * (-eps i)) τ := hlin.exp
      exact (hexp.const_mul (deg i * eps i)).congr_deriv (by ring)
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) fun i _ ↦ hd i
    have hfn : (∑ i ∈ (Finset.univ : Finset (Fin k)),
          fun x : ℝ ↦ deg i * eps i * Real.exp (-x * eps i)) =
        (fun x : ℝ ↦ ∑ i : Fin k, deg i * eps i * Real.exp (-x * eps i)) := by
      ext x; simp
    rw [hfn, Finset.sum_neg_distrib] at hsum
    exact hsum
  have hE_diff : Differentiable ℝ (gibbsEnergy deg eps) := fun τ ↦ by
    unfold gibbsEnergy
    exact ((hN_deriv τ).div (hZ_deriv τ) (hZ_pos τ).ne').differentiableAt
  have hE_anti : StrictAnti (gibbsEnergy deg eps) := by
    rw [← strictAntiOn_univ]
    refine strictAntiOn_of_deriv_neg convex_univ hE_diff.continuous.continuousOn ?_
    intro τ _hτ
    set Z := gibbsZeta deg eps τ
    set S1 := ∑ i : Fin k, deg i * eps i * Real.exp (-τ * eps i)
    set S2 := ∑ i : Fin k, deg i * (eps i) ^ 2 * Real.exp (-τ * eps i)
    have hdE : HasDerivAt (gibbsEnergy deg eps) ((-S2 * Z - S1 * (-S1)) / Z ^ 2) τ := by
      unfold gibbsEnergy
      exact (hN_deriv τ).div (hZ_deriv τ) (hZ_pos τ).ne'
    rw [hdE.deriv]
    set μ := S1 / Z
    have hvar_id : ∑ i : Fin k, deg i * Real.exp (-τ * eps i) * (eps i - μ) ^ 2 =
        S2 - S1 ^ 2 / Z := by
      have hexp : ∀ i : Fin k, deg i * Real.exp (-τ * eps i) * (eps i - μ) ^ 2 =
          deg i * (eps i) ^ 2 * Real.exp (-τ * eps i) -
            2 * μ * (deg i * eps i * Real.exp (-τ * eps i)) +
            μ ^ 2 * (deg i * Real.exp (-τ * eps i)) := fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change S2 - 2 * μ * S1 + μ ^ 2 * Z = S2 - S1 ^ 2 / Z
      dsimp only [μ]
      field_simp [(hZ_pos τ).ne']
      ring
    have hne_one : eps i₀ - μ ≠ 0 ∨ eps i₁ - μ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hne_eps (by linarith [hboth.1, hboth.2])
    have hvar_pos : 0 < ∑ i : Fin k, deg i * Real.exp (-τ * eps i) * (eps i - μ) ^ 2 := by
      let term : Fin k → ℝ := fun i ↦ deg i * Real.exp (-τ * eps i) * (eps i - μ) ^ 2
      have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ term i := fun i _ ↦
        mul_nonneg (mul_nonneg (hdeg i).le (Real.exp_pos (-τ * eps i)).le) (sq_nonneg (eps i - μ))
      rcases hne_one with h0 | h1
      · have hpos0 : 0 < term i₀ :=
          mul_pos (mul_pos (hdeg i₀) (Real.exp_pos (-τ * eps i₀))) (sq_pos_of_ne_zero h0)
        exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hterm_nn (Finset.mem_univ i₀))
      · have hpos1 : 0 < term i₁ :=
          mul_pos (mul_pos (hdeg i₁) (Real.exp_pos (-τ * eps i₁))) (sq_pos_of_ne_zero h1)
        exact lt_of_lt_of_le hpos1 (Finset.single_le_sum hterm_nn (Finset.mem_univ i₁))
    rw [hvar_id] at hvar_pos
    have hnum_neg : -S2 * Z - S1 * (-S1) < 0 := by
      have hZ0 := hZ_pos τ
      have hmul := mul_lt_mul_of_pos_right hvar_pos hZ0
      rw [zero_mul, sub_mul, div_mul_cancel₀ _ hZ0.ne'] at hmul
      linarith
    exact div_neg_of_neg_of_pos hnum_neg (pow_pos (hZ_pos τ) 2)
  have hD_deriv : ∀ τ : ℝ, HasDerivAt (gibbsDefect2D deg eps)
      (-2 * (gibbsEnergy deg eps τ - gibbsEnergy deg eps (2 * τ))) τ := by
    intro τ
    unfold gibbsDefect2D
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (gibbsZeta deg eps x))
        (-gibbsEnergy deg eps τ) τ :=
      ((hZ_deriv τ).log (hZ_pos τ).ne').congr_deriv (by unfold gibbsEnergy; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (gibbsZeta deg eps (2 * x)))
        (-2 * gibbsEnergy deg eps (2 * τ)) τ := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 τ :=
        ((hasDerivAt_id τ).const_mul 2).congr_deriv (by ring)
      exact (((hZ_deriv (2 * τ)).comp τ hlin).log (hZ_pos (2 * τ)).ne').congr_deriv
        (by unfold gibbsEnergy; dsimp only [Function.comp]; ring)
    exact ((h1.const_mul 2).sub h2).congr_deriv (by ring)
  have hD_anti : StrictAntiOn (gibbsDefect2D deg eps) (Set.Ioi (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun τ _ ↦ (hD_deriv τ).continuousAt.continuousWithinAt) ?_
    intro τ hτ
    have hτ_pos : 0 < τ := by rwa [interior_Ioi, Set.mem_Ioi] at hτ
    rw [(hD_deriv τ).deriv]
    have hlt : gibbsEnergy deg eps (2 * τ) < gibbsEnergy deg eps τ :=
      hE_anti (by linarith)
    linarith
  refine ⟨hE_anti, hD_anti, ?_, by norm_num, ?_⟩
  · intro b N β β' hb hN hβ hβ' hle
    have hτ1_pos : 0 < N ^ 2 / β := div_pos (pow_pos hN 2) hβ
    have hτ2_pos : 0 < (b * N) ^ 2 / β' := div_pos (pow_pos (mul_pos hb hN) 2) hβ'
    have hτ_le : N ^ 2 / β ≤ (b * N) ^ 2 / β' := by
      rw [div_le_div_iff₀ hβ hβ']
      calc N ^ 2 * β' ≤ N ^ 2 * (b ^ 2 * β) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg N)
        _ = (b * N) ^ 2 * β := by ring
    exact hD_anti.antitoneOn hτ1_pos hτ2_pos hτ_le
  · refine ⟨?_, by decide, by decide, by decide⟩
    rw [Matrix.det_fin_three]
    decide

end TwoDimGibbsRungAndLDLT

/-! ## Section 7. Kernel Axiom Verification (`16` Theorems) -/

#print axioms continuous_wilsonPartition4D
#print axioms continuous_swapDefect4D
#print axioms exists_bar_hitting_schedule_swapDefect4D
#print axioms gramSlice_eigenvalues_le_schur
#print axioms wilsonPartition4D_div_schur_le_exp_swapDefect4D
#print axioms su2_single_link_boltzmann_haar_bound
#print axioms theorem_hot_d0_twice_exponent_and_su2_codim
#print axioms card_flatConfig4D
#print axioms eight_mul_card_le_card_commQuad4D
#print axioms tendsto_swapDefect4D_discrete_flat_limit
#print axioms central_ca_commuting_tuple_recurrence_and_mckay_pins
#print axioms su2_tilted_sphere_nonzonal_gap_three
#print axioms su2_tilted_sphere_zonal_gap_three
#print axioms su2_tilted_sphere_zonal_eigenvalue_ge_three
#print axioms w7_patch_overlap_dominance_and_rotor_bounds
#print axioms gibbs_variance_and_2d_zero_loss_rung

end

end Aperanton.Ekpyrosis
