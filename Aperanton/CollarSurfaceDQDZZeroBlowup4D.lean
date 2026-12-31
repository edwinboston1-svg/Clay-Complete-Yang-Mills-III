/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.PeterWeylCompletenessSU2
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Codimension-1 Collar-Surface Cardinality, Non-Positive `DQDZ` Zero-Blowup Telescoping, and
UV-Schedule `hsite_diff_uv` / Asymptotic-Freedom / All-Arity `latticeSchwinger` Discharge
(`Aperanton.CollarSurfaceDQDZZeroBlowup4D`, `CSDZ1`–`CSDZ5`)

Closes the remaining weld across `Wall-5 §§39–42` (`LCCB`, `DQDZ`, `ALCC`, `CBPR`) using
**`HEAD`-only imports**:

1. **Section 1 (`CSDZ1` — Sharp Codimension-1 `O(R³)` Surface Bound on `plaqDistShell`):**
   - `plaqDistShell_surface_card_le_cubic` (zero open hypotheses): upgrades `QCCD3a`'s volumetric
     `6 * n * (2 * R + 1) ^ 4 = O(R⁴)` bound on `plaqDistShell M x R` (`Plaquette4D (cube4 M)`) to
     the sharp codimension-1 3D collar-boundary surface bound
     `(plaqDistShell M x R).card ≤ 48 * n * (2 * R + 1) ^ 3 ≤ 1296 * n * R ^ 3` (`1 ≤ R`), proves
     every `p ∈ plaqDistShell M x R` has `R ≤ torusInfDist M (x i) p.1` for all `i : Fin n`, and
     proves non-emptiness `1 ≤ (plaqDistShell M (fun _ : Fin 1 ↦ 0) R).card` whenever `1 ≤ R` and
     `2 * R < M`.
2. **Section 2 (`CSDZ2` — All-`N` `SU(N) → PSU(N)` Non-Positive Quadratic Deficit, Directional
   Blow-Up Foil, Constant-Shift Invariance, & Zero-Blowup Denominator Floor):**
   - `sun_psun_shifted_plaq_step_nonpos_and_foil`, `csdzGibbs_shift_invariance`,
     `csdzGibbs_nonpos_step_floor_and_l2`, `csdzGibbsExpect_wilson_eq_ymExpect4D`, and
     `csdzGibbs_wilson_eq_siteCorr` (zero open hypotheses): prove the exact
     all-`N` (`N : ℕ`, `0 < β_G`, `Δβ : ℝ`) `SUNGroup N` completion-of-the-square identity
     `Δ̃_p(u) = -(β_G * (t + Δβ / (2 * β_G)) ^ 2 + β_G * b ^ 2) ≤ 0`, `0 < exp(Δ̃_p) ≤ 1`,
     `|exp(Δ̃_p) - 1| ≤ min 1 (-Δ̃_p)`, the `u = sun2NegOne = -I₂` directional foil
     (`exp(-16 β_G) ≤ 1` vs reverse `exp(+16 β_G) → +∞`), exact constant-shift invariance
     `H ↦ H + c` of `csdzGibbsExpect`/`csdzGibbsCentered`/`csdzGibbsCov`, exact definitional
     identity with `ymExpect4D` / `rescaledCubeField` / `faithfulRescaledCubeField` / `siteCorr`,
     and the non-positive step denominator floor `exp(-δ_step) * (1 - p_lf) ≤ E_H[exp(Δ)] ≤ 1`.
3. **Section 3 (`CSDZ3` — Spatial Collar-Covariance Zero-Blowup Telescope, `n = 2` & All-Arity):**
   - Cures `DQDZ3`'s UV-divergent Cauchy–Schwarz bound (`√E[Φ₀²] √E[Φ₁²] ~ a_m⁻⁸ ~ R_m⁺⁸` under
     `canonicalCubeScale`) by combining `CSDZ1` (`K ≤ 1296 * n * R ^ 3`) and `CSDZ2`'s denominator
     floor `0 < m₀ ≤ E_{H_r}[exp(Δ_r)]` with spatial collar-anchor covariance decay:
     - `collar_plaqShell_zeroBlowup_twoPoint_le` (`CSDZ3a`): proves
       `|E_{H_K}[Φ_K 0 * Φ_K 1] - E_{H_0}[Φ_0 0 * Φ_0 1]| ≤
         2592 * C_tri / (m₀ * R * β_G) + 2592 * C_1pt ^ 2 / (m₀ ^ 2 * R ^ 5 * β_G ^ 2)`.
     - `collar_plaqShell_zeroBlowup_allArity_le` (`CSDZ3b`): proves for arbitrary arity `n : ℕ`
       `|E_{H_K}[∏_i Φ_K i] - E_{H_0}[∏_i Φ_0 i]| ≤
         1296 * n * (C_prod + n * C_1pt * M_mix) / (m₀ * R * β_G)`.
4. **Section 4 (`CSDZ4` — Canonical UV Collar Schedule `uvCollarRadius` & Rate-Zero Limit):**
   - `uvCollarRadius_tendsto_and_rate_zero` (zero open hypotheses): for
     `R_m = ⌊δ_s / (8 * twoLoopSpacing ℓ_conf M₁ m)⌋`, proves eventually `1 ≤ R_m`,
     `δ_s / (16 * a_m) ≤ R_m ≤ δ_s / (8 * a_m)`, `4 * R_m < twoLoopTorusSide M₁ K m` (strictly
     contractible on `cube4 M_m`), pairwise collar disjointness
     `2 * R_m + 2 ≤ torusInfDist M_m (σ i) (σ j)` on `offDiagShell4D n δ_s ∩ ballN n r_UV`, and
     `C₁ / (R_m * β_G m) + C₂ / (R_m ^ 5 * (β_G m) ^ 2) + C_span * exp(-κ * R_m) → 0`.
5. **Section 5 (`CSDZ5` — End-to-End `hsite_diff_uv`, Short-Distance AF, & All-Arity UV-Ball
   `latticeSchwinger` Discharge):**
   - `hsite_diff_uv_and_af_of_collar_dqdz_2pt` (`CSDZ5a`) and
     `allArity_schwinger_uvBall_of_collar_dqdz` (`CSDZ5b`).

## What this file does not prove (`Law 51`, `Reading Log §§62.62–62.80`)
- `W = 0` on 4-torus shell counting, completion of the square, Lindeberg product telescoping, and
  elementary filter limits.
- `CSDZ5a` and `CSDZ5b` take the exterior spanning-collar localization bound and per-plaquette
  connected collar covariance decay `≤ C / (R_m ^ 4 * β_G m)` along the hybrid collar steps `H_r`
  (`0 ≤ r < K_m`) as explicit typed hypotheses; they do not prove unconditional 4D non-abelian
  hybrid-collar clustering on `linkHaar4D`.
- `(UNB)` is not proved. `52.8(2)` and `52.8(3)` (`52.5`) are not proved.
  `CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not
  proved. Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.CollarSurfaceDQDZZeroBlowup4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PeterWeylSU2
open Aperanton.CarrierSmallBallRate4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

noncomputable section

/-! ## Section 1 (`CSDZ1`): Sharp Codimension-1 `O(R³)` Surface Bound on `plaqDistShell` -/

/-- **`CSDZ1` (`plaqDistShell_surface_card_le_cubic` — zero open hypotheses):**
    Upgrades `QCCD3a`'s `6 * n * (2 * R + 1) ^ 4` bound on `plaqDistShell M x R` to the sharp
    codimension-1 3D collar-surface bound:
    1. Every `p ∈ plaqDistShell M x R` lies at `ℓ^∞` torus distance `≥ R` from all `x i`;
    2. `(plaqDistShell M x R).card ≤ 48 * n * (2 * R + 1) ^ 3` (independent of torus side `M`);
    3. For `1 ≤ R`, `(plaqDistShell M x R).card ≤ 1296 * n * R ^ 3`;
    4. Non-emptiness witness: for `1 ≤ R` and `2 * R < M`,
       `1 ≤ (plaqDistShell M (fun _ : Fin 1 ↦ 0) R).card`. -/
theorem plaqDistShell_surface_card_le_cubic :
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (R : ℕ)
      (p : Plaquette4D (cube4 M)),
      p ∈ plaqDistShell M x R → ∀ i : Fin n, R ≤ torusInfDist M (x i) p.1) ∧
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (R : ℕ),
      (plaqDistShell M x R).card ≤ 48 * n * (2 * R + 1) ^ 3) ∧
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) {R : ℕ},
      1 ≤ R → (plaqDistShell M x R).card ≤ 1296 * n * R ^ 3) ∧
    (∀ {M R : ℕ} [NeZero M], 1 ≤ R → 2 * R < M →
      1 ≤ (plaqDistShell M (fun _ : Fin 1 ↦ (0 : Site4D (cube4 M))) R).card) := by
  have hdist_ge : ∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (R : ℕ)
      (p : Plaquette4D (cube4 M)),
      p ∈ plaqDistShell M x R → ∀ i : Fin n, R ≤ torusInfDist M (x i) p.1 := by
    intro n M _ x R p hp i
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    unfold plaqDistShell at hp
    simp only [hn, ↓reduceIte, Finset.mem_filter] at hp
    have hmin := hp.2
    unfold plaqMinSiteDist at hmin
    simp only [hn, ↓reduceDIte] at hmin
    rw [← hmin]
    exact Finset.inf'_le (fun j : Fin n ↦ torusInfDist M (x j) p.1) (Finset.mem_univ i)
  have hcard_tight : ∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (R : ℕ),
      (plaqDistShell M x R).card ≤ 48 * n * (2 * R + 1) ^ 3 := by
    intro n M _ x R
    classical
    unfold plaqDistShell
    split_ifs with hn
    · let faceCoord : ∀ {N_μ : ℕ}, ZMod N_μ → Bool → ZMod N_μ := fun {N_μ} z₀ b ↦
        if b then z₀ + (R : ZMod N_μ) else z₀ - (R : ZMod N_μ)
      let stepCoord : ∀ {N_μ : ℕ}, ZMod N_μ → Fin (2 * R + 1) → ZMod N_μ := fun {N_μ} z₀ t ↦
        if t.1 ≤ R then z₀ + (t.1 : ZMod N_μ) else z₀ - ((t.1 - R : ℕ) : ZMod N_μ)
      let embedSite : Site4D (cube4 M) → Fin 4 → Bool → (Fin 3 → Fin (2 * R + 1)) →
          Site4D (cube4 M) := fun z₀ μ₀ b c ν ↦
        if _h1 : ν = μ₀ then faceCoord (z₀ ν) b
        else if _h2 : ν.1 < μ₀.1 then stepCoord (z₀ ν) (c ⟨ν.1, by omega⟩)
        else stepCoord (z₀ ν) (c ⟨ν.1 - 1, by omega⟩)
      let SurfParam :=
        {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin n × Fin 4 × Bool × (Fin 3 → Fin (2 * R + 1))
      let mkSurf : SurfParam → Plaquette4D (cube4 M) := fun ⟨pq, i, μ₀, b, c⟩ ↦
        (embedSite (x i) μ₀ b c, pq)
      have hsub : Finset.univ.filter (fun p ↦ plaqMinSiteDist M x p = R) ⊆
          Finset.univ.image mkSurf := by
        intro p hp
        have hmin_eq : plaqMinSiteDist M x p = R := (Finset.mem_filter.mp hp).2
        unfold plaqMinSiteDist at hmin_eq
        simp only [hn, ↓reduceDIte] at hmin_eq
        have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀_eq⟩ :=
          Finset.exists_mem_eq_inf' hne_fin (fun i : Fin n ↦ torusInfDist M (x i) p.1)
        rw [hmin_eq] at hi₀_eq
        let d : Fin 4 → ℕ := fun ν ↦ min ((x i₀ ν - p.1 ν).val) ((p.1 ν - x i₀ ν).val)
        have hd_le : ∀ ν : Fin 4, d ν ≤ R := fun ν ↦ by
          have hle : Finset.univ.sup d ≤ R := by
            change torusInfDist M (x i₀) p.1 ≤ R
            omega
          exact (Finset.le_sup (f := d) (Finset.mem_univ ν)).trans hle
        have hR_le_max : R ≤ max (max (d 0) (d 1)) (max (d 2) (d 3)) := by
          have hsup_ge : R ≤ Finset.univ.sup d := by
            change R ≤ torusInfDist M (x i₀) p.1
            omega
          refine hsup_ge.trans (Finset.sup_le fun ν _ ↦ ?_)
          match ν with
          | 0 => exact (le_max_left _ _).trans (le_max_left _ _)
          | 1 => exact (le_max_right _ _).trans (le_max_left _ _)
          | 2 => exact (le_max_left _ _).trans (le_max_right _ _)
          | 3 => exact (le_max_right _ _).trans (le_max_right _ _)
        have hex_μ₀ : ∃ μ₀ : Fin 4, d μ₀ = R := by
          have h0 := hd_le 0; have h1 := hd_le 1; have h2 := hd_le 2; have h3 := hd_le 3
          have hor : d 0 = R ∨ d 1 = R ∨ d 2 = R ∨ d 3 = R := by omega
          rcases hor with h | h | h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        obtain ⟨μ₀, hμ₀⟩ := hex_μ₀
        have hex_b : ∃ b : Bool, faceCoord (x i₀ μ₀) b = p.1 μ₀ := by
          dsimp only [d] at hμ₀
          by_cases hb : (p.1 μ₀ - x i₀ μ₀).val ≤ (x i₀ μ₀ - p.1 μ₀).val
          · have hval : (p.1 μ₀ - x i₀ μ₀).val = R := by omega
            refine ⟨true, ?_⟩
            simp only [faceCoord, ↓reduceIte]
            rw [← hval, ZMod.natCast_zmod_val, add_sub_cancel]
          · have hval : (x i₀ μ₀ - p.1 μ₀).val = R := by omega
            refine ⟨false, ?_⟩
            simp only [faceCoord, Bool.false_eq_true, ↓reduceIte]
            rw [← hval, ZMod.natCast_zmod_val, sub_sub_cancel]
        obtain ⟨b, hb_eq⟩ := hex_b
        have hex_t : ∀ ν : Fin 4, ∃ t : Fin (2 * R + 1), stepCoord (x i₀ ν) t = p.1 ν :=
          fun ν ↦ by
            have hm : min ((x i₀ ν - p.1 ν).val) ((p.1 ν - x i₀ ν).val) ≤ R := hd_le ν
            by_cases hpos : (p.1 ν - x i₀ ν).val ≤ R
            · refine ⟨⟨(p.1 ν - x i₀ ν).val, by omega⟩, ?_⟩
              dsimp only [stepCoord]
              simp only [hpos, ↓reduceIte, ZMod.natCast_zmod_val, add_sub_cancel]
            · have hneg : (x i₀ ν - p.1 ν).val ≤ R := by omega
              have hne0 : (x i₀ ν - p.1 ν).val ≠ 0 := by
                intro h0
                have heq_z : x i₀ ν = p.1 ν := sub_eq_zero.mp (by
                  rw [← ZMod.natCast_zmod_val (x i₀ ν - p.1 ν), h0, Nat.cast_zero])
                rw [heq_z, sub_self, ZMod.val_zero] at hpos
                exact hpos (Nat.zero_le R)
              refine ⟨⟨R + (x i₀ ν - p.1 ν).val, by omega⟩, ?_⟩
              dsimp only [stepCoord]
              have hnot_le : ¬ R + (x i₀ ν - p.1 ν).val ≤ R := by omega
              have hsub_R : R + (x i₀ ν - p.1 ν).val - R = (x i₀ ν - p.1 ν).val := by omega
              simp only [hnot_le, ↓reduceIte, hsub_R, ZMod.natCast_zmod_val, sub_sub_cancel]
        choose t_fn ht_fn using hex_t
        let c_fn : Fin 3 → Fin (2 * R + 1) := fun k ↦
          if k.1 < μ₀.1 then t_fn ⟨k.1, by omega⟩ else t_fn ⟨k.1 + 1, by omega⟩
        refine Finset.mem_image.mpr ⟨(p.2, i₀, μ₀, b, c_fn), Finset.mem_univ _, ?_⟩
        rcases p with ⟨y, pq⟩
        dsimp only [mkSurf]
        congr 1
        funext ν
        dsimp only [embedSite]
        by_cases hν : ν = μ₀
        · subst hν; simp only [↓reduceDIte]; exact hb_eq
        · have hv_ne : ν.1 ≠ μ₀.1 := fun he ↦ hν (Fin.ext he)
          simp only [hν, ↓reduceDIte]
          by_cases hlt : ν.1 < μ₀.1
          · simp only [hlt, ↓reduceDIte, c_fn, ↓reduceIte]
            exact ht_fn ν
          · have hnot_lt : ¬ ν.1 - 1 < μ₀.1 := by omega
            have hidx : (⟨ν.1 - 1 + 1, by omega⟩ : Fin 4) = ν := Fin.ext (by dsimp; omega)
            simp only [hlt, ↓reduceDIte, c_fn, hnot_lt, ↓reduceIte, hidx]
            exact ht_fn ν
      have hcard_sp : Fintype.card SurfParam = 48 * n * (2 * R + 1) ^ 3 := by
        have hpl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
        dsimp only [SurfParam]
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, hpl,
          Finset.prod_const, Finset.card_univ]
        ring
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hcard_sp]))
    · have hn0 : n = 0 := by omega
      subst hn0; simp
  have hcard_cubic : ∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) {R : ℕ},
      1 ≤ R → (plaqDistShell M x R).card ≤ 1296 * n * R ^ 3 := by
    intro n M _ x R hR1
    have h2R1 : 2 * R + 1 ≤ 3 * R := by omega
    have hpow : (2 * R + 1) ^ 3 ≤ 27 * R ^ 3 :=
      calc (2 * R + 1) ^ 3 ≤ (3 * R) ^ 3 := Nat.pow_le_pow_left h2R1 3
        _ = 27 * R ^ 3 := by ring
    calc (plaqDistShell M x R).card
        ≤ 48 * n * (2 * R + 1) ^ 3 := hcard_tight x R
      _ ≤ 48 * n * (27 * R ^ 3) := Nat.mul_le_mul_left (48 * n) hpow
      _ = 1296 * n * R ^ 3 := by ring
  refine ⟨hdist_ge, hcard_tight, hcard_cubic, fun {M R} _ hR1 h2RM ↦ ?_⟩
  let x₀ : Fin 1 → Site4D (cube4 M) := fun _ ↦ 0
  let z_R : Site4D (cube4 M) := fun μ ↦ if μ = 0 then (R : ZMod M) else 0
  let p_R : Plaquette4D (cube4 M) := (z_R, ⟨(0, 1), by decide⟩)
  have hd0 : torusCoordDist M (0 : ZMod M) (R : ZMod M) = R := by
    unfold torusCoordDist
    have hv_pos : ((R : ZMod M) - 0).val = R := by
      rw [sub_zero]; exact ZMod.val_natCast_of_lt (by omega)
    have hsum0 : ((R + (M - R) : ℕ) : ZMod M) = 0 := by
      rw [Nat.add_sub_of_le (by omega), ZMod.natCast_self]
    push_cast at hsum0
    have hneg_eq : (0 : ZMod M) - (R : ZMod M) = ((M - R : ℕ) : ZMod M) := by
      calc (0 : ZMod M) - (R : ZMod M)
          = ((R : ZMod M) + ((M - R : ℕ) : ZMod M)) - (R : ZMod M) := by rw [hsum0]
        _ = ((M - R : ℕ) : ZMod M) := by ring
    have hv_neg : ((0 : ZMod M) - (R : ZMod M)).val = M - R := by
      rw [hneg_eq]; exact ZMod.val_natCast_of_lt (by omega)
    rw [hv_neg, hv_pos]
    omega
  have hinf : torusInfDist M (x₀ 0) p_R.1 = R := by
    apply le_antisymm
    · unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      dsimp only [x₀, p_R, z_R]
      change torusCoordDist M 0 (if μ = 0 then (R : ZMod M) else 0) ≤ R
      split_ifs with hμ
      · rw [hd0]
      · simp [torusCoordDist]
    · have hle := Finset.le_sup
        (f := fun μ : Fin 4 ↦ torusCoordDist M (x₀ 0 μ) (p_R.1 μ))
        (Finset.mem_univ (0 : Fin 4))
      dsimp only [x₀, p_R, z_R] at hle
      change torusCoordDist M 0 (if (0 : Fin 4) = 0 then (R : ZMod M) else 0) ≤
        torusInfDist M (x₀ 0) p_R.1 at hle
      simpa only [↓reduceIte, hd0] using hle
  have hmin : plaqMinSiteDist M x₀ p_R = R := by
    unfold plaqMinSiteDist
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    have hne1 : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' hne1 (fun i : Fin 1 ↦ torusInfDist M (x₀ i) p_R.1)
    fin_cases i₀
    exact hi₀.symm.trans hinf
  have hmem : p_R ∈ plaqDistShell M x₀ R := by
    classical
    unfold plaqDistShell
    simp only [Nat.zero_lt_one, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmin
  exact Finset.card_pos.mpr ⟨p_R, hmem⟩

/-! ## Section 2 (`CSDZ2`): Non-Positive `DQDZ` Deficit, Directional Foil, & Gibbs Floor -/

/-- Adjoint Wilson plaquette character `‖Tr u‖² - 1` on `SUNGroup N`. -/
def sunAdjointPlaqCSDZ (N : ℕ) (u : SUNGroup N) : ℝ :=
  ‖Matrix.trace u.1.1‖ ^ 2 - 1

/-- Unnormalized discrete Gibbs partition function `∫ ω, exp(H ω) ∂μ`. -/
def csdzGibbsPartition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (H ω) ∂μ

/-- Normalized discrete Gibbs expectation `(∫ ω, exp(H ω) * X ω ∂μ) / Z(H)`. -/
def csdzGibbsExpect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H X : Ω → ℝ) : ℝ :=
  (∫ ω, Real.exp (H ω) * X ω ∂μ) / csdzGibbsPartition μ H

/-- Step-adapted dynamically centered observable `Z_G * (O ω - E_H[O])`. -/
def csdzGibbsCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℝ) (Z_G : ℝ) (O : Ω → ℝ) (ω : Ω) : ℝ :=
  Z_G * (O ω - csdzGibbsExpect μ H O)

/-- Connected discrete Gibbs covariance `E_H[X * Y] - E_H[X] * E_H[Y]`. -/
def csdzGibbsCov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H X Y : Ω → ℝ) : ℝ :=
  csdzGibbsExpect μ H (fun ω ↦ X ω * Y ω) -
    csdzGibbsExpect μ H X * csdzGibbsExpect μ H Y

/-- Partial localized collar action `A_base ω + ∑ r ∈ range k, Δ r ω`. -/
def csdzStepAction {Ω : Type*} (A_base : Ω → ℝ) (Δ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  A_base ω + ∑ r ∈ Finset.range k, Δ r ω

private lemma csdz_const_m {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ) :
    AEStronglyMeasurable (fun _ : Ω ↦ c) μ :=
  aestronglyMeasurable_const

private lemma csdz_add_m {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω + g ω) μ :=
  hf.add hg

private lemma csdz_sub_m {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω - g ω) μ :=
  hf.sub hg

private lemma csdz_mul_m {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω * g ω) μ :=
  hf.mul hg

private lemma csdz_sq_m {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω ↦ f ω ^ 2) μ :=
  hf.pow 2

private lemma csdz_gibbs_pos_and_int {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) {B_H : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H) :
    0 < csdzGibbsPartition μ H ∧
    Integrable (fun ω ↦ Real.exp (H ω)) μ ∧
    ∀ {X : Ω → ℝ}, AEStronglyMeasurable X μ → ∀ {B_X : ℝ}, (∀ ω, |X ω| ≤ B_X) →
      Integrable (fun ω ↦ Real.exp (H ω) * X ω) μ := by
  have hint_exp : Integrable (fun ω ↦ Real.exp (H ω)) μ := by
    refine (integrable_const (Real.exp B_H)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hH_m) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hH_b ω))
  have hpos : 0 < csdzGibbsPartition μ H := by
    unfold csdzGibbsPartition
    have hlo : ∀ ω : Ω, Real.exp (-B_H) ≤ Real.exp (H ω) := fun ω ↦
      Real.exp_le_exp.mpr (by linarith [neg_le_abs (H ω), hH_b ω])
    have hm := integral_mono (integrable_const _) hint_exp hlo
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  refine ⟨hpos, hint_exp, fun {X} hX_m {B_X} hX_b ↦ ?_⟩
  refine (integrable_const (Real.exp B_H * max 0 B_X)).mono'
    (csdz_mul_m (Real.continuous_exp.comp_aestronglyMeasurable hH_m) hX_m)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hH_b ω)))
    ((hX_b ω).trans (le_max_right 0 B_X)) (abs_nonneg _) (Real.exp_pos _).le

private lemma csdz_expect_mono {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H X Y : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B_H B_X B_Y : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y)
    (hXY : ∀ ω, X ω ≤ Y ω) :
    csdzGibbsExpect μ H X ≤ csdzGibbsExpect μ H Y := by
  rcases csdz_gibbs_pos_and_int μ hH_m hH_b with ⟨hZ, _, hint⟩
  unfold csdzGibbsExpect
  exact div_le_div_of_nonneg_right
    (integral_mono (hint hX_m hX_b) (hint hY_m hY_b) fun ω ↦
      mul_le_mul_of_nonneg_left (hXY ω) (Real.exp_pos _).le) hZ.le

/-- Definitional identity equating `csdzGibbsExpect` on `wilsonAction4D` to `ymExpect4D`. -/
theorem csdzGibbsExpect_wilson_eq_ymExpect4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (F : (Link4D (cube4 M) → G) → ℝ) :
    csdzGibbsExpect (linkHaar4D G (cube4 M)) (wilsonAction4D s β) F =
      ymExpect4D G s β (cube4 M) F :=
  rfl

/-- Exact bridge equating `csdzGibbsExpect` of `csdzGibbsCentered` cube fields on `wilsonAction4D`
    to `siteCorr` of `faithfulRescaledCubeField`. -/
theorem csdzGibbs_wilson_eq_siteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β a : ℝ) {M : ℕ} [NeZero M]
    (n : ℕ) (y : SpacetimeN n) :
    let μ := linkHaar4D G (cube4 M)
    let H := wilsonAction4D F.wilsonPlaq β
    let σ : Fin n → Site4D (cube4 M) := fun i ↦ idxSite (cube4 M) (cellIdx a n y i)
    csdzGibbsExpect μ H (fun U ↦
      ∏ i : Fin n, csdzGibbsCentered μ H Z (plaqCubeCellField F.wilsonPlaq (σ i)) U) =
      siteCorr F.wilsonPlaq β (cube4 M) a
        (faithfulRescaledCubeField F Z β (cube4 M)) n y := by
  dsimp only
  unfold siteCorr siteCorrSites
  change csdzGibbsExpect (linkHaar4D G (cube4 M)) (wilsonAction4D F.wilsonPlaq β) _ =
    csdzGibbsExpect (linkHaar4D G (cube4 M)) (wilsonAction4D F.wilsonPlaq β) _
  congr 1
  funext U
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold csdzGibbsCentered faithfulRescaledCubeField aff fieldMean
  have hsh := ymExpect4D_site_const (G := G) (N := cube4 M) F.wilsonPlaq β
    (plaqCubeCellField F.wilsonPlaq) (plaqCubeCellField_shift F.wilsonPlaq)
    (idxSite (cube4 M) (cellIdx a n y i))
  change Z * (plaqCubeCellField F.wilsonPlaq _ U -
      ymExpect4D G F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq _)) =
    Z * (plaqCubeCellField F.wilsonPlaq _ U -
      ymExpect4D G F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq 0))
  rw [hsh]

/-- **`CSDZ2a` (`sun_psun_shifted_plaq_step_nonpos_and_foil` — zero open hypotheses):**
    1. Exact all-`N` `SU(N) → PSU(N)` constant-shifted quadratic-deficit identity `Δ̃_p(u) ≤ 0`,
       `0 < exp(Δ̃_p) ≤ 1`, and `|exp(Δ̃_p) - 1| ≤ min 1 (-Δ̃_p)` on `SUNGroup N`;
    2. Directional blow-up foil at `u = sun2NegOne = -I₂`: forward `SO(3) → SU(2)` evaluates to
       `-16 * β_G` (`exp(-16 * β_G) ≤ 1`), while reverse `exp(+16 * β_G)` diverges as `β_G → ∞`. -/
theorem sun_psun_shifted_plaq_step_nonpos_and_foil :
    (∀ (N : ℕ) {β_G : ℝ}, 0 < β_G → ∀ (Δβ : ℝ) (u : SUNGroup N),
      let t : ℝ := (N : ℝ) - (Matrix.trace u.1.1).re
      let b : ℝ := (Matrix.trace u.1.1).im
      let Δ_tilde : ℝ :=
        β_G * (((N : ℝ) ^ 2 - 1) - sunAdjointPlaqCSDZ N u) -
          (2 * (N : ℝ) * β_G + Δβ) * t - Δβ ^ 2 / (4 * β_G)
      Δ_tilde = -(β_G * (t + Δβ / (2 * β_G)) ^ 2 + β_G * b ^ 2) ∧
      Δ_tilde ≤ 0 ∧
      0 < Real.exp Δ_tilde ∧
      Real.exp Δ_tilde ≤ 1 ∧
      |Real.exp Δ_tilde - 1| ≤ min 1 (-Δ_tilde)) ∧
    (let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
     let L₃ := so3IsCompactConnectedSimpleLieGroup
     let Δ_fwd : ℝ → ℝ := fun β_G ↦
       β_G * (3 - L₃.carrier.wilsonPlaq (sun2ToSO3Group sun2NegOne)) -
         (4 * β_G) * (2 - F₂.wilsonPlaq sun2NegOne)
     (∀ β_G : ℝ, Δ_fwd β_G = -(16 * β_G)) ∧
     Tendsto (fun β_G : ℝ ↦ Real.exp (-Δ_fwd β_G)) atTop atTop) := by
  refine ⟨?_, ?_⟩
  · intro N β_G hβ_G Δβ u t b Δ_tilde
    have hnorm_sq : ‖Matrix.trace u.1.1‖ ^ 2 =
        (Matrix.trace u.1.1).re ^ 2 + (Matrix.trace u.1.1).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hΔ_eq : Δ_tilde = -(β_G * (t + Δβ / (2 * β_G)) ^ 2 + β_G * b ^ 2) := by
      dsimp only [Δ_tilde, sunAdjointPlaqCSDZ, t, b]
      rw [hnorm_sq]; field_simp [hβ_G.ne']; ring
    have hΔ_le : Δ_tilde ≤ 0 := by
      rw [hΔ_eq]
      linarith [mul_nonneg hβ_G.le (sq_nonneg (t + Δβ / (2 * β_G))),
        mul_nonneg hβ_G.le (sq_nonneg b)]
    have hexp_pos : 0 < Real.exp Δ_tilde := Real.exp_pos Δ_tilde
    have hexp_le1 : Real.exp Δ_tilde ≤ 1 := Real.exp_le_one_iff.mpr hΔ_le
    have habs_le : |Real.exp Δ_tilde - 1| ≤ min 1 (-Δ_tilde) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le1), neg_sub]
      exact le_min (by linarith) (by linarith [Real.add_one_le_exp Δ_tilde])
    exact ⟨hΔ_eq, hΔ_le, hexp_pos, hexp_le1, habs_le⟩
  · dsimp only
    have hsu2 : (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq sun2NegOne = -2 := by
      change (Matrix.trace sun2NegOne.1.1).re = -2
      have hmat : (sun2NegOne.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := su2NegOne_val
      rw [hmat, Matrix.trace_fin_two]; simp; norm_num
    have hker : sun2ToSO3Group sun2NegOne = 1 := by
      change su2ToSO3 su2NegOne = 1
      rw [← MonoidHom.mem_ker, su2ToSO3_ker_eq_center]
      exact (su2_mem_center_iff su2NegOne).mpr (Or.inr rfl)
    have hso3 : so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (sun2ToSO3Group sun2NegOne) = 3 := by
      rw [hker]
      change charPlaq (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.rep 1 = 3
      rw [charPlaq_one_dim]
      change ((3 : ℕ) : ℝ) = 3
      norm_num
    have hΔ : ∀ β_G : ℝ,
        β_G * (3 - so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (sun2ToSO3Group sun2NegOne)) -
          (4 * β_G) * (2 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq sun2NegOne) =
        -(16 * β_G) := fun β_G ↦ by
      rw [hso3, hsu2]; ring
    refine ⟨hΔ, ?_⟩
    have hfun : (fun β_G : ℝ ↦ Real.exp (-(
        β_G * (3 - so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (sun2ToSO3Group sun2NegOne)) -
          (4 * β_G) * (2 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq sun2NegOne)))) =
        fun β_G ↦ Real.exp (16 * β_G) := funext fun β_G ↦ by rw [hΔ β_G, neg_neg]
    rw [hfun]
    exact Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 16))

/-- **`CSDZ2b` (`csdzGibbs_shift_invariance` — zero open hypotheses):**
    Exact invariance of `csdzGibbsExpect`, `csdzGibbsCentered`, and `csdzGibbsCov` under arbitrary
    additive constant shifts `H ↦ H + c` of the action. -/
theorem csdzGibbs_shift_invariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ) (c : ℝ) (X Y : Ω → ℝ)
    (Z_G : ℝ) :
    csdzGibbsExpect μ (fun ω ↦ H ω + c) X = csdzGibbsExpect μ H X ∧
    csdzGibbsCentered μ (fun ω ↦ H ω + c) Z_G X = csdzGibbsCentered μ H Z_G X ∧
    csdzGibbsCov μ (fun ω ↦ H ω + c) X Y = csdzGibbsCov μ H X Y := by
  have hexp : ∀ F : Ω → ℝ,
      csdzGibbsExpect μ (fun ω ↦ H ω + c) F = csdzGibbsExpect μ H F := fun F ↦ by
    unfold csdzGibbsExpect csdzGibbsPartition
    have hnum : (fun ω ↦ Real.exp (H ω + c) * F ω) =
        fun ω ↦ Real.exp c * (Real.exp (H ω) * F ω) :=
      funext fun ω ↦ by rw [Real.exp_add]; ring
    have hden : (fun ω ↦ Real.exp (H ω + c)) = fun ω ↦ Real.exp c * Real.exp (H ω) :=
      funext fun ω ↦ by rw [Real.exp_add, mul_comm]
    rw [hnum, hden, integral_const_mul, integral_const_mul,
      mul_div_mul_left _ _ (Real.exp_pos c).ne']
  refine ⟨hexp X, ?_, ?_⟩
  · funext ω; unfold csdzGibbsCentered; rw [hexp X]
  · unfold csdzGibbsCov; rw [hexp, hexp X, hexp Y]

/-- **`CSDZ2c` (`csdzGibbs_nonpos_step_floor_and_l2` — zero open hypotheses):**
    For any non-positive step `Δ ≤ 0` with `-δ_step ≤ Δ` on `G_p`, proves `0 ≤ p_lf ≤ 1`,
    the zero-blowup denominator floor `exp(-δ_step) * (1 - p_lf) ≤ E_H[exp(Δ)] ≤ 1`, and
    `E_H[(exp(Δ) - 1) ^ 2] ≤ δ_step ^ 2 + p_lf`. -/
theorem csdzGibbs_nonpos_step_floor_and_l2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H Δ : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) (hΔ_m : AEStronglyMeasurable Δ μ)
    {B_H B_Δ : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H) (_hΔ_b : ∀ ω, |Δ ω| ≤ B_Δ)
    (hΔ_nonpos : ∀ ω, Δ ω ≤ 0)
    {G_p : Set Ω} (hG_m : MeasurableSet G_p)
    {δ_step : ℝ} (_hδ_nn : 0 ≤ δ_step) (hgood : ∀ ω ∈ G_p, -δ_step ≤ Δ ω) :
    let p_lf := csdzGibbsExpect μ H (G_pᶜ.indicator (fun _ ↦ (1 : ℝ)))
    let m_Δ := csdzGibbsExpect μ H (fun ω ↦ Real.exp (Δ ω))
    (0 ≤ p_lf ∧ p_lf ≤ 1) ∧
    (Real.exp (-δ_step) * (1 - p_lf) ≤ m_Δ ∧ m_Δ ≤ 1) ∧
    csdzGibbsExpect μ H (fun ω ↦ (Real.exp (Δ ω) - 1) ^ 2) ≤ δ_step ^ 2 + p_lf := by
  intro p_lf m_Δ
  rcases csdz_gibbs_pos_and_int μ hH_m hH_b with ⟨hZ, _, hint⟩
  have hind_m : AEStronglyMeasurable (G_pᶜ.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (csdz_const_m μ 1).indicator hG_m.compl
  have hind_b : ∀ ω, |G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun ω ↦ by
    by_cases h : ω ∈ G_pᶜ
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; norm_num
  have hexp_m : AEStronglyMeasurable (fun ω ↦ Real.exp (Δ ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hΔ_m
  have hexp_b : ∀ ω, |Real.exp (Δ ω)| ≤ 1 := fun ω ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (hΔ_nonpos ω)
  have hconst_eq : ∀ c : ℝ, csdzGibbsExpect μ H (fun _ ↦ c) = c := fun c ↦ by
    unfold csdzGibbsExpect
    have h1 : (∫ ω, Real.exp (H ω) * c ∂μ) = csdzGibbsPartition μ H * c := by
      rw [integral_mul_const]; rfl
    rw [h1, mul_div_cancel_left₀ c hZ.ne']
  have hp_nn : 0 ≤ p_lf := by
    have h := csdz_expect_mono μ hH_m (csdz_const_m μ 0) hind_m hH_b
      (B_X := 0) (fun _ ↦ by norm_num) hind_b fun ω ↦ by
        by_cases h : ω ∈ G_pᶜ
        · simpa only [Set.indicator_of_mem h] using (zero_le_one : (0 : ℝ) ≤ 1)
        · simp only [Set.indicator_of_notMem h, le_rfl]
    rw [hconst_eq 0] at h; exact h
  have hp_le1 : p_lf ≤ 1 := by
    have h := csdz_expect_mono μ hH_m hind_m (csdz_const_m μ 1) hH_b
      hind_b (B_Y := 1) (fun _ ↦ by norm_num) fun ω ↦ by
        by_cases h : ω ∈ G_pᶜ
        · simp only [Set.indicator_of_mem h, le_rfl]
        · simpa only [Set.indicator_of_notMem h] using (zero_le_one : (0 : ℝ) ≤ 1)
    rw [hconst_eq 1] at h; exact h
  have hm_le1 : m_Δ ≤ 1 := by
    have h := csdz_expect_mono μ hH_m hexp_m (csdz_const_m μ 1) hH_b
      hexp_b (B_Y := 1) (fun _ ↦ by norm_num) fun ω ↦ Real.exp_le_one_iff.mpr (hΔ_nonpos ω)
    rw [hconst_eq 1] at h; exact h
  have hm_floor : Real.exp (-δ_step) * (1 - p_lf) ≤ m_Δ := by
    have hpt : ∀ ω : Ω, Real.exp (-δ_step) * (1 - G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ≤
        Real.exp (Δ ω) := fun ω ↦ by
      by_cases h : ω ∈ G_p
      · have hc : ω ∉ G_pᶜ := by simp [h]
        rw [Set.indicator_of_notMem hc, sub_zero, mul_one]
        exact Real.exp_le_exp.mpr (hgood ω h)
      · have hc : ω ∈ G_pᶜ := h
        rw [Set.indicator_of_mem hc, sub_self, mul_zero]
        exact (Real.exp_pos _).le
    have hmono := csdz_expect_mono μ hH_m
      ((csdz_sub_m (csdz_const_m μ 1) hind_m).const_mul (Real.exp (-δ_step))) hexp_m hH_b
      (B_X := Real.exp (-δ_step) * 2)
      (fun ω ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by rw [abs_one]; linarith [hind_b ω])) (Real.exp_pos _).le)
      hexp_b hpt
    have hlhs : csdzGibbsExpect μ H
        (fun ω ↦ Real.exp (-δ_step) * (1 - G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) =
        Real.exp (-δ_step) * (1 - p_lf) := by
      unfold csdzGibbsExpect
      have h1 : (fun ω ↦ Real.exp (H ω) *
          (Real.exp (-δ_step) * (1 - G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω))) =
          fun ω ↦ Real.exp (-δ_step) *
            (Real.exp (H ω) * (1 : ℝ) -
              Real.exp (H ω) * G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) :=
        funext fun ω ↦ by ring
      have h1_int : (∫ a, Real.exp (H a) * (1 : ℝ) ∂μ) / csdzGibbsPartition μ H = 1 :=
        hconst_eq 1
      rw [h1, integral_const_mul,
        integral_sub (hint (csdz_const_m μ 1) (B_X := 1) fun _ ↦ by norm_num)
          (hint hind_m hind_b),
        mul_div_assoc, sub_div, h1_int]
      rfl
    rw [hlhs] at hmono; exact hmono
  have hl2 : csdzGibbsExpect μ H (fun ω ↦ (Real.exp (Δ ω) - 1) ^ 2) ≤ δ_step ^ 2 + p_lf := by
    have hsq_pt : ∀ ω : Ω, (Real.exp (Δ ω) - 1) ^ 2 ≤
        δ_step ^ 2 + G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      have hle1 : Real.exp (Δ ω) ≤ 1 := Real.exp_le_one_iff.mpr (hΔ_nonpos ω)
      have hdiff_nn : 0 ≤ 1 - Real.exp (Δ ω) := sub_nonneg.mpr hle1
      have hsq_eq : (Real.exp (Δ ω) - 1) ^ 2 = (1 - Real.exp (Δ ω)) ^ 2 := by ring
      rw [hsq_eq]
      by_cases h : ω ∈ G_p
      · have hc : ω ∉ G_pᶜ := by simp [h]
        rw [Set.indicator_of_notMem hc, add_zero]
        exact pow_le_pow_left₀ hdiff_nn
          (by linarith [Real.add_one_le_exp (Δ ω), hgood ω h]) 2
      · have hc : ω ∈ G_pᶜ := h
        rw [Set.indicator_of_mem hc]
        have h1 : 1 - Real.exp (Δ ω) ≤ 1 := by linarith [Real.exp_pos (Δ ω)]
        nlinarith [sq_nonneg δ_step]
    have h := csdz_expect_mono μ hH_m (csdz_sq_m (csdz_sub_m hexp_m (csdz_const_m μ 1)))
      (csdz_add_m (csdz_const_m μ (δ_step ^ 2)) hind_m) hH_b (B_X := 4)
      (fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |Real.exp (Δ ω) - 1| ≤ 2 :=
          (abs_sub _ _).trans (by rw [abs_one]; linarith [hexp_b ω])
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num))
      (B_Y := δ_step ^ 2 + 1)
      (fun ω ↦ (abs_add_le _ _).trans (add_le_add
        (by rw [abs_of_nonneg (sq_nonneg _)]) (hind_b ω)))
      hsq_pt
    have hrhs : csdzGibbsExpect μ H
        (fun ω ↦ δ_step ^ 2 + G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) = δ_step ^ 2 + p_lf := by
      unfold csdzGibbsExpect
      have h1 : (fun ω ↦ Real.exp (H ω) *
          (δ_step ^ 2 + G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) =
          fun ω ↦ Real.exp (H ω) * (δ_step ^ 2) +
            Real.exp (H ω) * G_pᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := funext fun ω ↦ by ring
      have hconst_d : (∫ a, Real.exp (H a) * (δ_step ^ 2) ∂μ) / csdzGibbsPartition μ H =
          δ_step ^ 2 := hconst_eq (δ_step ^ 2)
      rw [h1, integral_add
        (hint (csdz_const_m μ (δ_step ^ 2)) (B_X := |δ_step ^ 2|) fun _ ↦ le_rfl)
        (hint hind_m hind_b), add_div, hconst_d]
      rfl
    rw [hrhs] at h; exact h
  exact ⟨⟨hp_nn, hp_le1⟩, ⟨hm_floor, hm_le1⟩, hl2⟩

/-! ## Section 3 (`CSDZ3`): Spatial Collar-Covariance Zero-Blowup Telescope (`n = 2` & All-Arity) -/

private theorem fin_prod_sub_prod_eq_sum_csdz {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (a b : Fin n → R),
      (∏ i : Fin n, a i) - (∏ i : Fin n, b i) =
        ∑ j : Fin n,
          (a j - b j) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), a i) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), b i)
  | 0, _, _ => by simp
  | n + 1, a, b => by
    rw [Fin.prod_univ_castSucc a, Fin.prod_univ_castSucc b, Fin.sum_univ_castSucc]
    have ih := fin_prod_sub_prod_eq_sum_csdz n (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    have hsplit : (∏ i : Fin n, a i.castSucc) * a (Fin.last n) -
        (∏ i : Fin n, b i.castSucc) * b (Fin.last n) =
      ((∏ i : Fin n, a i.castSucc) - (∏ i : Fin n, b i.castSucc)) * b (Fin.last n) +
        (a (Fin.last n) - b (Fin.last n)) * (∏ i : Fin n, a i.castSucc) := by ring
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i < j.castSucc), a i) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), a i.castSucc := by
        symm
        refine Finset.prod_bij (fun i _ ↦ i.castSucc)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        have hk_lt : k < j.castSucc := (Finset.mem_filter.mp hk).2
        have hk_last : k ≠ Fin.last n :=
          ne_of_lt (lt_of_lt_of_le hk_lt (Fin.le_last j.castSucc))
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk_last
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mp hk_lt⟩, rfl⟩
      have hgt_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.castSucc < i), b i) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), b i.castSucc) *
            b (Fin.last n) := by
        have hmem_last : Fin.last n ∈
            Finset.univ.filter (fun i : Fin (n + 1) ↦ j.castSucc < i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩
        rw [← Finset.mul_prod_erase _ _ hmem_last]
        have herase : (∏ i ∈ (Finset.univ.filter
              (fun i : Fin (n + 1) ↦ j.castSucc < i)).erase (Fin.last n), b i) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), b i.castSucc := by
          symm
          refine Finset.prod_bij (fun i _ ↦ i.castSucc)
            (fun i hi ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hi).2⟩⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
            (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
          obtain ⟨hk_ne, hk_f⟩ := Finset.mem_erase.mp hk
          obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk_ne
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_filter.mp hk_f).2⟩, rfl⟩
        rw [herase]; ring
      rw [hlt_eq, hgt_eq]; ring
    · have hlast_lt :
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i < Fin.last n), a i) =
          ∏ i : Fin n, a i.castSucc := by
        symm
        refine Finset.prod_bij (fun i _ ↦ i.castSucc)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        have hk_ne : k ≠ Fin.last n := ne_of_lt (Finset.mem_filter.mp hk).2
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk_ne
        exact ⟨i, Finset.mem_univ i, rfl⟩
      have hlast_gt :
          Finset.univ.filter (fun i : Fin (n + 1) ↦ Fin.last n < i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        exact Fin.le_last i
      rw [hlast_lt, hlast_gt, Finset.prod_empty, mul_one]

private lemma csdz_singleStep_shift_and_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H Δ : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) (hΔ_m : AEStronglyMeasurable Δ μ)
    {B_H B_Δ : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H) (hΔ_b : ∀ ω, |Δ ω| ≤ B_Δ) :
    let m_Δ := csdzGibbsExpect μ H (fun ω ↦ Real.exp (Δ ω))
    0 < m_Δ ∧
    (∀ {X : Ω → ℝ}, AEStronglyMeasurable X μ → ∀ {B_X : ℝ}, (∀ ω, |X ω| ≤ B_X) →
      csdzGibbsExpect μ (fun ω ↦ H ω + Δ ω) X - csdzGibbsExpect μ H X =
        csdzGibbsCov μ H X (fun ω ↦ Real.exp (Δ ω) - 1) / m_Δ) ∧
    (∀ (Z_G : ℝ) {O : Ω → ℝ}, AEStronglyMeasurable O μ → ∀ {B_O : ℝ}, (∀ ω, |O ω| ≤ B_O) →
      csdzGibbsExpect μ H (csdzGibbsCentered μ H Z_G O) = 0 ∧
      ∀ ω : Ω,
        csdzGibbsCentered μ (fun ω' ↦ H ω' + Δ ω') Z_G O ω - csdzGibbsCentered μ H Z_G O ω =
          -(csdzGibbsCov μ H (csdzGibbsCentered μ H Z_G O)
              (fun ω' ↦ Real.exp (Δ ω') - 1) / m_Δ)) := by
  intro m_Δ
  rcases csdz_gibbs_pos_and_int μ hH_m hH_b with ⟨hZ0, hint_H, hint0⟩
  have hHΔ_m : AEStronglyMeasurable (fun ω ↦ H ω + Δ ω) μ := csdz_add_m hH_m hΔ_m
  have hHΔ_b : ∀ ω, |H ω + Δ ω| ≤ B_H + B_Δ := fun ω ↦
    (abs_add_le _ _).trans (add_le_add (hH_b ω) (hΔ_b ω))
  rcases csdz_gibbs_pos_and_int μ hHΔ_m hHΔ_b with ⟨hZ1, hint_HΔ, hint1⟩
  have hm_eq : m_Δ = csdzGibbsPartition μ (fun ω ↦ H ω + Δ ω) / csdzGibbsPartition μ H := by
    dsimp only [m_Δ, csdzGibbsExpect, csdzGibbsPartition]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ (Real.exp_add (H ω) (Δ ω)).symm)
  have hm_pos : 0 < m_Δ := by rw [hm_eq]; exact div_pos hZ1 hZ0
  have hstep_X : ∀ {X : Ω → ℝ}, AEStronglyMeasurable X μ → ∀ {B_X : ℝ}, (∀ ω, |X ω| ≤ B_X) →
      csdzGibbsExpect μ (fun ω ↦ H ω + Δ ω) X - csdzGibbsExpect μ H X =
        csdzGibbsCov μ H X (fun ω ↦ Real.exp (Δ ω) - 1) / m_Δ := by
    intro X hX_m B_X hX_b
    have hprod_eq : (fun ω ↦ Real.exp (H ω) * (X ω * (Real.exp (Δ ω) - 1))) =
        fun ω ↦ Real.exp (H ω + Δ ω) * X ω - Real.exp (H ω) * X ω :=
      funext fun ω ↦ by rw [Real.exp_add]; ring
    have hexp_m1 : (fun ω ↦ Real.exp (H ω) * (Real.exp (Δ ω) - 1)) =
        fun ω ↦ Real.exp (H ω + Δ ω) - Real.exp (H ω) :=
      funext fun ω ↦ by rw [Real.exp_add]; ring
    have hcov_X : csdzGibbsCov μ H X (fun ω ↦ Real.exp (Δ ω) - 1) =
        (∫ ω, Real.exp (H ω + Δ ω) * X ω ∂μ) / csdzGibbsPartition μ H -
          csdzGibbsExpect μ H X * m_Δ := by
      unfold csdzGibbsCov csdzGibbsExpect
      rw [hprod_eq, integral_sub (hint1 hX_m hX_b) (hint0 hX_m hX_b),
        hexp_m1, integral_sub hint_HΔ hint_H, hm_eq]
      change ((∫ ω, Real.exp (H ω + Δ ω) * X ω ∂μ) -
            ∫ ω, Real.exp (H ω) * X ω ∂μ) / csdzGibbsPartition μ H -
        ((∫ ω, Real.exp (H ω) * X ω ∂μ) / csdzGibbsPartition μ H) *
          ((csdzGibbsPartition μ (fun ω ↦ H ω + Δ ω) - csdzGibbsPartition μ H) /
            csdzGibbsPartition μ H) = _
      rw [sub_div, sub_div, div_self hZ0.ne']
      ring
    rw [hcov_X, hm_eq]
    unfold csdzGibbsExpect
    field_simp [hZ0.ne', hZ1.ne']
  refine ⟨hm_pos, hstep_X, fun Z_G {O} hO_m {B_O} hO_b ↦ ?_⟩
  set c := csdzGibbsExpect μ H O
  have hcent0 : csdzGibbsExpect μ H (csdzGibbsCentered μ H Z_G O) = 0 := by
    unfold csdzGibbsExpect csdzGibbsCentered
    have hpt : (fun ω ↦ Real.exp (H ω) * (Z_G * (O ω - c))) =
        fun ω ↦ Z_G * (Real.exp (H ω) * O ω) -
          (Z_G * c) * (Real.exp (H ω) * (1 : ℝ)) := funext fun ω ↦ by ring
    rw [hpt, integral_sub ((hint0 hO_m hO_b).const_mul Z_G)
      ((hint0 (csdz_const_m μ 1) (B_X := 1) fun _ ↦ by norm_num).const_mul (Z_G * c)),
      integral_const_mul, integral_const_mul]
    have h1 : ∫ ω, Real.exp (H ω) * (1 : ℝ) ∂μ = csdzGibbsPartition μ H := by
      unfold csdzGibbsPartition; simp only [mul_one]
    rw [h1]
    have hc_mul : c * csdzGibbsPartition μ H = ∫ ω, Real.exp (H ω) * O ω ∂μ :=
      div_mul_cancel₀ _ hZ0.ne'
    rw [mul_assoc Z_G c, hc_mul, sub_self, zero_div]
  refine ⟨hcent0, fun ω ↦ ?_⟩
  have hshift := hstep_X hO_m hO_b
  set Y : Ω → ℝ := fun ω' ↦ Real.exp (Δ ω') - 1
  have hY_m : AEStronglyMeasurable Y μ :=
    csdz_sub_m (Real.continuous_exp.comp_aestronglyMeasurable hΔ_m) (csdz_const_m μ 1)
  have hY_b : ∀ ω', |Y ω'| ≤ Real.exp B_Δ + 1 := fun ω' ↦
    (abs_sub _ _).trans (add_le_add (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hΔ_b ω'))) (by norm_num))
  have hOY_b : ∀ ω', |O ω' * Y ω'| ≤ max 0 B_O * (Real.exp B_Δ + 1) := fun ω' ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hO_b ω').trans (le_max_right 0 B_O)) (hY_b ω') (abs_nonneg _)
      (le_max_left 0 B_O)
  have hcov_lin : csdzGibbsCov μ H (csdzGibbsCentered μ H Z_G O) Y =
      Z_G * csdzGibbsCov μ H O Y := by
    unfold csdzGibbsCov
    rw [hcent0, zero_mul, sub_zero]
    have hc_eq : csdzGibbsExpect μ H O = c := rfl
    rw [hc_eq]
    unfold csdzGibbsExpect csdzGibbsCentered
    dsimp only
    have hpt2 : (fun ω' ↦ Real.exp (H ω') * (Z_G * (O ω' - c) * Y ω')) =
        fun ω' ↦ Z_G * (Real.exp (H ω') * (O ω' * Y ω')) -
          (Z_G * c) * (Real.exp (H ω') * Y ω') := funext fun _ ↦ by ring
    rw [hpt2, integral_sub ((hint0 (csdz_mul_m hO_m hY_m) hOY_b).const_mul Z_G)
      ((hint0 hY_m hY_b).const_mul (Z_G * c)), integral_const_mul, integral_const_mul,
      sub_div, mul_div_assoc, mul_div_assoc]
    ring
  unfold csdzGibbsCentered at hcov_lin ⊢
  rw [hcov_lin]
  have hsub : Z_G * (O ω - csdzGibbsExpect μ (fun ω' ↦ H ω' + Δ ω') O) - Z_G * (O ω - c) =
      -(Z_G * (csdzGibbsExpect μ (fun ω' ↦ H ω' + Δ ω') O - c)) := by ring
  dsimp only [c, Y] at hsub hshift ⊢
  rw [hsub, hshift]
  ring

/-- **`CSDZ3a` (`collar_plaqShell_zeroBlowup_twoPoint_le`):**
    Telescopes `K` localized non-positive collar plaquette steps (`K ≤ (plaqDistShell M x R).card`,
    `1 ≤ R`, `Δ r ≤ 0`, `-δ_step ≤ Δ r` on `G_p r` with `p_lf r ≤ p_max < 1`) and combines
    `CSDZ1`'s `O(R³)` surface count + `CSDZ2`'s denominator floor `m₀ = exp(-δ_step) * (1 - p_max)`
    with spatial collar-anchor covariance bounds (`≤ C_tri / (R⁴ β_G)` and `≤ C_1pt / (R⁴ β_G)`),
    yielding `|E_{H_K}[Φ_K 0 * Φ_K 1] - E_{H_0}[Φ_0 0 * Φ_0 1]| ≤
      2592 * C_tri / (m₀ * R * β_G) + 2592 * C_1pt ^ 2 / (m₀ ^ 2 * R ^ 5 * β_G ^ 2)`
    with zero UV self-variance blow-up and zero fractional twist! -/
theorem collar_plaqShell_zeroBlowup_twoPoint_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (x : Fin 2 → Site4D (cube4 M)) {R K : ℕ} (hR1 : 1 ≤ R)
    (hK_shell : K ≤ (plaqDistShell M x R).card)
    {A_base : Ω → ℝ} (hA_m : AEStronglyMeasurable A_base μ)
    {B_A : ℝ} (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (Δ : ℕ → Ω → ℝ) (B_Δ : ℕ → ℝ)
    (hΔ_m : ∀ r < K, AEStronglyMeasurable (Δ r) μ)
    (hΔ_b : ∀ r < K, ∀ ω, |Δ r ω| ≤ B_Δ r)
    (hΔ_nonpos : ∀ r < K, ∀ ω, Δ r ω ≤ 0)
    (G_p : ℕ → Set Ω) (hG_m : ∀ r < K, MeasurableSet (G_p r))
    {δ_step p_max : ℝ} (hδ_nn : 0 ≤ δ_step) (hp_lt1 : p_max < 1)
    (hgood : ∀ r < K, ∀ ω ∈ G_p r, -δ_step ≤ Δ r ω)
    (hlf : ∀ r < K,
      csdzGibbsExpect μ (csdzStepAction A_base Δ r) ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        p_max)
    (Z_G : ℝ) {O : Fin 2 → Ω → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ ω, |O i ω| ≤ B_O)
    {β_G C_tri C_1pt : ℝ} (hβ_pos : 0 < β_G) (hCtri_nn : 0 ≤ C_tri) (hC1_nn : 0 ≤ C_1pt)
    (hconn_tri : ∀ r < K,
      let H_r := csdzStepAction A_base Δ r
      let Φ₀ := csdzGibbsCentered μ H_r Z_G (O 0)
      let Φ₁ := csdzGibbsCentered μ H_r Z_G (O 1)
      let m_r := csdzGibbsExpect μ H_r (fun ω ↦ Real.exp (Δ r ω))
      |csdzGibbsCov μ H_r Φ₁ (fun ω ↦ Φ₀ ω * (Real.exp (Δ r ω) - m_r))| ≤
        C_tri / ((R : ℝ) ^ 4 * β_G))
    (hconn_1pt : ∀ r < K, ∀ i : Fin 2,
      let H_r := csdzStepAction A_base Δ r
      let Φ_i := csdzGibbsCentered μ H_r Z_G (O i)
      |csdzGibbsCov μ H_r Φ_i (fun ω ↦ Real.exp (Δ r ω) - 1)| ≤
        C_1pt / ((R : ℝ) ^ 4 * β_G)) :
    let m₀ : ℝ := Real.exp (-δ_step) * (1 - p_max)
    let H_K := csdzStepAction A_base Δ K
    let H_0 := csdzStepAction A_base Δ 0
    0 < m₀ ∧
    |csdzGibbsExpect μ H_K
        (fun ω ↦ csdzGibbsCentered μ H_K Z_G (O 0) ω * csdzGibbsCentered μ H_K Z_G (O 1) ω) -
      csdzGibbsExpect μ H_0
        (fun ω ↦ csdzGibbsCentered μ H_0 Z_G (O 0) ω * csdzGibbsCentered μ H_0 Z_G (O 1) ω)| ≤
      2592 * C_tri / (m₀ * (R : ℝ) * β_G) +
        2592 * C_1pt ^ 2 / (m₀ ^ 2 * (R : ℝ) ^ 5 * β_G ^ 2) := by
  intro m₀ H_K H_0
  have hm₀_pos : 0 < m₀ := mul_pos (Real.exp_pos _) (sub_pos.mpr hp_lt1)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hHr_mb : ∀ k ≤ K, AEStronglyMeasurable (csdzStepAction A_base Δ k) μ ∧
      ∃ B_k : ℝ, ∀ ω, |csdzStepAction A_base Δ k ω| ≤ B_k := by
    intro k hk
    induction k with
    | zero =>
        have h0 : csdzStepAction A_base Δ 0 = A_base := by funext ω; simp [csdzStepAction]
        rw [h0]; exact ⟨hA_m, B_A, hA_b⟩
    | succ j ih =>
        have hjK : j < K := Nat.lt_of_succ_le hk
        obtain ⟨hm_j, B_j, hb_j⟩ := ih (Nat.le_of_lt hjK)
        have hsucc : csdzStepAction A_base Δ (j + 1) =
            fun ω ↦ csdzStepAction A_base Δ j ω + Δ j ω := by
          funext ω; unfold csdzStepAction; rw [Finset.sum_range_succ, add_assoc]
        rw [hsucc]
        exact ⟨hm_j.add (hΔ_m j hjK), B_j + B_Δ j, fun ω ↦
          (abs_add_le _ _).trans (add_le_add (hb_j ω) (hΔ_b j hjK ω))⟩
  let stepErr : ℝ :=
    (C_tri / ((R : ℝ) ^ 4 * β_G)) / m₀ + (C_1pt / ((R : ℝ) ^ 4 * β_G)) ^ 2 / m₀ ^ 2
  have hstep_bd : ∀ r < K,
      let H_r := csdzStepAction A_base Δ r
      let H_next := csdzStepAction A_base Δ (r + 1)
      |csdzGibbsExpect μ H_next
          (fun ω ↦ csdzGibbsCentered μ H_next Z_G (O 0) ω *
            csdzGibbsCentered μ H_next Z_G (O 1) ω) -
        csdzGibbsExpect μ H_r
          (fun ω ↦ csdzGibbsCentered μ H_r Z_G (O 0) ω *
            csdzGibbsCentered μ H_r Z_G (O 1) ω)| ≤ stepErr := by
    intro r hr
    obtain ⟨hHr_m, B_r, hHr_b⟩ := hHr_mb r (Nat.le_of_lt hr)
    have hsucc : csdzStepAction A_base Δ (r + 1) =
        fun ω ↦ csdzStepAction A_base Δ r ω + Δ r ω := by
      funext ω; unfold csdzStepAction; rw [Finset.sum_range_succ, add_assoc]
    set H_r := csdzStepAction A_base Δ r
    set H' : Ω → ℝ := fun ω ↦ H_r ω + Δ r ω
    have hH'_m : AEStronglyMeasurable H' μ := csdz_add_m hHr_m (hΔ_m r hr)
    have hH'_b : ∀ ω, |H' ω| ≤ B_r + B_Δ r := fun ω ↦
      (abs_add_le _ _).trans (add_le_add (hHr_b ω) (hΔ_b r hr ω))
    rcases csdz_gibbs_pos_and_int μ hHr_m hHr_b with ⟨hZ_r, _, hint_r⟩
    rcases csdz_gibbs_pos_and_int μ hH'_m hH'_b with ⟨hZ', _, hint'⟩
    have hsh := csdz_singleStep_shift_and_ratio μ hHr_m (hΔ_m r hr) hHr_b (hΔ_b r hr)
    set m_r := csdzGibbsExpect μ H_r (fun ω ↦ Real.exp (Δ r ω))
    have hm_r_pos : 0 < m_r := hsh.1
    have hfl := csdzGibbs_nonpos_step_floor_and_l2 μ hHr_m (hΔ_m r hr)
      hHr_b (hΔ_b r hr) (hΔ_nonpos r hr) (hG_m r hr) hδ_nn (hgood r hr)
    have hm₀_le : m₀ ≤ m_r := by
      have h1 : 1 - p_max ≤ 1 - csdzGibbsExpect μ H_r ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) :=
        sub_le_sub_left (hlf r hr) 1
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hfl.2.1.1
    set Φ₀ := csdzGibbsCentered μ H_r Z_G (O 0)
    set Φ₁ := csdzGibbsCentered μ H_r Z_G (O 1)
    set Φ₀' := csdzGibbsCentered μ H' Z_G (O 0)
    set Φ₁' := csdzGibbsCentered μ H' Z_G (O 1)
    let d₀ := csdzGibbsCov μ H_r Φ₀ (fun ω ↦ Real.exp (Δ r ω) - 1) / m_r
    let d₁ := csdzGibbsCov μ H_r Φ₁ (fun ω ↦ Real.exp (Δ r ω) - 1) / m_r
    have hΦ_m : ∀ i : Fin 2, AEStronglyMeasurable (csdzGibbsCentered μ H_r Z_G (O i)) μ :=
      fun i ↦ (csdz_sub_m (hO_m i) (csdz_const_m μ (csdzGibbsExpect μ H_r (O i)))).const_mul Z_G
    have hΦ_b : ∀ i : Fin 2, ∃ B_i : ℝ, ∀ ω, |csdzGibbsCentered μ H_r Z_G (O i) ω| ≤ B_i :=
      fun i ↦ ⟨|Z_G| * (max 0 B_O + |csdzGibbsExpect μ H_r (O i)|), fun ω ↦ by
        unfold csdzGibbsCentered; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add ((hO_b i ω).trans (le_max_right 0 B_O)) le_rfl))
          (abs_nonneg Z_G)⟩
    rcases hΦ_b 0 with ⟨B₀, hB₀⟩
    rcases hΦ_b 1 with ⟨B₁, hB₁⟩
    have hd₀_pt : ∀ ω, Φ₀' ω = Φ₀ ω - d₀ := fun ω ↦ by
      have h := (hsh.2.2 Z_G (hO_m 0) (hO_b 0)).2 ω
      dsimp only [Φ₀', Φ₀, d₀, H'] at h ⊢
      linarith
    have hd₁_pt : ∀ ω, Φ₁' ω = Φ₁ ω - d₁ := fun ω ↦ by
      have h := (hsh.2.2 Z_G (hO_m 1) (hO_b 1)).2 ω
      dsimp only [Φ₁', Φ₁, d₁, H'] at h ⊢
      linarith
    have hE'_cent : ∀ i : Fin 2, csdzGibbsExpect μ H' (csdzGibbsCentered μ H' Z_G (O i)) = 0 := by
      intro i
      have hsh' := csdz_singleStep_shift_and_ratio μ hH'_m (csdz_const_m μ 0) hH'_b
        (B_Δ := 0) (fun _ ↦ by norm_num)
      exact (hsh'.2.2 Z_G (hO_m i) (hO_b i)).1
    have h1_part' : ∫ ω, Real.exp (H' ω) * (1 : ℝ) ∂μ = csdzGibbsPartition μ H' := by
      unfold csdzGibbsPartition; simp only [mul_one]
    have hE'_Φ0 : csdzGibbsExpect μ H' Φ₀ = d₀ := by
      have h0 := hE'_cent 0
      change csdzGibbsExpect μ H' Φ₀' = 0 at h0
      unfold csdzGibbsExpect at h0 ⊢
      have hpt : (fun ω ↦ Real.exp (H' ω) * Φ₀' ω) =
          fun ω ↦ Real.exp (H' ω) * Φ₀ ω - d₀ * (Real.exp (H' ω) * (1 : ℝ)) :=
        funext fun ω ↦ by rw [hd₀_pt ω]; ring
      rw [hpt, integral_sub (hint' (hΦ_m 0) hB₀)
        ((hint' (csdz_const_m μ 1) (B_X := 1) fun _ ↦ by norm_num).const_mul d₀),
        integral_const_mul, h1_part', sub_div, mul_div_cancel_right₀ d₀ hZ'.ne'] at h0
      linarith
    have hE'_Φ1 : csdzGibbsExpect μ H' Φ₁ = d₁ := by
      have h1_c := hE'_cent 1
      change csdzGibbsExpect μ H' Φ₁' = 0 at h1_c
      unfold csdzGibbsExpect at h1_c ⊢
      have hpt : (fun ω ↦ Real.exp (H' ω) * Φ₁' ω) =
          fun ω ↦ Real.exp (H' ω) * Φ₁ ω - d₁ * (Real.exp (H' ω) * (1 : ℝ)) :=
        funext fun ω ↦ by rw [hd₁_pt ω]; ring
      rw [hpt, integral_sub (hint' (hΦ_m 1) hB₁)
        ((hint' (csdz_const_m μ 1) (B_X := 1) fun _ ↦ by norm_num).const_mul d₁),
        integral_const_mul, h1_part', sub_div, mul_div_cancel_right₀ d₁ hZ'.ne'] at h1_c
      linarith
    have hprod_b : ∀ ω, |Φ₀ ω * Φ₁ ω| ≤ max 0 B₀ * max 0 B₁ := fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hB₀ ω).trans (le_max_right 0 B₀)) ((hB₁ ω).trans (le_max_right 0 B₁))
        (abs_nonneg _) (le_max_left 0 B₀)
    have hE'_prod : csdzGibbsExpect μ H' (fun ω ↦ Φ₀' ω * Φ₁' ω) =
        csdzGibbsExpect μ H' (fun ω ↦ Φ₀ ω * Φ₁ ω) - d₀ * d₁ := by
      unfold csdzGibbsExpect at hE'_Φ0 hE'_Φ1 ⊢
      have hpt : (fun ω ↦ Real.exp (H' ω) * (Φ₀' ω * Φ₁' ω)) =
          fun ω ↦ (Real.exp (H' ω) * (Φ₀ ω * Φ₁ ω) - d₁ * (Real.exp (H' ω) * Φ₀ ω)) -
            (d₀ * (Real.exp (H' ω) * Φ₁ ω) - (d₀ * d₁) * (Real.exp (H' ω) * (1 : ℝ))) :=
        funext fun ω ↦ by rw [hd₀_pt ω, hd₁_pt ω]; ring
      have hint_01 := hint' (csdz_mul_m (hΦ_m 0) (hΦ_m 1)) hprod_b
      have hint_0 := (hint' (hΦ_m 0) hB₀).const_mul d₁
      have hint_1 := (hint' (hΦ_m 1) hB₁).const_mul d₀
      have hint_c := (hint' (csdz_const_m μ 1) (B_X := 1) fun _ ↦ by norm_num).const_mul
        (d₀ * d₁)
      have hint_A : Integrable (fun ω ↦ Real.exp (H' ω) * (Φ₀ ω * Φ₁ ω) -
          d₁ * (Real.exp (H' ω) * Φ₀ ω)) μ := hint_01.sub hint_0
      have hint_B : Integrable (fun ω ↦ d₀ * (Real.exp (H' ω) * Φ₁ ω) -
          (d₀ * d₁) * (Real.exp (H' ω) * (1 : ℝ))) μ := hint_1.sub hint_c
      rw [hpt, integral_sub hint_A hint_B,
        integral_sub hint_01 hint_0, integral_sub hint_1 hint_c,
        integral_const_mul, integral_const_mul, integral_const_mul, h1_part']
      field_simp [hZ'.ne'] at hE'_Φ0 hE'_Φ1 ⊢
      linear_combination -d₁ * hE'_Φ0 - d₀ * hE'_Φ1
    have hanchor_eq : csdzGibbsExpect μ H' (fun ω ↦ Φ₀ ω * Φ₁ ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ Φ₀ ω * Φ₁ ω) =
        csdzGibbsCov μ H_r Φ₁ (fun ω ↦ Φ₀ ω * (Real.exp (Δ r ω) - m_r)) / m_r := by
      have h1 := hsh.2.1 (csdz_mul_m (hΦ_m 0) (hΦ_m 1)) hprod_b
      dsimp only [H']
      rw [h1]
      congr 1
      have hE_Φ1 : csdzGibbsExpect μ H_r Φ₁ = 0 := (hsh.2.2 Z_G (hO_m 1) (hO_b 1)).1
      unfold csdzGibbsCov
      rw [hE_Φ1, zero_mul, sub_zero]
      have hE1_m : AEStronglyMeasurable (fun ω ↦ Real.exp (Δ r ω) - 1) μ :=
        csdz_sub_m (Real.continuous_exp.comp_aestronglyMeasurable (hΔ_m r hr)) (csdz_const_m μ 1)
      have hE1_b : ∀ ω, |Real.exp (Δ r ω) - 1| ≤ 2 := fun ω ↦
        (abs_sub _ _).trans (by
          rw [abs_of_pos (Real.exp_pos _), abs_one]
          linarith [Real.exp_le_one_iff.mpr (hΔ_nonpos r hr ω)])
      have hm1_eq : m_r - 1 = csdzGibbsExpect μ H_r (fun ω ↦ Real.exp (Δ r ω) - 1) := by
        unfold csdzGibbsExpect
        have hp2 : (fun ω ↦ Real.exp (H_r ω) * (Real.exp (Δ r ω) - 1)) =
            fun ω ↦ Real.exp (H_r ω) * Real.exp (Δ r ω) - Real.exp (H_r ω) * (1 : ℝ) :=
          funext fun _ ↦ by ring
        rw [hp2, integral_sub
          (hint_r (Real.continuous_exp.comp_aestronglyMeasurable (hΔ_m r hr))
            (B_X := 1) fun ω ↦ by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (hΔ_nonpos r hr ω))
          (hint_r (csdz_const_m μ 1) (B_X := 1) fun _ ↦ by norm_num), sub_div]
        have h1_part : ∫ ω, Real.exp (H_r ω) * (1 : ℝ) ∂μ = csdzGibbsPartition μ H_r := by
          unfold csdzGibbsPartition; simp only [mul_one]
        rw [h1_part, div_self hZ_r.ne']; rfl
      set c_e := csdzGibbsExpect μ H_r (fun ω ↦ Real.exp (Δ r ω) - 1)
      have hm1_ce : m_r - 1 = c_e := hm1_eq
      unfold csdzGibbsExpect
      dsimp only
      have hpt : (fun ω ↦ Real.exp (H_r ω) * (Φ₁ ω * (Φ₀ ω * (Real.exp (Δ r ω) - m_r)))) =
          fun ω ↦ Real.exp (H_r ω) * ((Φ₀ ω * Φ₁ ω) * (Real.exp (Δ r ω) - 1)) -
            c_e * (Real.exp (H_r ω) * (Φ₀ ω * Φ₁ ω)) :=
        funext fun _ ↦ by rw [← hm1_ce]; ring
      have hint_a := hint_r (csdz_mul_m (csdz_mul_m (hΦ_m 0) (hΦ_m 1)) hE1_m)
        (B_X := max 0 B₀ * max 0 B₁ * 2) fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul (hprod_b ω) (hE1_b ω) (abs_nonneg _)
            (mul_nonneg (le_max_left 0 B₀) (le_max_left 0 B₁))
      have hint_b := (hint_r (csdz_mul_m (hΦ_m 0) (hΦ_m 1)) hprod_b).const_mul c_e
      rw [hpt, integral_sub hint_a hint_b, integral_const_mul, sub_div, mul_div_assoc]
      ring
    dsimp only
    rw [hsucc]
    change |csdzGibbsExpect μ H' (fun ω ↦ Φ₀' ω * Φ₁' ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ Φ₀ ω * Φ₁ ω)| ≤ stepErr
    have hid : csdzGibbsExpect μ H' (fun ω ↦ Φ₀' ω * Φ₁' ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ Φ₀ ω * Φ₁ ω) =
        csdzGibbsCov μ H_r Φ₁ (fun ω ↦ Φ₀ ω * (Real.exp (Δ r ω) - m_r)) / m_r - d₀ * d₁ := by
      rw [hE'_prod]; linarith [hanchor_eq]
    rw [hid]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hm_r_pos]
      exact (div_le_div_of_nonneg_right (hconn_tri r hr) hm_r_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hm₀_pos hm₀_le)
    · dsimp only [d₀, d₁]
      rw [div_mul_div_comm, ← sq m_r, abs_div, abs_mul, abs_of_pos (pow_pos hm_r_pos 2)]
      have hc0 := hconn_1pt r hr 0
      have hc1 := hconn_1pt r hr 1
      have hprod_le : |csdzGibbsCov μ H_r Φ₀ (fun ω ↦ Real.exp (Δ r ω) - 1)| *
          |csdzGibbsCov μ H_r Φ₁ (fun ω ↦ Real.exp (Δ r ω) - 1)| ≤
          (C_1pt / ((R : ℝ) ^ 4 * β_G)) ^ 2 := by
        rw [sq]
        exact mul_le_mul hc0 hc1 (abs_nonneg _) (by positivity)
      exact (div_le_div_of_nonneg_right hprod_le (pow_pos hm_r_pos 2).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hm₀_pos 2)
          (pow_le_pow_left₀ hm₀_pos.le hm₀_le 2))
  have htel_le : ∀ k ≤ K,
      let H_k := csdzStepAction A_base Δ k
      |csdzGibbsExpect μ H_k
          (fun ω ↦ csdzGibbsCentered μ H_k Z_G (O 0) ω *
            csdzGibbsCentered μ H_k Z_G (O 1) ω) -
        csdzGibbsExpect μ H_0
          (fun ω ↦ csdzGibbsCentered μ H_0 Z_G (O 0) ω *
            csdzGibbsCentered μ H_0 Z_G (O 1) ω)| ≤ (k : ℝ) * stepErr := by
    intro k hk
    induction k with
    | zero => simp [H_0]
    | succ j ih =>
        have hjK : j < K := Nat.lt_of_succ_le hk
        have htri := abs_sub_le
          (csdzGibbsExpect μ (csdzStepAction A_base Δ (j + 1))
            (fun ω ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ (j + 1)) Z_G (O 0) ω *
              csdzGibbsCentered μ (csdzStepAction A_base Δ (j + 1)) Z_G (O 1) ω))
          (csdzGibbsExpect μ (csdzStepAction A_base Δ j)
            (fun ω ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ j) Z_G (O 0) ω *
              csdzGibbsCentered μ (csdzStepAction A_base Δ j) Z_G (O 1) ω))
          (csdzGibbsExpect μ H_0
            (fun ω ↦ csdzGibbsCentered μ H_0 Z_G (O 0) ω *
              csdzGibbsCentered μ H_0 Z_G (O 1) ω))
        calc _ ≤ _ := htri
          _ ≤ stepErr + (j : ℝ) * stepErr := add_le_add (hstep_bd j hjK) (ih (Nat.le_of_lt hjK))
          _ = ((j + 1 : ℕ) : ℝ) * stepErr := by push_cast; ring
  have hK_cubic : (K : ℝ) ≤ 2592 * (R : ℝ) ^ 3 := by
    have hcard := plaqDistShell_surface_card_le_cubic.2.2.1 x hR1
    have hle : K ≤ 2592 * R ^ 3 := hK_shell.trans (by omega)
    exact_mod_cast hle
  have hstep_nn : 0 ≤ stepErr := by dsimp only [stepErr]; positivity
  refine ⟨hm₀_pos, ?_⟩
  calc |csdzGibbsExpect μ H_K
          (fun ω ↦ csdzGibbsCentered μ H_K Z_G (O 0) ω *
            csdzGibbsCentered μ H_K Z_G (O 1) ω) -
        csdzGibbsExpect μ H_0
          (fun ω ↦ csdzGibbsCentered μ H_0 Z_G (O 0) ω *
            csdzGibbsCentered μ H_0 Z_G (O 1) ω)|
      ≤ (K : ℝ) * stepErr := htel_le K le_rfl
    _ ≤ (2592 * (R : ℝ) ^ 3) * stepErr := mul_le_mul_of_nonneg_right hK_cubic hstep_nn
    _ = 2592 * C_tri / (m₀ * (R : ℝ) * β_G) +
          2592 * C_1pt ^ 2 / (m₀ ^ 2 * (R : ℝ) ^ 5 * β_G ^ 2) := by
        dsimp only [stepErr]
        field_simp [hm₀_pos.ne', hR_pos.ne', hβ_pos.ne']

/-- **`CSDZ3b` (`collar_plaqShell_zeroBlowup_allArity_le`):**
    All-arity (`∀ n : ℕ`) counterpart of `CSDZ3a` on `plaqDistShell M x R` (`1 ≤ R`):
    bounds `|E_{H_K}[∏_i Φ_K i] - E_{H_0}[∏_i Φ_0 i]|` by
    `1296 * n * (C_prod + n * C_1pt * M_mix) / (m₀ * R * β_G)` with zero fractional twist! -/
theorem collar_plaqShell_zeroBlowup_allArity_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) {R K : ℕ} (hR1 : 1 ≤ R)
    (hK_shell : K ≤ (plaqDistShell M x R).card)
    {A_base : Ω → ℝ} (hA_m : AEStronglyMeasurable A_base μ)
    {B_A : ℝ} (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (Δ : ℕ → Ω → ℝ) (B_Δ : ℕ → ℝ)
    (hΔ_m : ∀ r < K, AEStronglyMeasurable (Δ r) μ)
    (hΔ_b : ∀ r < K, ∀ ω, |Δ r ω| ≤ B_Δ r)
    (hΔ_nonpos : ∀ r < K, ∀ ω, Δ r ω ≤ 0)
    (G_p : ℕ → Set Ω) (hG_m : ∀ r < K, MeasurableSet (G_p r))
    {δ_step p_max : ℝ} (hδ_nn : 0 ≤ δ_step) (hp_lt1 : p_max < 1)
    (hgood : ∀ r < K, ∀ ω ∈ G_p r, -δ_step ≤ Δ r ω)
    (hlf : ∀ r < K,
      csdzGibbsExpect μ (csdzStepAction A_base Δ r) ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        p_max)
    (Z_G : ℝ) {O : Fin n → Ω → ℝ}
    (hO_m : ∀ i : Fin n, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin n, ∀ ω, |O i ω| ≤ B_O)
    {β_G C_prod C_1pt M_mix : ℝ} (hβ_pos : 0 < β_G)
    (hCprod_nn : 0 ≤ C_prod) (hC1_nn : 0 ≤ C_1pt) (hM_nn : 0 ≤ M_mix)
    (hconn_prod : ∀ r < K,
      let H_r := csdzStepAction A_base Δ r
      let H_next := csdzStepAction A_base Δ (r + 1)
      |csdzGibbsCov μ H_r
          (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_next Z_G (O i) ω)
          (fun ω ↦ Real.exp (Δ r ω) - 1)| ≤ C_prod / ((R : ℝ) ^ 4 * β_G))
    (hconn_1pt : ∀ r < K, ∀ j : Fin n,
      let H_r := csdzStepAction A_base Δ r
      |csdzGibbsCov μ H_r (csdzGibbsCentered μ H_r Z_G (O j))
          (fun ω ↦ Real.exp (Δ r ω) - 1)| ≤ C_1pt / ((R : ℝ) ^ 4 * β_G))
    (hmix_bdd : ∀ r < K, ∀ j : Fin n,
      let H_r := csdzStepAction A_base Δ r
      let H_next := csdzStepAction A_base Δ (r + 1)
      |csdzGibbsExpect μ H_r (fun ω ↦
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j),
            csdzGibbsCentered μ H_next Z_G (O i) ω) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i),
            csdzGibbsCentered μ H_r Z_G (O i) ω))| ≤ M_mix) :
    let m₀ : ℝ := Real.exp (-δ_step) * (1 - p_max)
    let H_K := csdzStepAction A_base Δ K
    let H_0 := csdzStepAction A_base Δ 0
    0 < m₀ ∧
    |csdzGibbsExpect μ H_K (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_K Z_G (O i) ω) -
      csdzGibbsExpect μ H_0 (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_0 Z_G (O i) ω)| ≤
      1296 * (n : ℝ) * (C_prod + (n : ℝ) * C_1pt * M_mix) / (m₀ * (R : ℝ) * β_G) := by
  intro m₀ H_K H_0
  have hm₀_pos : 0 < m₀ := mul_pos (Real.exp_pos _) (sub_pos.mpr hp_lt1)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hHr_mb : ∀ k ≤ K, AEStronglyMeasurable (csdzStepAction A_base Δ k) μ ∧
      ∃ B_k : ℝ, ∀ ω, |csdzStepAction A_base Δ k ω| ≤ B_k := by
    intro k hk
    induction k with
    | zero =>
        have h0 : csdzStepAction A_base Δ 0 = A_base := by funext ω; simp [csdzStepAction]
        rw [h0]; exact ⟨hA_m, B_A, hA_b⟩
    | succ j ih =>
        have hjK : j < K := Nat.lt_of_succ_le hk
        obtain ⟨hm_j, B_j, hb_j⟩ := ih (Nat.le_of_lt hjK)
        have hsucc : csdzStepAction A_base Δ (j + 1) =
            fun ω ↦ csdzStepAction A_base Δ j ω + Δ j ω := by
          funext ω; unfold csdzStepAction; rw [Finset.sum_range_succ, add_assoc]
        rw [hsucc]
        exact ⟨hm_j.add (hΔ_m j hjK), B_j + B_Δ j, fun ω ↦
          (abs_add_le _ _).trans (add_le_add (hb_j ω) (hΔ_b j hjK ω))⟩
  let stepErr : ℝ := (C_prod + (n : ℝ) * C_1pt * M_mix) / (m₀ * (R : ℝ) ^ 4 * β_G)
  have hfinset_prod_mb : ∀ {H_f : Ω → ℝ} (S : Finset (Fin n)),
      AEStronglyMeasurable (fun ω ↦ ∏ i ∈ S, csdzGibbsCentered μ H_f Z_G (O i) ω) μ ∧
      ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |∏ i ∈ S, csdzGibbsCentered μ H_f Z_G (O i) ω| ≤ B_S := by
    intro H_f S
    classical
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨by simpa only [Finset.prod_empty] using csdz_const_m μ 1, 1, zero_le_one,
          fun _ ↦ by simp⟩
    | @insert a s ha ih =>
        obtain ⟨hm_s, B_s, hBs_nn, hb_s⟩ := ih
        have hm_a : AEStronglyMeasurable (csdzGibbsCentered μ H_f Z_G (O a)) μ :=
          (csdz_sub_m (hO_m a) (csdz_const_m μ (csdzGibbsExpect μ H_f (O a)))).const_mul Z_G
        let B_a : ℝ := |Z_G| * (max 0 B_O + |csdzGibbsExpect μ H_f (O a)|)
        have hBa_nn : 0 ≤ B_a := by dsimp [B_a]; positivity
        have hb_a : ∀ ω, |csdzGibbsCentered μ H_f Z_G (O a) ω| ≤ B_a := fun ω ↦ by
          unfold csdzGibbsCentered; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add ((hO_b a ω).trans (le_max_right 0 B_O)) le_rfl))
            (abs_nonneg Z_G)
        have hm_ins : AEStronglyMeasurable
            (fun ω ↦ ∏ i ∈ insert a s, csdzGibbsCentered μ H_f Z_G (O i) ω) μ :=
          (csdz_mul_m hm_a hm_s).congr (Eventually.of_forall fun ω ↦
            (Finset.prod_insert (f := fun i ↦ csdzGibbsCentered μ H_f Z_G (O i) ω) ha).symm)
        exact ⟨hm_ins, B_a * B_s, mul_nonneg hBa_nn hBs_nn, fun ω ↦ by
          rw [Finset.prod_insert ha, abs_mul]
          exact mul_le_mul (hb_a ω) (hb_s ω) (abs_nonneg _) hBa_nn⟩
  have hstep_bd : ∀ r < K,
      let H_r := csdzStepAction A_base Δ r
      let H_next := csdzStepAction A_base Δ (r + 1)
      |csdzGibbsExpect μ H_next (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_next Z_G (O i) ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_r Z_G (O i) ω)| ≤
        stepErr := by
    intro r hr
    obtain ⟨hHr_m, B_r, hHr_b⟩ := hHr_mb r (Nat.le_of_lt hr)
    set H_r := csdzStepAction A_base Δ r
    set H_next := csdzStepAction A_base Δ (r + 1)
    have hsucc : H_next = fun ω ↦ H_r ω + Δ r ω := by
      funext ω; dsimp only [H_next, H_r]; unfold csdzStepAction
      rw [Finset.sum_range_succ, add_assoc]
    rcases csdz_gibbs_pos_and_int μ hHr_m hHr_b with ⟨hZ_r, _, hint_r⟩
    have hsh := csdz_singleStep_shift_and_ratio μ hHr_m (hΔ_m r hr) hHr_b (hΔ_b r hr)
    set m_r := csdzGibbsExpect μ H_r (fun ω ↦ Real.exp (Δ r ω))
    have hm_r_pos : 0 < m_r := hsh.1
    have hfl := csdzGibbs_nonpos_step_floor_and_l2 μ hHr_m (hΔ_m r hr)
      hHr_b (hΔ_b r hr) (hΔ_nonpos r hr) (hG_m r hr) hδ_nn (hgood r hr)
    have hm₀_le : m₀ ≤ m_r := by
      have h1 : 1 - p_max ≤ 1 - csdzGibbsExpect μ H_r ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) :=
        sub_le_sub_left (hlf r hr) 1
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hfl.2.1.1
    let Φ' : Fin n → Ω → ℝ := fun i ↦ csdzGibbsCentered μ H_next Z_G (O i)
    let Φ : Fin n → Ω → ℝ := fun i ↦ csdzGibbsCentered μ H_r Z_G (O i)
    let Y : Ω → ℝ := fun ω ↦ Real.exp (Δ r ω) - 1
    let d_j : Fin n → ℝ := fun j ↦ csdzGibbsCov μ H_r (Φ j) Y / m_r
    have hshift_j : ∀ (j : Fin n) (ω : Ω), Φ' j ω - Φ j ω = -d_j j := fun j ω ↦ by
      dsimp only [Φ', Φ, d_j]
      rw [hsucc]
      have h := (hsh.2.2 Z_G (hO_m j) (hO_b j)).2 ω
      dsimp only [Y] at h ⊢
      exact h
    obtain ⟨hm_p', B_p', _, hb_p'⟩ := hfinset_prod_mb (H_f := H_next) Finset.univ
    obtain ⟨hm_p0, B_p0, _, hb_p0⟩ := hfinset_prod_mb (H_f := H_r) Finset.univ
    have h1 : csdzGibbsExpect μ H_next (fun ω ↦ ∏ i : Fin n, Φ' i ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω) =
        csdzGibbsCov μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω) Y / m_r := by
      rw [hsucc]
      exact hsh.2.1 hm_p' hb_p'
    have hmix_int : ∀ j : Fin n, Integrable (fun ω ↦ Real.exp (H_r ω) *
        ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))) μ := fun j ↦ by
      obtain ⟨hm_l, B_l, hBl_nn, hb_l⟩ :=
        hfinset_prod_mb (H_f := H_next) (Finset.univ.filter (fun i : Fin n ↦ i < j))
      obtain ⟨hm_g, B_g, _, hb_g⟩ :=
        hfinset_prod_mb (H_f := H_r) (Finset.univ.filter (fun i : Fin n ↦ j < i))
      exact hint_r (csdz_mul_m hm_l hm_g) (B_X := B_l * B_g) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hb_l ω) (hb_g ω) (abs_nonneg _) hBl_nn
    have h2 : csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ i ω) =
        -(∑ j : Fin n, csdzGibbsCov μ H_r (Φ j) Y *
          csdzGibbsExpect μ H_r (fun ω ↦
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))) / m_r := by
      unfold csdzGibbsExpect
      rw [← sub_div, ← integral_sub (hint_r hm_p' hb_p') (hint_r hm_p0 hb_p0)]
      have hpt : (fun ω ↦ Real.exp (H_r ω) * (∏ i : Fin n, Φ' i ω) -
            Real.exp (H_r ω) * (∏ i : Fin n, Φ i ω)) =
          fun ω ↦ ∑ j : Fin n, (-d_j j) * (Real.exp (H_r ω) *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))) := by
        funext ω
        rw [← mul_sub, fin_prod_sub_prod_eq_sum_csdz n (fun i ↦ Φ' i ω) (fun i ↦ Φ i ω),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hshift_j j ω]; ring
      rw [hpt, integral_finsetSum _ (fun j _ ↦ (hmix_int j).const_mul (-d_j j)), Finset.sum_div]
      have hsum_eq : (∑ j : Fin n,
            (∫ ω, -d_j j * (Real.exp (H_r ω) *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))) ∂μ) /
              csdzGibbsPartition μ H_r) =
          ∑ j : Fin n, -(csdzGibbsCov μ H_r (Φ j) Y *
            ((∫ ω, Real.exp (H_r ω) *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω)) ∂μ) /
              csdzGibbsPartition μ H_r)) / m_r := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]
        dsimp only [d_j]
        field_simp [hZ_r.ne', hm_r_pos.ne']
      rw [hsum_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    have htot : csdzGibbsExpect μ H_next (fun ω ↦ ∏ i : Fin n, Φ' i ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ i ω) =
        (csdzGibbsCov μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω) Y -
          ∑ j : Fin n, csdzGibbsCov μ H_r (Φ j) Y *
            csdzGibbsExpect μ H_r (fun ω ↦
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))) / m_r := by
      calc _ = (csdzGibbsExpect μ H_next (fun ω ↦ ∏ i : Fin n, Φ' i ω) -
            csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω)) +
          (csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω) -
            csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ i ω)) := by ring
        _ = _ := by rw [h1, h2]; ring
    dsimp only
    change |csdzGibbsExpect μ H_next (fun ω ↦ ∏ i : Fin n, Φ' i ω) -
        csdzGibbsExpect μ H_r (fun ω ↦ ∏ i : Fin n, Φ i ω)| ≤ stepErr
    rw [htot, abs_div, abs_of_pos hm_r_pos]
    have hnum_le : |csdzGibbsCov μ H_r (fun ω ↦ ∏ i : Fin n, Φ' i ω) Y -
          ∑ j : Fin n, csdzGibbsCov μ H_r (Φ j) Y *
            csdzGibbsExpect μ H_r (fun ω ↦
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))| ≤
        (C_prod + (n : ℝ) * C_1pt * M_mix) / ((R : ℝ) ^ 4 * β_G) := by
      refine (abs_sub _ _).trans ?_
      have hsum_bd : |∑ j : Fin n, csdzGibbsCov μ H_r (Φ j) Y *
            csdzGibbsExpect μ H_r (fun ω ↦
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))| ≤
          (n : ℝ) * (C_1pt / ((R : ℝ) ^ 4 * β_G) * M_mix) := by
        calc _ ≤ ∑ j : Fin n, |csdzGibbsCov μ H_r (Φ j) Y *
              csdzGibbsExpect μ H_r (fun ω ↦
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), Φ' i ω) *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), Φ i ω))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, (C_1pt / ((R : ℝ) ^ 4 * β_G) * M_mix) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (hconn_1pt r hr j) (hmix_bdd r hr j) (abs_nonneg _) (by positivity)
          _ = (n : ℝ) * (C_1pt / ((R : ℝ) ^ 4 * β_G) * M_mix) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc _ ≤ C_prod / ((R : ℝ) ^ 4 * β_G) +
            (n : ℝ) * (C_1pt / ((R : ℝ) ^ 4 * β_G) * M_mix) :=
            add_le_add (hconn_prod r hr) hsum_bd
        _ = (C_prod + (n : ℝ) * C_1pt * M_mix) / ((R : ℝ) ^ 4 * β_G) := by
            field_simp [hR_pos.ne', hβ_pos.ne']
    calc _ ≤ ((C_prod + (n : ℝ) * C_1pt * M_mix) / ((R : ℝ) ^ 4 * β_G)) / m_r :=
          div_le_div_of_nonneg_right hnum_le hm_r_pos.le
      _ ≤ ((C_prod + (n : ℝ) * C_1pt * M_mix) / ((R : ℝ) ^ 4 * β_G)) / m₀ :=
          div_le_div_of_nonneg_left (by positivity) hm₀_pos hm₀_le
      _ = stepErr := by
          dsimp only [stepErr]; field_simp [hm₀_pos.ne', hR_pos.ne', hβ_pos.ne']
  have htel_le : ∀ k ≤ K,
      let H_k := csdzStepAction A_base Δ k
      |csdzGibbsExpect μ H_k (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_k Z_G (O i) ω) -
        csdzGibbsExpect μ H_0 (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_0 Z_G (O i) ω)| ≤
        (k : ℝ) * stepErr := by
    intro k hk
    induction k with
    | zero => simp [H_0]
    | succ j ih =>
        have hjK : j < K := Nat.lt_of_succ_le hk
        have htri := abs_sub_le
          (csdzGibbsExpect μ (csdzStepAction A_base Δ (j + 1))
            (fun ω ↦ ∏ i : Fin n,
              csdzGibbsCentered μ (csdzStepAction A_base Δ (j + 1)) Z_G (O i) ω))
          (csdzGibbsExpect μ (csdzStepAction A_base Δ j)
            (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ (csdzStepAction A_base Δ j) Z_G (O i) ω))
          (csdzGibbsExpect μ H_0
            (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_0 Z_G (O i) ω))
        calc _ ≤ _ := htri
          _ ≤ stepErr + (j : ℝ) * stepErr := add_le_add (hstep_bd j hjK) (ih (Nat.le_of_lt hjK))
          _ = ((j + 1 : ℕ) : ℝ) * stepErr := by push_cast; ring
  have hK_cubic : (K : ℝ) ≤ 1296 * (n : ℝ) * (R : ℝ) ^ 3 := by
    have hle : K ≤ 1296 * n * R ^ 3 :=
      hK_shell.trans (plaqDistShell_surface_card_le_cubic.2.2.1 x hR1)
    exact_mod_cast hle
  have hstep_nn : 0 ≤ stepErr := by dsimp only [stepErr]; positivity
  refine ⟨hm₀_pos, ?_⟩
  calc |csdzGibbsExpect μ H_K (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_K Z_G (O i) ω) -
        csdzGibbsExpect μ H_0 (fun ω ↦ ∏ i : Fin n, csdzGibbsCentered μ H_0 Z_G (O i) ω)|
      ≤ (K : ℝ) * stepErr := htel_le K le_rfl
    _ ≤ (1296 * (n : ℝ) * (R : ℝ) ^ 3) * stepErr := mul_le_mul_of_nonneg_right hK_cubic hstep_nn
    _ = 1296 * (n : ℝ) * (C_prod + (n : ℝ) * C_1pt * M_mix) / (m₀ * (R : ℝ) * β_G) := by
        dsimp only [stepErr]
        field_simp [hm₀_pos.ne', hR_pos.ne', hβ_pos.ne']

/-! ## Section 4 (`CSDZ4`): Canonical UV Collar Radius `uvCollarRadius` & Rate-Zero Limit -/

/-- Canonical UV collar radius `⌊δ_s / (8 * twoLoopSpacing ℓ_conf M₁ m)⌋` at rung `m`. -/
def uvCollarRadius (ℓ_conf : ℝ) (M₁ : ℕ) (δ_s : ℝ) (m : ℕ) : ℕ :=
  Nat.floor (δ_s / (8 * twoLoopSpacing ℓ_conf M₁ m))

/-- **`CSDZ4` (`uvCollarRadius_tendsto_and_rate_zero` — zero open hypotheses):**
    Along the Caswell–Jones two-loop UV schedule `(twoLoopSpacing ℓ_conf M₁, twoLoopTorusSide M₁ K,
    twoLoopBetaSchedule G L β_cross δβ)`:
    1. Eventually `1 ≤ R_m`, `δ_s / (16 * a_m) ≤ R_m ≤ δ_s / (8 * a_m)`, and
       `4 * R_m < twoLoopTorusSide M₁ K m` (strict contractibility on `cube4 M_m`);
    2. For every `y ∈ offDiagShell4D n δ_s` inside `∀ i, euclidNormSq4 (y i) ≤ r_UV ^ 2`, eventually
       distinct insertion cell sites satisfy `2 * R_m + 2 ≤ torusInfDist M_m (σ i) (σ j)`;
    3. `Tendsto (fun m ↦ (R_m m : ℝ)) atTop atTop`, and for any `C₁, C₂, C_span : ℝ` and `0 < κ`,
       `C₁ / (R_m * β_G m) + C₂ / (R_m ^ 5 * (β_G m) ^ 2) + C_span * exp(-κ * R_m) → 0`. -/
theorem uvCollarRadius_tendsto_and_rate_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf δ_s r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 < δ_s) (hr_UV : 0 ≤ r_UV)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (n : ℕ) (C₁ C₂ C_span : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let M_lat := twoLoopTorusSide M₁ K
    let R_lat := uvCollarRadius ℓ_conf M₁ δ_s
    let β_lat := twoLoopBetaSchedule G L β_cross δβ
    (∀ᶠ m : ℕ in atTop,
      1 ≤ R_lat m ∧
      δ_s / (16 * a_lat m) ≤ (R_lat m : ℝ) ∧
      (R_lat m : ℝ) ≤ δ_s / (8 * a_lat m) ∧
      4 * R_lat m < M_lat m) ∧
    (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ_s,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
      ∀ i j : Fin n, i ≠ j →
        2 * R_lat m + 2 ≤ torusInfDist (M_lat m)
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y i))
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y j))) ∧
    Tendsto (fun m : ℕ ↦ (R_lat m : ℝ)) atTop atTop ∧
    Tendsto (fun m : ℕ ↦
      C₁ / ((R_lat m : ℝ) * β_lat m) +
        C₂ / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) +
        C_span * Real.exp (-(κ * (R_lat m : ℝ)))) atTop (𝓝 0) := by
  intro a_lat M_lat R_lat β_lat
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := ha_props.1
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := ha_props.2.2.2
  have hIR : Tendsto (fun m : ℕ ↦ (M_lat m : ℝ) * a_lat m) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have hβ_top : Tendsto β_lat atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
  let q_seq : ℕ → ℝ := fun m ↦ δ_s / (8 * a_lat m)
  have hq_eq : ∀ m : ℕ, q_seq m = (δ_s / (8 * ℓ_conf)) * (dyadicConfBase M₁ m : ℝ) := fun m ↦ by
    dsimp only [q_seq, a_lat]
    have hprod : (dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m = ℓ_conf :=
      ha_props.2.1 m
    have ha_m_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := ha_pos m
    have h8a : (8 * twoLoopSpacing ℓ_conf M₁ m) ≠ 0 := (mul_pos (by norm_num) ha_m_pos).ne'
    have h8ℓ : (8 * ℓ_conf) ≠ 0 := (mul_pos (by norm_num) hℓ).ne'
    rw [div_mul_eq_mul_div, eq_div_iff h8ℓ, div_mul_eq_mul_div, div_eq_iff h8a]
    linear_combination (-(8 * δ_s)) * hprod
  have hbase_top : Tendsto (fun m : ℕ ↦ (dyadicConfBase M₁ m : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hM1_r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
    refine tendsto_atTop_mono (fun m ↦ ?_) hpow
    unfold dyadicConfBase
    push_cast
    nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m]
  have hq_top : Tendsto q_seq atTop atTop := by
    have h1 := Tendsto.const_mul_atTop
      (div_pos hδ (mul_pos (by norm_num) hℓ) : (0 : ℝ) < δ_s / (8 * ℓ_conf)) hbase_top
    exact h1.congr fun m ↦ (hq_eq m).symm
  have hR_le_q : ∀ m : ℕ, (R_lat m : ℝ) ≤ q_seq m := fun m ↦
    Nat.floor_le (div_nonneg hδ.le (mul_pos (by norm_num) (ha_pos m)).le)
  have hq_lt_R1 : ∀ m : ℕ, q_seq m - 1 < (R_lat m : ℝ) := fun m ↦ by
    have h := Nat.lt_floor_add_one (q_seq m)
    dsimp only [R_lat, uvCollarRadius, a_lat, q_seq] at h ⊢
    linarith
  have hR_top : Tendsto (fun m : ℕ ↦ (R_lat m : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [hq_top.eventually (eventually_ge_atTop (B + 1))] with m hm
    linarith [hq_lt_R1 m]
  have hev_geom : ∀ᶠ m : ℕ in atTop,
      1 ≤ R_lat m ∧
      δ_s / (16 * a_lat m) ≤ (R_lat m : ℝ) ∧
      (R_lat m : ℝ) ≤ δ_s / (8 * a_lat m) ∧
      4 * R_lat m < M_lat m := by
    filter_upwards [hq_top.eventually (eventually_ge_atTop 2),
      hIR.eventually (eventually_gt_atTop δ_s)] with m hq2 hIR_m
    have hR_gt1 : (1 : ℝ) < (R_lat m : ℝ) := by linarith [hq_lt_R1 m]
    have hR1 : 1 ≤ R_lat m := by
      have hlt : (0 : ℕ) < R_lat m := by exact_mod_cast (zero_lt_one.trans hR_gt1)
      omega
    have hhalf : δ_s / (16 * a_lat m) ≤ (R_lat m : ℝ) := by
      have hq_half : δ_s / (16 * a_lat m) = q_seq m / 2 := by
        dsimp only [q_seq]; field_simp [(ha_pos m).ne']; ring
      rw [hq_half]
      linarith [hq_lt_R1 m]
    have h4R_lt : 4 * R_lat m < M_lat m := by
      have hle1 : (R_lat m : ℝ) * (8 * a_lat m) ≤ δ_s :=
        (le_div_iff₀ (mul_pos (by norm_num) (ha_pos m) : (0 : ℝ) < 8 * a_lat m)).mp (hR_le_q m)
      have hmul_lt : ((4 * R_lat m : ℕ) : ℝ) * a_lat m < (M_lat m : ℝ) * a_lat m := by
        push_cast; linarith
      have hlt_r : ((4 * R_lat m : ℕ) : ℝ) < (M_lat m : ℝ) := by
        nlinarith [ha_pos m, hmul_lt]
      exact_mod_cast hlt_r
    exact ⟨hR1, hhalf, hR_le_q m, h4R_lt⟩
  have hev_disj : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ_s,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
      ∀ i j : Fin n, i ≠ j →
        2 * R_lat m + 2 ≤ torusInfDist (M_lat m)
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y i))
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y j)) := by
    have hsep := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
      M_lat (fun _ ↦ 1) a_lat ha_pos ha_zero (by simpa using ha_zero) hIR n hδ
    have ha_small : ∀ᶠ m : ℕ in atTop, a_lat m ≤ δ_s / 24 :=
      ha_zero.eventually (eventually_le_nhds (by positivity))
    have hbox_uv : ∀ᶠ m : ℕ in atTop, 4 * r_UV ≤ (M_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_ge_atTop (4 * r_UV))
    filter_upwards [hsep, ha_small, hbox_uv] with m hm_sep hm_a hm_uv y hy_sh hy_uv i j hij
    have hy_ball : y ∈ ballN n ((M_lat m : ℝ) * a_lat m / 4) := fun k ↦
      (hy_uv k).trans (pow_le_pow_left₀ hr_UV (by linarith) 2)
    have hdist_r := (hm_sep y hy_sh hy_ball).2.2 i j hij
    have hR_le1 : (R_lat m : ℝ) * (8 * a_lat m) ≤ δ_s :=
      (le_div_iff₀ (mul_pos (by norm_num) (ha_pos m) : (0 : ℝ) < 8 * a_lat m)).mp (hR_le_q m)
    have hlhs : a_lat m * ((2 * R_lat m + 2 : ℕ) : ℝ) ≤ δ_s / 3 := by
      push_cast; linarith
    have hle_mul : a_lat m * ((2 * R_lat m + 2 : ℕ) : ℝ) ≤
        a_lat m * (torusInfDist (M_lat m)
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y i))
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y j)) : ℝ) :=
      hlhs.trans hdist_r
    have hle_cast : ((2 * R_lat m + 2 : ℕ) : ℝ) ≤
        (torusInfDist (M_lat m)
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y i))
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y j)) : ℝ) := by
      nlinarith [ha_pos m, hle_mul]
    exact_mod_cast hle_cast
  have hrate_zero : Tendsto (fun m : ℕ ↦
      C₁ / ((R_lat m : ℝ) * β_lat m) +
        C₂ / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) +
        C_span * Real.exp (-(κ * (R_lat m : ℝ)))) atTop (𝓝 0) := by
    have hR_inv : Tendsto (fun m : ℕ ↦ ((R_lat m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hR_top
    have hβ_inv : Tendsto (fun m : ℕ ↦ (β_lat m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hβ_top
    have ht1 : Tendsto (fun m : ℕ ↦ C₁ / ((R_lat m : ℝ) * β_lat m)) atTop (𝓝 0) := by
      have h := (hR_inv.mul hβ_inv).const_mul C₁
      rw [mul_zero, mul_zero] at h
      refine h.congr fun m ↦ ?_
      rw [div_eq_mul_inv, mul_inv]
    have ht2 : Tendsto (fun m : ℕ ↦ C₂ / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2)) atTop (𝓝 0) := by
      have h := ((hR_inv.pow 5).mul (hβ_inv.pow 2)).const_mul C₂
      simp only [zero_pow (by decide : 5 ≠ 0), zero_pow two_ne_zero, mul_zero] at h
      refine h.congr fun m ↦ ?_
      rw [div_eq_mul_inv, mul_inv, inv_pow, inv_pow]
    have ht3 : Tendsto (fun m : ℕ ↦ C_span * Real.exp (-(κ * (R_lat m : ℝ)))) atTop (𝓝 0) := by
      have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hκ hR_top)
      have h := hexp.const_mul C_span
      rwa [mul_zero] at h
    have h12 := ht1.add ht2
    rw [add_zero] at h12
    have h123 := h12.add ht3
    rwa [add_zero] at h123
  exact ⟨hev_geom, hev_disj, hR_top, hrate_zero⟩

/-! ## Section 5 (`CSDZ5`): End-to-End `hsite_diff_uv`, AF, & UV-Ball `latticeSchwinger` -/

private lemma uvBall_twoPoint_shell_and_normSq_csdz
    {r r_UV δ : ℝ} (hr : 0 < r) (hr_uv : r ≤ r_UV / 2)
    (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    (x : SpacetimeN 2)
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    x ∈ offDiagShell4D 2 (r / 2) ∧ ∀ i : Fin 2, euclidNormSq4 (x i) ≤ r_UV ^ 2 := by
  have hx_shell : x ∈ offDiagShell4D 2 (r / 2) := by
    intro i j hij
    have h0_sq : (x 0 0) ^ 2 ≤ δ ^ 2 := by
      have hx0' := hx0; rw [euclidNormSq4_eq] at hx0'
      nlinarith [sq_nonneg (x 0 1), sq_nonneg (x 0 2), sq_nonneg (x 0 3)]
    have h1_sq : (x 1 0 - r) ^ 2 ≤ δ ^ 2 := by
      have hx1' := hx1; rw [euclidNormSq4_eq] at hx1'
      have hs0 : (x 1 - ![r, 0, 0, 0]) 0 = x 1 0 - r := by simp
      rw [hs0] at hx1'
      nlinarith [sq_nonneg ((x 1 - ![r, 0, 0, 0]) 1),
        sq_nonneg ((x 1 - ![r, 0, 0, 0]) 2),
        sq_nonneg ((x 1 - ![r, 0, 0, 0]) 3)]
    have hsep0 : r / 2 ≤ x 1 0 - x 0 0 := by
      have h0u := (abs_le_of_sq_le_sq' h0_sq hδ.le).2
      have h1l := (abs_le_of_sq_le_sq' h1_sq hδ.le).1
      linarith
    have h01 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := by
      rw [euclidNormSq4_eq]
      have hs : (x 0 - x 1) 0 = x 0 0 - x 1 0 := rfl
      rw [hs]
      nlinarith [sq_nonneg ((x 0 - x 1) 1), sq_nonneg ((x 0 - x 1) 2),
        sq_nonneg ((x 0 - x 1) 3), hsep0, hr]
    have h10 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 1 - x 0) := by
      rw [euclidNormSq4_eq]
      have hs : (x 1 - x 0) 0 = x 1 0 - x 0 0 := rfl
      rw [hs]
      nlinarith [sq_nonneg ((x 1 - x 0) 1), sq_nonneg ((x 1 - x 0) 2),
        sq_nonneg ((x 1 - x 0) 3), hsep0, hr]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h10
    · exact (hij rfl).elim
  refine ⟨hx_shell, fun i ↦ ?_⟩
  have h2r_le : 2 * r ≤ r_UV := by linarith
  fin_cases i
  · exact hx0.trans (pow_le_pow_left₀ hδ.le (by linarith) 2)
  · have hx1_2r : euclidNormSq4 (x 1) ≤ (2 * r) ^ 2 := by
      have hx1' := hx1
      rw [euclidNormSq4_eq] at hx1' ⊢
      have hpw : ∀ μ : Fin 4,
          (x 1 μ) ^ 2 ≤ 2 * ((x 1 - ![r, 0, 0, 0]) μ) ^ 2 +
            2 * ((![r, 0, 0, 0] : Spacetime4) μ) ^ 2 := fun μ ↦ by
        have hsub : (x 1 - ![r, 0, 0, 0]) μ = x 1 μ - (![r, 0, 0, 0] : Spacetime4) μ := rfl
        rw [hsub]
        nlinarith [sq_nonneg ((x 1 μ - (![r, 0, 0, 0]) μ) - (![r, 0, 0, 0] : Spacetime4) μ)]
      have hsum := Finset.sum_le_sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦ hpw μ
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hr_vec : ∑ μ : Fin 4, ((![r, 0, 0, 0] : Spacetime4) μ) ^ 2 = r ^ 2 := by
        simp [Fin.sum_univ_four]
      rw [hr_vec] at hsum
      simp only [Fin.sum_univ_four] at hsum
      nlinarith [hsum, hx1', h4δ, hδ]
    exact hx1_2r.trans (pow_le_pow_left₀ (by positivity) h2r_le 2)

/-- **`CSDZ5a` (`hsite_diff_uv_and_af_of_collar_dqdz_2pt`):**
    Combines `CSDZ3a` (`plaqDistShell` `K_m ≤ 2592 * R_m³` zero-blowup `DQDZ` telescope) and
    `CSDZ4` (`uvCollarRadius` rate-zero convergence) on `linkHaar4D G_sc (cube4 M_m)` to discharge
    **both** `hsite_diff_uv` on the UV ball `0 < δ_s ≤ r_UV`, `‖y i‖² ≤ r_UV²` **and** the exact
    off-diagonal short-distance two-point asymptotic-freedom conclusion of
    `quotient_offDiag_hLat_af_general_cover` (`LCCB4`) along any subsequence `StrictMono ν`! -/
theorem hsite_diff_uv_and_af_of_collar_dqdz_2pt
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hr_UV : 0 < r_UV) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (β_sc Z_sc : ℕ → ℝ) (G_model : ℝ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hLat_af_sc : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (hcollar_dqdz : ∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
      ∃ (δ_step p_max C_tri C_1pt C_span κ : ℝ) (ε_op : ℕ → ℝ),
        0 ≤ δ_step ∧ p_max < 1 ∧ 0 ≤ C_tri ∧ 0 ≤ C_1pt ∧ 0 ≤ C_span ∧ 0 < κ ∧
        Tendsto ε_op atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let R_m := uvCollarRadius ℓ_conf M₁ δ_s m
          let μ := linkHaar4D G_sc (cube4 M_m)
          let σ : Fin 2 → Site4D (cube4 M_m) := fun i ↦ idxSite (cube4 M_m) (cellIdx a_m 2 y i)
          ∃ (K_col : ℕ) (A_base : (Link4D (cube4 M_m) → G_sc) → ℝ)
            (Δ : ℕ → (Link4D (cube4 M_m) → G_sc) → ℝ)
            (G_p : ℕ → Set (Link4D (cube4 M_m) → G_sc))
            (O : Fin 2 → (Link4D (cube4 M_m) → G_sc) → ℝ)
            (B_A B_O : ℝ) (B_Δ : ℕ → ℝ),
            K_col ≤ (plaqDistShell M_m σ R_m).card ∧
            AEStronglyMeasurable A_base μ ∧ (∀ U, |A_base U| ≤ B_A) ∧
            (∀ r < K_col, AEStronglyMeasurable (Δ r) μ) ∧
            (∀ r < K_col, ∀ U, |Δ r U| ≤ B_Δ r) ∧
            (∀ r < K_col, ∀ U, Δ r U ≤ 0) ∧
            (∀ r < K_col, MeasurableSet (G_p r)) ∧
            (∀ r < K_col, ∀ U ∈ G_p r, -δ_step ≤ Δ r U) ∧
            (∀ r < K_col,
              csdzGibbsExpect μ (csdzStepAction A_base Δ r)
                ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ p_max) ∧
            (∀ i : Fin 2, AEStronglyMeasurable (O i) μ) ∧
            (∀ i : Fin 2, ∀ U, |O i U| ≤ B_O) ∧
            (∀ r < K_col,
              let H_r := csdzStepAction A_base Δ r
              let Φ₀ := csdzGibbsCentered μ H_r Z_G (O 0)
              let Φ₁ := csdzGibbsCentered μ H_r Z_G (O 1)
              let m_r := csdzGibbsExpect μ H_r (fun U ↦ Real.exp (Δ r U))
              |csdzGibbsCov μ H_r Φ₁ (fun U ↦ Φ₀ U * (Real.exp (Δ r U) - m_r))| ≤
                C_tri / ((R_m : ℝ) ^ 4 * β_m)) ∧
            (∀ r < K_col, ∀ i : Fin 2,
              let H_r := csdzStepAction A_base Δ r
              |csdzGibbsCov μ H_r (csdzGibbsCentered μ H_r Z_G (O i))
                  (fun U ↦ Real.exp (Δ r U) - 1)| ≤ C_1pt / ((R_m : ℝ) ^ 4 * β_m)) ∧
            |siteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m
                (rescaledCubeField L.carrier Z_G β_m (cube4 M_m)) 2 y -
              csdzGibbsExpect μ (csdzStepAction A_base Δ 0)
                (fun U ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O 0) U *
                  csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O 1) U)| +
            |csdzGibbsExpect μ (csdzStepAction A_base Δ K_col)
                (fun U ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O 0) U *
                  csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O 1) U) -
              siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m
                (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 M_m)) 2 y| ≤
              C_span * Real.exp (-(κ * (R_m : ℝ))) + ε_op m) :
    (∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                (twoLoopBetaSchedule G L β_cross δβ (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  have hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1
  have hsite_uv : ∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m := by
    intro δ_s hδ hδ_uv
    obtain ⟨δ_step, p_max, C_tri, C_1pt, C_span, κ, ε_op, hδ_nn, hp_lt1, hCtri, hC1, _hCs, hκ,
      hε_op_zero, hev_col⟩ := hcollar_dqdz hδ hδ_uv
    let m₀ : ℝ := Real.exp (-δ_step) * (1 - p_max)
    have hm₀_pos : 0 < m₀ := mul_pos (Real.exp_pos _) (sub_pos.mpr hp_lt1)
    let R_lat := uvCollarRadius ℓ_conf M₁ δ_s
    let β_lat := twoLoopBetaSchedule G L β_cross δβ
    have huv := uvCollarRadius_tendsto_and_rate_zero (M₁ := M₁) L hℓ hδ hr_UV.le hK_top hβc
      hδ_lo 2
      (2592 * C_tri / m₀) (2592 * C_1pt ^ 2 / m₀ ^ 2) C_span hκ
    let ε_seq : ℕ → ℝ := fun m ↦
      ((2592 * C_tri / m₀) / ((R_lat m : ℝ) * β_lat m) +
        (2592 * C_1pt ^ 2 / m₀ ^ 2) / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) +
        C_span * Real.exp (-(κ * (R_lat m : ℝ)))) + ε_op m
    have hε_zero : Tendsto ε_seq atTop (𝓝 0) := by
      have h := huv.2.2.2.add hε_op_zero
      rwa [add_zero] at h
    refine ⟨ε_seq, hε_zero, ?_⟩
    filter_upwards [huv.1, hev_col] with m hm_geom hm_col y hy_sh hy_uv
    set M_m := twoLoopTorusSide M₁ K m
    set a_m := twoLoopSpacing ℓ_conf M₁ m
    set β_m := twoLoopBetaSchedule G L β_cross δβ m
    set Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
    set μ := linkHaar4D G_sc (cube4 M_m)
    have : IsProbabilityMeasure μ := by dsimp only [μ]; unfold linkHaar4D; infer_instance
    obtain ⟨K_col, A_base, Δ, G_p, O, B_A, B_O, B_Δ, hK_sh, hA_m, hA_b, hΔ_m, hΔ_b, hΔ_np,
      hG_m, hgood, hlf, hO_m, hO_b, htri_bd, h1pt_bd, hcut_op⟩ := hm_col y hy_sh hy_uv
    have htel := (collar_plaqShell_zeroBlowup_twoPoint_le μ
      (fun i ↦ idxSite (cube4 M_m) (cellIdx a_m 2 y i)) hm_geom.1 hK_sh hA_m hA_b Δ B_Δ
      hΔ_m hΔ_b hΔ_np G_p hG_m hδ_nn hp_lt1 hgood hlf Z_G hO_m hO_b (hβ_pos m) hCtri hC1
      htri_bd h1pt_bd).2
    set S_G := siteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m
      (rescaledCubeField L.carrier Z_G β_m (cube4 M_m)) 2 y
    set E_0 := csdzGibbsExpect μ (csdzStepAction A_base Δ 0)
      (fun U ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O 0) U *
        csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O 1) U)
    set E_K := csdzGibbsExpect μ (csdzStepAction A_base Δ K_col)
      (fun U ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O 0) U *
        csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O 1) U)
    set S_sc := siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m
      (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 M_m)) 2 y
    have htri3 : |S_G - S_sc| ≤ |S_G - E_0| + |E_K - E_0| + |E_K - S_sc| := by
      have h1 := abs_sub_le S_G E_0 S_sc
      have h2 := abs_sub_le E_0 E_K S_sc
      rw [abs_sub_comm E_0 E_K] at h2
      linarith
    have hR_ne : (R_lat m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_geom.1).ne'
    have hβ_ne : β_lat m ≠ 0 := (hβ_pos m).ne'
    have halg : 2592 * C_tri / (m₀ * (R_lat m : ℝ) * β_m) +
        2592 * C_1pt ^ 2 / (m₀ ^ 2 * (R_lat m : ℝ) ^ 5 * β_m ^ 2) =
        (2592 * C_tri / m₀) / ((R_lat m : ℝ) * β_lat m) +
          (2592 * C_1pt ^ 2 / m₀ ^ 2) / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) := by
      dsimp only [β_m, β_lat]
      field_simp [hm₀_pos.ne', hR_ne, hβ_ne]
    dsimp only [ε_seq]
    linarith [htri3, htel, hcut_op, halg]
  refine ⟨hsite_uv, fun ε hε ↦ ?_⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_sc (ε / 2) (half_pos hε)
  set r₁ : ℝ := min r₀ (r_UV / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (half_pos hr_UV)
  refine ⟨r₁, hr₁_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
  have hr_le_r₀ : r ≤ r₀ := hr_le.trans (min_le_left _ _)
  have hr_le_uv2 : r ≤ r_UV / 2 := hr_le.trans (min_le_right _ _)
  obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_uv (half_pos hr) (by linarith)
  let W_r : ℝ := 1 + r ^ 8 * (Real.log (1 / r)) ^ 2
  have hW_pos : 0 < W_r := by dsimp [W_r]; positivity
  have hε_small : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ (ε / 2) / W_r :=
    hε_zero.eventually (eventually_le_nhds (div_pos (half_pos hε) hW_pos))
  have hev_m : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
          G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    filter_upwards [hr₀ r hr hr_le_r₀ hδ h4δ, hev_diff, hε_small] with
      m hm_af hm_diff hm_ε x hx0 hx1
    obtain ⟨hx_shell, hx_uv⟩ := uvBall_twoPoint_shell_and_normSq_csdz hr hr_le_uv2 hδ h4δ x hx0 hx1
    have hd := hm_diff x hx_shell hx_uv
    have haf := hm_af x hx0 hx1
    have htri := abs_sub_le
      (siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 x)
      (siteCorr F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 x)
      (G_model (euclidNorm4 (x 0 - x 1)))
    have hfac_nn : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 := by positivity
    have hterm1 : r ^ 8 * (Real.log (1 / r)) ^ 2 * ε_seq m ≤ ε / 2 := by
      have hε_nn : 0 ≤ ε_seq m := (abs_nonneg _).trans hd
      calc r ^ 8 * (Real.log (1 / r)) ^ 2 * ε_seq m
          ≤ W_r * ((ε / 2) / W_r) :=
            mul_le_mul (le_add_of_nonneg_left zero_le_one) hm_ε hε_nn hW_pos.le
        _ = ε / 2 := mul_div_cancel₀ _ hW_pos.ne'
    have hcomb := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hd le_rfl)) hfac_nn
    rw [mul_add] at hcomb
    exact hcomb.trans ((add_le_add hterm1 haf).trans_eq (add_halves ε))
  exact hν.tendsto_atTop.eventually hev_m

/-- **`CSDZ5b` (`allArity_schwinger_uvBall_of_collar_dqdz`):**
    All-arity (`∀ n : ℕ`) UV-ball `latticeSchwinger` convergence (`ALCC3`) discharged from
    `CSDZ3b` (`plaqDistShell` `K_m ≤ 1296 * n * R_m³` non-positive `DQDZ` all-arity telescope) +
    `CSDZ4` (`uvCollarRadius` rate-zero convergence)! -/
theorem allArity_schwinger_uvBall_of_collar_dqdz
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf r_UV δ R_supp : ℝ} (hℓ : 0 < ℓ_conf) (hr_UV : 0 < r_UV)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (β_sc Z_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {n : ℕ} (F : OffDiagSchwartzSubmodule n)
    (hsep : IsOffDiagWithSep n δ R_supp F.1)
    (_hδ_le : δ ≤ r_UV) (hR_le : R_supp ≤ r_UV)
    {δ_step p_max C_prod C_1pt M_mix C_span κ : ℝ} {ε_op : ℕ → ℝ}
    (hδ_nn : 0 ≤ δ_step) (hp_lt1 : p_max < 1)
    (hCprod : 0 ≤ C_prod) (hC1 : 0 ≤ C_1pt) (hM_nn : 0 ≤ M_mix) (hκ : 0 < κ)
    (hε_op_zero : Tendsto ε_op atTop (𝓝 0))
    (hcollar_n : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let β_m := twoLoopBetaSchedule G L β_cross δβ m
      let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
      let R_m := uvCollarRadius ℓ_conf M₁ δ m
      let μ := linkHaar4D G_sc (cube4 M_m)
      let σ : Fin n → Site4D (cube4 M_m) := fun i ↦ idxSite (cube4 M_m) (cellIdx a_m n y i)
      ∃ (K_col : ℕ) (A_base : (Link4D (cube4 M_m) → G_sc) → ℝ)
        (Δ : ℕ → (Link4D (cube4 M_m) → G_sc) → ℝ)
        (G_p : ℕ → Set (Link4D (cube4 M_m) → G_sc))
        (O : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ)
        (B_A B_O : ℝ) (B_Δ : ℕ → ℝ),
        K_col ≤ (plaqDistShell M_m σ R_m).card ∧
        AEStronglyMeasurable A_base μ ∧ (∀ U, |A_base U| ≤ B_A) ∧
        (∀ r < K_col, AEStronglyMeasurable (Δ r) μ) ∧
        (∀ r < K_col, ∀ U, |Δ r U| ≤ B_Δ r) ∧
        (∀ r < K_col, ∀ U, Δ r U ≤ 0) ∧
        (∀ r < K_col, MeasurableSet (G_p r)) ∧
        (∀ r < K_col, ∀ U ∈ G_p r, -δ_step ≤ Δ r U) ∧
        (∀ r < K_col,
          csdzGibbsExpect μ (csdzStepAction A_base Δ r)
            ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ p_max) ∧
        (∀ i : Fin n, AEStronglyMeasurable (O i) μ) ∧
        (∀ i : Fin n, ∀ U, |O i U| ≤ B_O) ∧
        (∀ r < K_col,
          let H_r := csdzStepAction A_base Δ r
          let H_next := csdzStepAction A_base Δ (r + 1)
          |csdzGibbsCov μ H_r (fun U ↦ ∏ i : Fin n, csdzGibbsCentered μ H_next Z_G (O i) U)
              (fun U ↦ Real.exp (Δ r U) - 1)| ≤ C_prod / ((R_m : ℝ) ^ 4 * β_m)) ∧
        (∀ r < K_col, ∀ j : Fin n,
          let H_r := csdzStepAction A_base Δ r
          |csdzGibbsCov μ H_r (csdzGibbsCentered μ H_r Z_G (O j))
              (fun U ↦ Real.exp (Δ r U) - 1)| ≤ C_1pt / ((R_m : ℝ) ^ 4 * β_m)) ∧
        (∀ r < K_col, ∀ j : Fin n,
          let H_r := csdzStepAction A_base Δ r
          let H_next := csdzStepAction A_base Δ (r + 1)
          |csdzGibbsExpect μ H_r (fun U ↦
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j),
                csdzGibbsCentered μ H_next Z_G (O i) U) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i),
                csdzGibbsCentered μ H_r Z_G (O i) U))| ≤ M_mix) ∧
        |siteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m
            (rescaledCubeField L.carrier Z_G β_m (cube4 M_m)) n y -
          csdzGibbsExpect μ (csdzStepAction A_base Δ 0)
            (fun U ↦ ∏ i : Fin n,
              csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O i) U)| +
        |csdzGibbsExpect μ (csdzStepAction A_base Δ K_col)
            (fun U ↦ ∏ i : Fin n,
              csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O i) U) -
          siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 M_m)) n y| ≤
          C_span * Real.exp (-(κ * (R_m : ℝ))) + ε_op m) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))) n F.1 -
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) n F.1) atTop (𝓝 0) := by
  have hδ_pos : 0 < δ := hsep.1
  have hR_supp_pos : 0 < R_supp := hsep.2.1
  have hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1
  let m₀ : ℝ := Real.exp (-δ_step) * (1 - p_max)
  have hm₀_pos : 0 < m₀ := mul_pos (Real.exp_pos _) (sub_pos.mpr hp_lt1)
  let R_lat := uvCollarRadius ℓ_conf M₁ δ
  let β_lat := twoLoopBetaSchedule G L β_cross δβ
  let C_num : ℝ := 1296 * (n : ℝ) * (C_prod + (n : ℝ) * C_1pt * M_mix) / m₀
  have huv := uvCollarRadius_tendsto_and_rate_zero (M₁ := M₁) L hℓ hδ_pos hr_UV.le hK_top hβc
    hδ_lo n
    C_num 0 C_span hκ
  let ε_seq : ℕ → ℝ := fun m ↦
    (C_num / ((R_lat m : ℝ) * β_lat m) +
      0 / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) +
      C_span * Real.exp (-(κ * (R_lat m : ℝ)))) + ε_op m
  have hε_zero : Tendsto ε_seq atTop (𝓝 0) := by
    have h := huv.2.2.2.add hε_op_zero
    rwa [add_zero] at h
  have hsite_uv : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
      |siteCorr L.carrier.wilsonPlaq (β_lat m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
        siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
    filter_upwards [huv.1, hcollar_n] with m hm_geom hm_col y hy_sh hy_uv
    set M_m := twoLoopTorusSide M₁ K m
    set a_m := twoLoopSpacing ℓ_conf M₁ m
    set Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
    set μ := linkHaar4D G_sc (cube4 M_m)
    have : IsProbabilityMeasure μ := by dsimp only [μ]; unfold linkHaar4D; infer_instance
    obtain ⟨K_col, A_base, Δ, G_p, O, B_A, B_O, B_Δ, hK_sh, hA_m, hA_b, hΔ_m, hΔ_b, hΔ_np,
      hG_m, hgood, hlf, hO_m, hO_b, hprod_bd, h1pt_bd, hmix_bd, hcut_op⟩ := hm_col y hy_sh hy_uv
    have htel := (collar_plaqShell_zeroBlowup_allArity_le μ
      (fun i ↦ idxSite (cube4 M_m) (cellIdx a_m n y i)) hm_geom.1 hK_sh hA_m hA_b Δ B_Δ
      hΔ_m hΔ_b hΔ_np G_p hG_m hδ_nn hp_lt1 hgood hlf Z_G hO_m hO_b (hβ_pos m) hCprod hC1 hM_nn
      hprod_bd h1pt_bd hmix_bd).2
    set S_G := siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m
      (rescaledCubeField L.carrier Z_G (β_lat m) (cube4 M_m)) n y
    set E_0 := csdzGibbsExpect μ (csdzStepAction A_base Δ 0)
      (fun U ↦ ∏ i : Fin n, csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O i) U)
    set E_K := csdzGibbsExpect μ (csdzStepAction A_base Δ K_col)
      (fun U ↦ ∏ i : Fin n, csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O i) U)
    set S_sc := siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m
      (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 M_m)) n y
    have htri3 : |S_G - S_sc| ≤ |S_G - E_0| + |E_K - E_0| + |E_K - S_sc| := by
      have h1 := abs_sub_le S_G E_0 S_sc
      have h2 := abs_sub_le E_0 E_K S_sc
      rw [abs_sub_comm E_0 E_K] at h2
      linarith
    have hR_ne : (R_lat m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_geom.1).ne'
    have hβ_ne : β_lat m ≠ 0 := (hβ_pos m).ne'
    have halg : 1296 * (n : ℝ) * (C_prod + (n : ℝ) * C_1pt * M_mix) /
        (m₀ * (R_lat m : ℝ) * β_lat m) =
        C_num / ((R_lat m : ℝ) * β_lat m) + 0 / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) := by
      dsimp only [C_num]
      rw [zero_div, add_zero]
      field_simp [hm₀_pos.ne', hR_ne, hβ_ne]
    dsimp only [ε_seq]
    linarith [htri3, htel, hcut_op, halg]
  let I_F : ℝ := ∫ y : SpacetimeN n, ‖F.1 y‖
  have hmaj_zero : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0 * I_F) atTop (𝓝 0) := by
    have hmax0 : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0) atTop (𝓝 0) := by
      have h := hε_zero.max (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      rwa [max_self] at h
    have hmul := hmax0.mul_const I_F
    rwa [zero_mul] at hmul
  refine squeeze_zero_norm' ?_ hmaj_zero
  filter_upwards [hsite_uv] with m hm_uv
  set M_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set φ₁ := rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m) (β_lat m) (cube4 M_m)
  set φ₂ := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 M_m)
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  have hF_int : Integrable (fun y : SpacetimeN n ↦ F.1 y) volume := F.1.integrable
  have hint₁ : Integrable (fun y : SpacetimeN n ↦
      F.1 y * ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n y : ℝ) : ℂ))
      volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n y : ℝ) : ℂ)) volume :=
      (memLp_siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n).aestronglyMeasurable
    refine (hF_int.bdd_mul
      (c := siteCorrBound L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) φ₁ n) hm
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n y
  have hint₂ : Integrable (fun y : SpacetimeN n ↦
      F.1 y * ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n y : ℝ) : ℂ)) volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n y : ℝ) : ℂ)) volume :=
      (memLp_siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n).aestronglyMeasurable
    refine (hF_int.bdd_mul
      (c := siteCorrBound F_sc.wilsonPlaq (β_sc m) (cube4 M_m) φ₂ n) hm
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n y
  have hsub : (∫ y : SpacetimeN n,
        F.1 y * ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n y : ℝ) : ℂ)) -
      ∫ y : SpacetimeN n,
        F.1 y * ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n y : ℝ) : ℂ) =
      ∫ y : SpacetimeN n, F.1 y *
        (((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n y -
            siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n y : ℝ)) : ℂ) := by
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    push_cast; ring
  rw [hsub]
  calc ‖∫ y : SpacetimeN n, F.1 y *
          (((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 M_m) a_m φ₁ n y -
              siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m φ₂ n y : ℝ)) : ℂ)‖
      ≤ ∫ y : SpacetimeN n, max (ε_seq m) 0 * ‖F.1 y‖ := by
          refine norm_integral_le_of_norm_le (hF_int.norm.const_mul (max (ε_seq m) 0))
            (Eventually.of_forall fun y ↦ ?_)
          by_cases hFy : F.1 y = 0
          · simp [hFy]
          · have hy_bdd : ∀ i : Fin n, euclidNormSq4 (y i) ≤ R_supp ^ 2 := (hsep.2.2 y hFy).1
            have hy_sh : y ∈ offDiagShell4D n δ := (hsep.2.2 y hFy).2
            have hy_uv : ∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2 := fun i ↦
              (hy_bdd i).trans (pow_le_pow_left₀ hR_supp_pos.le hR_le 2)
            have hd := (hm_uv y hy_sh hy_uv).trans (le_max_left (ε_seq m) 0)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = max (ε_seq m) 0 * I_F := integral_const_mul (max (ε_seq m) 0) _

end

end Aperanton.CollarSurfaceDQDZZeroBlowup4D
