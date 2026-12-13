/-
  Aperanton/OffDiagBoostVacuum4D.lean -- THE BOOST FIXES THE VACUUM: THE GROUP OF THE CURVES OF THE
  DATUM KEEPS THE VECTOR OF THE EMPTY GENERATOR.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4,
  row C5 (staked 2026-11-17 05:42 EST, before any line of this file).  Seat bb5b99c7, 2026-11-18.

  `S` a family with the four properties, invariant under `O(4)` at every order; the curves of
  row C1 (`datum_sumCurves`); `G = jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4))`;
  `Ω = chainVec hS vac`, the vector of the empty generator.

  What is proved.
   C5a `vac_o4`: the vacuum moved by any element of `O(4)` is the vacuum;
       `curveV_vac`: the curve of a generator that is the vacuum is constant.
   C5b `mol_vac`: the mollified curve of the vacuum, near the angle 0, is `(∫ κ) • Ω`.
   C5c `molJet_vac_succ`: the jets of the vacuum vanish past the order 0.
   C5d `jetGroup_vac_small`: the group fixes `Ω` at the small times.
   C5  `boost_fixes_vacuum`: `G χ Ω = Ω` at every real `χ`.

  NOT proved here: rows C3, C3′, C4, C6; that `G` is the boost of a Poincaré representation;
  anything about a lattice.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBoostCurves4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle)

noncomputable section

/-! ## C5a. The curve of the vacuum -/

/-- **C5a.** The vacuum moved by any element of `O(4)` is the vacuum. -/
theorem vac_o4 (A : Matrix.orthogonalGroup (Fin 4) ℝ) : vac.o4 A = vac := by
  by_cases h : vac.O4Adm A
  · rw [PChain.o4_of h]
    exact PChain.eq_of_f (funext fun k ↦ k.elim0)
  · exact PChain.o4_not h

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **C5a.** The curve of a generator that is the vacuum is constant. -/
theorem curveV_vac (hS : OffDiagOSHyp S) (x : RotGen) (hx : x.P = vac) (σ : ℝ) :
    curveV hS x σ = chainVec hS vac := by
  unfold curveV
  rw [hx, vac_o4]

/-- The cut curve of the vacuum, inside its radius. -/
lemma wc_vac (hS : OffDiagOSHyp S) (x : RotGen) (hx : x.P = vac) {θ : ℝ} (hθ : |θ| ≤ x.δ) :
    wc (curveV hS) (fun x : RotGen ↦ x.δ) x θ = chainVec hS vac := by
  rw [wc_of_abs_le hθ, curveV_vac hS x hx]

/-! ## C5b. The mollified curve of the vacuum -/

/-- **C5b.** For a kernel `κ` of radius `r` and a point `s` with `r + |s| ≤ δ`: the mollified
curve of the vacuum at `s` is `(∫ κ) • Ω`. -/
lemma mol_vac (hS : OffDiagOSHyp S) (x : RotGen) (hx : x.P = vac) {r : ℝ} {κ : ℝ → ℝ}
    (hκ : IsKer r κ) {s : ℝ} (hs : r + |s| ≤ x.δ) :
    mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) κ s = (∫ u, κ u) • chainVec hS vac := by
  unfold mol
  have h1 : (fun θ : ℝ ↦ κ (θ - s) • wc (curveV hS) (fun x : RotGen ↦ x.δ) x θ) =
      fun θ ↦ κ (θ - s) • chainVec hS vac := by
    funext θ
    by_cases hz : κ (θ - s) = 0
    · rw [hz, zero_smul, zero_smul]
    · have h2 : |θ - s| ≤ r := hκ.supp _ hz
      have h4 : |θ| ≤ |θ - s| + |s| := by
        rw [abs_le]
        constructor <;>
          linarith [le_abs_self (θ - s), neg_abs_le (θ - s), le_abs_self s, neg_abs_le s]
      rw [wc_vac hS x hx (by linarith)]
  rw [h1, integral_smul_const, integral_sub_right_eq_self (fun u ↦ κ u) s]

/-! ## C5c. The jets of the vacuum vanish past the order 0 -/

/-- **C5c.** For a kernel of radius `r < δ`, the jet of the vacuum vanishes at every order past
`0`: the mollified curve of the iterated kernel is constant near `0`, and its derivative there is
the next vector of the jet. -/
lemma molJet_vac_succ (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (hx : x.P = vac) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ) (n : ℕ) :
    molJet (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k (n + 1) = 0 := by
  have hw : Integrable (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) :=
    (datum_sumCurves hS ho4).integrable_wc x
  have hd := hasDerivAt_mol_iterate hw hk n 0
  have hpos : 0 < x.δ - r := by linarith
  have hconst : mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) (kD^[n] k) =ᶠ[𝓝 0]
      fun _ ↦ (∫ u, (kD^[n] k) u) • chainVec hS vac := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    exact mol_vac hS x hx (hk.iterate n) (by linarith)
  have hd0 : HasDerivAt (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) (kD^[n] k))
      (0 : OSHilbertC (osDataOfOffDiag hS)) 0 :=
    (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst
  show mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) (kD^[n + 1] k) 0 = 0
  exact hd.unique hd0

/-! ## C5d. The group at the small times -/

/-- **C5d.** The group of the curves of the datum fixes the vector of the empty generator at the
small times. -/
theorem jetGroup_vac_small (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 8 * |t| ≤ ρ →
      jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) t (chainVec hS vac) =
        chainVec hS vac := by
  by_cases hΩ : chainVec hS vac = 0
  · exact ⟨1, one_pos, fun t _ ↦ by rw [hΩ, map_zero]⟩
  obtain ⟨x, hx⟩ := exists_rotGen vac
  have hSC := datum_sumCurves hS ho4
  have hw : Integrable (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) := hSC.integrable_wc x
  have hc : ContinuousAt (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) 0 :=
    continuousAt_cutIcc_zero x.hδ (hSC.cont x)
  have hε : 0 < ‖chainVec hS vac‖ / 2 := half_pos (norm_pos_iff.mpr hΩ)
  obtain ⟨r, k, hr0, hr, hk, happ⟩ := exists_ker_approx hw hc x.hδ hε
  have h0 : mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 =
      (∫ u, k u) • chainVec hS vac :=
    mol_vac hS x hx hk (by rw [abs_zero, add_zero]; exact hr.le)
  have hw0 : wc (curveV hS) (fun x : RotGen ↦ x.δ) x 0 = chainVec hS vac :=
    wc_vac hS x hx (by rw [abs_zero]; exact x.hδ.le)
  have hcne : (∫ u, k u) ≠ 0 := by
    intro hc0
    rw [h0, hw0, hc0, zero_smul, zero_sub, norm_neg] at happ
    linarith [norm_pos_iff.mpr hΩ]
  have hy : molJet (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k ∈
      molFamily (curveV hS) (fun x : RotGen ↦ x.δ) := ⟨x, r, k, hr, hk, rfl⟩
  obtain ⟨ρ, hρ, hgood⟩ := (molFamily_jetFamily hSC).good hy
  obtain ⟨C, hC⟩ := hgood.1
  refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
  have hser := jetGroup_molJet hSC hk hr hρ hC ht
  have hsum : jetF (molJet (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k)
      (Complex.I * (t : ℂ)) = molJet (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 := by
    unfold jetF
    rw [tsum_eq_single 0 (fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [molJet_vac_succ hS ho4 x hx hk hr m, smul_zero])]
    unfold jcoef
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  have hy0 : molJet (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 =
      mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 := rfl
  rw [hsum, hy0, h0] at hser
  -- hser : G t ((∫ k) • Ω) = (∫ k) • Ω
  have hsm : ((∫ u, k u) : ℝ) • chainVec hS vac =
      (((∫ u, k u : ℝ) : ℂ)) • chainVec hS vac := (Complex.coe_smul _ _).symm
  rw [hsm, map_smul] at hser
  have hcne' : (((∫ u, k u : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
  exact smul_right_injective _ hcne' hser

/-! ## C5. The boost fixes the vacuum -/

/-- **C5: THE BOOST FIXES THE VACUUM.**  The group of the curves of the datum keeps the vector of
the empty generator, at every real time. -/
theorem boost_fixes_vacuum (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ : ℝ) :
    jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ (chainVec hS vac) =
      chainVec hS vac := by
  obtain ⟨ρ, hρ, hsmall⟩ := jetGroup_vac_small hS ho4
  have hN : ∀ (N : ℕ) (t : ℝ), 8 * |t| ≤ ρ →
      jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) ((N : ℝ) * t) (chainVec hS vac) =
        chainVec hS vac := by
    intro N t ht
    induction N with
    | zero =>
      rw [Nat.cast_zero, zero_mul, jetGroup_zero]
      rfl
    | succ N ih =>
      have e : ((N + 1 : ℕ) : ℝ) * t = t + (N : ℝ) * t := by
        push_cast
        ring
      rw [e, jetGroup_add]
      show jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) t
          (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) ((N : ℝ) * t)
            (chainVec hS vac)) = chainVec hS vac
      rw [ih, hsmall t ht]
  obtain ⟨N, hN1, hNρ⟩ := exists_steps hρ (8 * |χ|)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have ht : 8 * |χ / (N : ℝ)| ≤ ρ := by
    rw [abs_div, abs_of_pos hNpos, ← mul_div_assoc, div_le_iff₀ hNpos]
    linarith
  have h := hN N (χ / (N : ℝ)) ht
  rwa [mul_div_cancel₀ χ hNpos.ne'] at h

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.vac_o4
#print axioms Aperanton.OffDiagBoostCurves.mol_vac
#print axioms Aperanton.OffDiagBoostCurves.molJet_vac_succ
#print axioms Aperanton.OffDiagBoostCurves.jetGroup_vac_small
#print axioms Aperanton.OffDiagBoostCurves.boost_fixes_vacuum
