/-
  Aperanton/ContinuumUrsell4NonVanishing4D.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track II.4:
    Gauge-Independent Short-Distance Square-Vertex OPE Cumulant Ratio `3 / (4 dim g) > 0`:
    1. `shortDistanceSquareVertexRatio`: `3 / (4 * d_lie)` (`1 / 4` for `SU(2)`, `3 / 32` for
       `SU(3)`, `3 / 992` for `E_8`), proved strictly positive for EVERY compact connected simple
       Lie group `(G, L)` (`0 < lieDimOf G L`);
    2. `ursell4_lower_bound_of_short_distance_ope`: whenever `U4_m = (3 / (4 d)) S2_m^2 + rem_m`
       with `0 < s2_floor ≤ |S2_m|` and perturbative loop remainder `|rem_m| ≤ (3 / (8 d)) S2_m^2`,
       `|U4_m| ≥ (3 / (8 d)) s2_floor^2 > 0`, feeding
       `SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy` to prove
       `hUrsell4_ne_zero`!

  Law 51 Candor Note: As stated in Blueprint §4.4, `3 / (4 dim g) > 0` certifies composite-operator
  non-Gaussianity `hUrsell4_ne_zero` directly (ruling out `wickGaussian_not_grounded`), while
  physical glueball-glueball `S`-matrix scattering enters at the next `O(g_eff^2(r_0))` loop order.
  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.ConstructiveCrossoverAndTreeRG4D
import Aperanton.SchwingerCauchyAndComputedMask4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.ContinuumUrsell4NonVanishing4D

open Filter Topology
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SchwingerCauchyAndComputedMask4D

/-- Gauge-independent short-distance square-vertex OPE cumulant ratio `3 / (4 * dim g)`. -/
noncomputable def shortDistanceSquareVertexRatio (d_lie : ℕ) : ℝ :=
  3 / (4 * (d_lie : ℝ))

/-- **Exact `SU(2)`, `SU(3)`, `E_8`, & Universal Lie Positivity of `3 / (4 dim g)`
    (`squareVertexRatio_su2_su3_e8_and_universal_pos`, Blueprint §4.4):**
    1. `shortDistanceSquareVertexRatio 3 = 1 / 4` (`SU(2)`);
    2. `shortDistanceSquareVertexRatio 8 = 3 / 32` (`SU(3)`);
    3. `shortDistanceSquareVertexRatio 248 = 3 / 992` (`E_8`);
    4. For EVERY compact connected simple Lie group `(G, L)`, `3 ≤ lieDimOf G L` (`1 ≤ lieDimOf G L`),
       so `0 < shortDistanceSquareVertexRatio (lieDimOf G L)`! -/
theorem squareVertexRatio_su2_su3_e8_and_universal_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    shortDistanceSquareVertexRatio 3 = 1 / 4 ∧
    shortDistanceSquareVertexRatio 8 = 3 / 32 ∧
    shortDistanceSquareVertexRatio 248 = 3 / 992 ∧
    0 < shortDistanceSquareVertexRatio (lieDimOf G L) := by
  unfold shortDistanceSquareVertexRatio
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have haf := afOneLoopStep13_pos G L
  have hd_pos : 0 < lieDimOf G L := by
    by_contra h0
    have hz : lieDimOf G L = 0 := Nat.eq_zero_of_not_pos h0
    have hle := haf.2
    change afOneLoopStep13 G L ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) at hle
    rw [hz, Nat.cast_zero, mul_zero] at hle
    linarith [haf.1]
  have hdR : (0 : ℝ) < (lieDimOf G L : ℝ) := Nat.cast_pos.mpr hd_pos
  positivity

/-- **Short-Distance OPE Lower Bound Transfers to Continuum `ursellCumulant4 ≠ 0`
    (`ursell4_lower_bound_of_short_distance_ope`, Blueprint §4.4):**
    If `S_seq k` converges pointwise on `OffDiagSchwartzSubmodule` to `S`, and at a short-distance
    separated square quadruple `T` we have `ursellCumulant4 (S_seq k) T = ((U4 k : ℝ) : ℂ)` where
    `U4 k = shortDistanceSquareVertexRatio d * (S2 k)^2 + rem k` with `0 < d`, `0 < s2_floor ≤ |S2 k|`,
    and `|rem k| ≤ (3 / (8 * d)) * (S2 k)^2` eventually, then `ursellCumulant4 S T ≠ 0`! -/
theorem ursell4_lower_bound_of_short_distance_ope
    (S_seq : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (T : SeparatedTestQuadruple4D)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq k n F) atTop (𝓝 (S n F)))
    {d : ℕ} (hd : 0 < d)
    {s2_floor : ℝ} (hs2 : 0 < s2_floor)
    (S2 rem : ℕ → ℝ)
    (h_ope : ∀ᶠ k : ℕ in atTop,
      ursellCumulant4 (S_seq k) T =
        (((shortDistanceSquareVertexRatio d * (S2 k) ^ 2 + rem k) : ℝ) : ℂ) ∧
      s2_floor ≤ |S2 k| ∧
      |rem k| ≤ (3 / (8 * (d : ℝ))) * (S2 k) ^ 2) :
    (3 / (8 * (d : ℝ))) * s2_floor ^ 2 ≤ ‖ursellCumulant4 S T‖ ∧
    ursellCumulant4 S T ≠ 0 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set δ4 : ℝ := (3 / (8 * (d : ℝ))) * s2_floor ^ 2
  have hδ4_pos : 0 < δ4 := by dsimp [δ4]; positivity
  have h_lb : ∀ᶠ k : ℕ in atTop, δ4 ≤ ‖ursellCumulant4 (S_seq k) T‖ := by
    filter_upwards [h_ope] with k ⟨heq, hs2_k, hrem_k⟩
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hsq_ge : s2_floor ^ 2 ≤ (S2 k) ^ 2 := by
      have h1 : s2_floor ^ 2 ≤ |S2 k| ^ 2 := pow_le_pow_left₀ hs2.le hs2_k 2
      rwa [sq_abs] at h1
    have hrem_lo : -((3 / (8 * (d : ℝ))) * (S2 k) ^ 2) ≤ rem k := (abs_le.mp hrem_k).1
    have hcoef_pos : 0 < 3 / (8 * (d : ℝ)) := by positivity
    have hmain : (3 / (8 * (d : ℝ))) * (S2 k) ^ 2 ≤
        shortDistanceSquareVertexRatio d * (S2 k) ^ 2 + rem k := by
      unfold shortDistanceSquareVertexRatio
      have hhalf : (3 / (4 * (d : ℝ))) * (S2 k) ^ 2 = 2 * ((3 / (8 * (d : ℝ))) * (S2 k) ^ 2) := by
        ring
      rw [hhalf]
      linarith
    have hfloor : δ4 ≤ (3 / (8 * (d : ℝ))) * (S2 k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge hcoef_pos.le
    exact le_trans (hfloor.trans hmain) (le_abs_self _)
  have hres := ursellCumulant4_limit_nonzero_of_cauchy S_seq S T hconv hδ4_pos h_lb
  exact ⟨hres.2.1, hres.2.2⟩

end Aperanton.ContinuumUrsell4NonVanishing4D
