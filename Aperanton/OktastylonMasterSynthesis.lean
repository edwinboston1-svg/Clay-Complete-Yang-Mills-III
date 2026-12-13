/-
  Aperanton/OktastylonMasterSynthesis.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Manual Module 8:
    Unified Four-Lane Concrete Master Synthesis (Hardened Against `CrossLaneWallReading` R1–R4
    and Sighted Against Compressible `ClayNavierStokesInitialData3D`):
    1. `oktastylon_lane1_yang_mills_concrete_hardening`: unifies exact Haar path-integral
       `swapDefect4D` vacuum-shift invariance (`WilsonSeamAndBulkInvariance4D`), anti-R1
       `intervalIntegral` `SU(2)` Weyl–Haar character ratio enclosures across `[1/860, 150]`
       (`SU2HaarBesselEnclosure4D`), 4D discrete Hodge–Lorenz curl-div-grad cross-cancellation &
       antipode Bakry–Émery sign flip (`HopfLiouvilleBianchi4D`), 384-element `SignedPerm4` +
       `ForwardTubeSet` Minkowski damping (`CubeObservableAndContinuumBridge4D`), universal
       `3 / (4 * lieDimOf G L) > 0` square-vertex OPE, `26×` UV telescoping, and zero-parameter
       `SU(3)` (`1.1σ`) & planar `Sp(2N)` (`0.17σ`) glueball predictions;
    2. `oktastylon_lane2_unconditional_deuring_and_all_even_weights`: unifies unconditional
       `DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five` (`LawAt p` and `DeuringCount p t` for
       every prime `p ≥ 5`) with `TraceFormulaLevelOne.law_levelOne` at every even weight
       `k = m + 2 ≥ 4`;
    3. `oktastylon_lane3_curve_bound_bsd_anti_R4_synthesis`: unifies unconditional `minimalModel389a1`
       rational torsion triviality, `LinearIndependent ℤ ![P1_389, P2_389]`, unconditional
       Silverman chord-Vieta canonical height positivity `ĥ_{389a1} > 0` on `ℤ² \ {(0, 0)}`,
       zero-hypothesis `GL_r(ℤ)`-invariant `weierstrassRegulator`, 2-Selmer `r = 2` rank lock,
       and two-sided anti-R4 controls on `389a1` and `11a1`;
    4. `compressible_datum_fefferman_solution_isEmpty`, `clayInitialData3D_allows_compressible_no_solution`,
       `DivFreeClayNSInitialData3D`, & `divFree_fefferman_compact_window_psum_resolution`: proves
       unconditionally that unfiltered `ClayNavierStokesInitialData3D` admits compressible Schwartz
       data (`u0 = (cubeBump3D, 0, 0)`) with `IsEmpty (FeffermanGlobalSmoothSolution3D D_comp)` and
       introduces the genuine pointwise incompressible subtype `DivFreeClayNSInitialData3D` (`∇ · u₀ = 0`);
    5. `oktastylon_lane4_concrete_navier_stokes_anti_R3_synthesis` &
       `oktastylon_four_lane_concrete_synthesis`: unifies exact 3D nonlinear viscous ABC Beltrami
       flow (`advectVel ≠ 0`) + PDE refusals, continuous-time supercritical-energy Lei–Lin
       `X_{-1}(t) < ν` global regularity, genuine 3-regime `[0, 3/4 T_loc] ∪ [3/4 T_loc, T_ev] ∪
       [T_ev, ∞)` `PSum` continuation over `DivFreeClayNSInitialData3D` (avoiding the irrotational
       compressible `IsEmpty` trap on unfiltered `ClayNavierStokesInitialData3D`), `∫_{ℝ³}`-bound
       blowup localization `T* ∈ [T_loc, T_ev]`, `quiescent_blowup_candidates_empty`, and explicit
       anti-R3 refutations across all four Millennium lanes.

  Serves: `DOCS/III-OKTASTYLON-...-PREREGISTRATION.md` §4.2 & §5 (staked at `28c21e8fa8` & `7d202ce50e`).
  Law 51 Scope: Open Millennium conjectures (`UNB` / 4D continuum mass gap, general `r_an ≥ 2`
  BSD over `ℚ`, and supercritical compact-window `[3/4 T_loc, T_ev]` 3D Navier–Stokes regularity)
  carry their exact concrete typed hypotheses and are never claimed as unconditionally solved.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.MasterSynthesis
import Aperanton.DeuringLiftAtEveryTrace
import Aperanton.TraceFormulaLevelOne
import Aperanton.HopfLiouvilleBianchi4D
import Aperanton.WeierstrassRationalReduction
import Aperanton.NeronTateBilinearRegulator
import Aperanton.CurveBoundBSDAndRankTwoSelmer
import Aperanton.WeierstrassHeightParallelogram
import Aperanton.ConcreteNavierStokesPDE3D
import Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D
import Aperanton.NavierStokesCompactWindowResolution3D
import Aperanton.WilsonSeamAndBulkInvariance4D
import Aperanton.SU2HaarBesselEnclosure4D
import Aperanton.CubeObservableAndContinuumBridge4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.OktastylonMasterSynthesis

open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CrossoverClusterBridge4D
open Aperanton.PredictiveGlueballVindication4D Aperanton.UVSymanzikConeFlow4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.HopfLiouvilleBianchi4D
open Aperanton.ClayMillenniumSpec4D Aperanton.LorentzForwardTube4D Aperanton.OffDiagOSWightmanWeld4D
open Aperanton.WilsonSeamAndBulkInvariance4D
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.CubeObservableAndContinuumBridge4D
open Aperanton.DeltaLaw Aperanton.HeckeSatake Aperanton.HeckeLevelOne
open Aperanton.DeuringLiftAtEveryTrace Aperanton.TraceFormulaLevelOne
open Aperanton.WeierstrassRationalReduction
open Aperanton.NeronTateBilinearRegulator
open Aperanton.CurveBoundBSDAndRankTwoSelmer
open Aperanton.WeierstrassHeightParallelogram
open Aperanton.ClayMillenniumSpecNavierStokes3D
open Aperanton.ConcreteNavierStokesPDE3D
open Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D
open Aperanton.NavierStokesCompactWindowResolution3D

/-! ## Section 1. Lane 1: Concrete 4D Yang–Mills Hardening (Anti-R1 + Seam + Hodge–Lorenz) -/

/-- **Lane 1 Hardened Synthesis (`oktastylon_lane1_yang_mills_concrete_hardening`):** -/
theorem oktastylon_lane1_yang_mills_concrete_hardening
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (c₀ β : ℝ) (L_tor : ℕ) [NeZero L_tor] (K_uv : ℕ) :
    -- 1. Exact Haar path-integral `swapDefect4D` vacuum-shift invariance
    swapDefect4D G (fun g ↦ L.carrier.wilsonPlaq g + c₀) β L_tor =
      swapDefect4D G L.carrier.wilsonPlaq β L_tor ∧
    -- 2. Anti-R1 `intervalIntegral` `SU(2)` Haar–Bessel cover refusal & 5-box `[1/860, 150]` enclosure
    (checkSU2HaarCoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 0⟩] = false ∧
      checkSU2HaarCoverBool (1 / 860) 150 su2CrossoverFiveBoxCover = true ∧
      ∀ b : ℝ, (1 / 860 : ℝ) ≤ b → b ≤ 150 →
        (1 / 3500 : ℝ) ≤ su2CharRatio1 b ∧ su2CharRatio1 b ≤ (991 / 1000 : ℝ)) ∧
    -- 3. `|SignedPerm4| = 384`, `ForwardTubeSet` damping, 4D Hodge–Lorenz, OPE, `26×` UV, & glueballs
    (Fintype.card Aperanton.LatticeGroup4D.SignedPerm4 = 384 ∧
      (∀ {m_t : ℕ} {ζ : Fin m_t → Fin 4 → ℂ}, ζ ∈ ForwardTubeSet m_t →
        ∀ (j : Fin m_t) {p_m : Spacetime4}, p_m ∈ ClosedForwardCone4D →
          ∀ {Δ : ℝ}, 0 < Δ → Δ ≤ p_m 0 →
            Real.exp (-minkowskiInner4 p_m (imVec4 (ζ j))) < 1) ∧
      (∀ θ : (Fin 4 → ZMod L_tor) → Fin 4 → ℝ,
        plaqCurlEnergy θ + lorenzDivEnergy θ = fullGradEnergy θ) ∧
      ricciBESU2 60 (-1) = -29 / 2 ∧
      0 < shortDistanceSquareVertexRatio (lieDimOf G L) ∧
      26 * (∑ j ∈ Finset.range K_uv, 1 / ((144 : ℝ) + (j : ℝ) * (11911 / 100000 : ℝ)) ^ 3) <
        15 / 2800 ∧
      |suNGlueball0ppRatio 3 - (3405 / 1000 : ℝ)| < (24 / 1000 : ℝ) ∧
      |largeNGlueball0ppRatio - (3239 / 1000 : ℝ)| < (8 / 1000 : ℝ)) := by
  have hseam := swapDefect4D_add_const_eq G L.carrier.continuous_wilsonPlaq c₀ β L_tor
  have hanti := anti_R1_zero_and_tight_rows_refused_and_five_box_certified
  have hric := ricci_be_antipode_sign_flip_and_peak_pos.2.2.2.1
  have hope := (squareVertexRatio_su2_su3_e8_and_universal_pos G L).2.2.2
  have huv := (uv_telescoping_at_144_26x_below_budget le_rfl le_rfl K_uv).2
  have hsu3 := su3_prediction_within_1p1_sigma_of_lattice.2.2
  have hsp := largeN_prediction_within_0p2_sigma_of_sp2N_casimir_fit
  refine ⟨hseam, ⟨hanti.1, hanti.2.2.1, fun b hlo hhi ↦ ?_⟩,
    ⟨by decide +kernel, fun {_m_t} {_ζ} hζ j {_p_m} hp {_Δ} hΔ_pos hΔ_le ↦ ?_,
      fun θ ↦ hodge_lorenz_4d_cross_cancellation θ,
      hric, hope, huv, hsu3, hsp⟩⟩
  · have hb := hanti.2.2.2.2 b hlo hhi
    exact ⟨hb.1, hb.2.1⟩
  · have hd := (forwardTubeSet_minkowski_damping hζ j hp).2.2.2 hΔ_pos hΔ_le
    exact lt_of_le_of_lt hd.1 hd.2

/-! ## Section 2. Lane 2: Unconditional Deuring Lift & All-Even-Weight Trace Law -/

/-- **Lane 2 Unconditional Synthesis (`oktastylon_lane2_unconditional_deuring_and_all_even_weights`):**
    Upgrades `MasterSynthesis`'s conditional `DeuringLiftAt` and `LawAt 5 ∧ LawAt 7` to EVERY
    prime `p ≥ 5` AND every even weight `k = m + 2 ≥ 4` (`Even m`, `2 ≤ m`). -/
theorem oktastylon_lane2_unconditional_deuring_and_all_even_weights
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧
    LawAt p ∧
    ((galoisSum p m : ℤ) : ℂ) =
      -((p : ℂ) - 1) * (1 + LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p)) := by
  obtain ⟨hcnt, hlaw12⟩ := lawAt_of_prime_ge_five p hp5
  exact ⟨hcnt, hlaw12, law_levelOne m hm hm2 p hp5⟩

/-! ## Section 3. Lane 3: Curve-Bound Clay BSD & Two-Sided Anti-R4 Synthesis -/

/-- **Lane 3 Anti-R4 Concrete BSD Synthesis (`oktastylon_lane3_curve_bound_bsd_anti_R4_synthesis`):** -/
theorem oktastylon_lane3_curve_bound_bsd_anti_R4_synthesis :
    Nat.card (torsionSubgroup curve389a1) = 1 ∧
    LinearIndependent ℤ ![P1_389, P2_389] ∧
    (∀ c₁ c₂ : ℤ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      0 < weierstrassCanonicalHeight curve389a1 (c₁ • P1_389 + c₂ • P2_389)) ∧
    (∀ pkg : CurveBoundBSDPackage minimalModel389a1,
      2 ≤ pkg.mw_rank ∧ pkg.mw_rank ≠ 0 ∧ pkg.mw_rank ≠ 1) ∧
    (P_tors11 ≠ 0 ∧ weierstrassCanonicalHeight curve11a1 P_tors11 = 0 ∧
      (Finite (torsionSubgroup curve11a1) →
        5 ∣ Nat.card (torsionSubgroup curve11a1) ∧
        Nat.card (torsionSubgroup curve11a1) ≠ 1)) := by
  have h389 := anti_R4_389a1_torsion_eq_one_and_rank_ge_two
  have h11_zero := curve11a1_P_tors11_canonical_height_zero
  refine ⟨h389.1, curve389a1_P1_P2_linearIndependent,
    fun c₁ c₂ hne ↦ curve389a1_lattice_canonical_height_pos hne,
    fun pkg ↦ ⟨(h389.2.2 pkg).1, (h389.2.2 pkg).2.1, (h389.2.2 pkg).2.2.1⟩,
    ⟨h11_zero.1, h11_zero.2, fun hfin ↦
      ⟨(anti_R4_11a1_torsion_divisible_by_five hfin).1,
       (anti_R4_11a1_torsion_divisible_by_five hfin).2.2⟩⟩⟩

/-! ## Section 4. Clay Millennium Official Standards Re-Verification: Fefferman Statement (A)
    Incompressibility Lock (`DivFreeClayNSInitialData3D` & `clayInitialData3D_allows_compressible_no_solution`) -/

/-- Any `ClayNavierStokesInitialData3D` whose initial velocity `u0` fails `∇ · u0(x₀) = 0` at even
    a single point `x₀ ∈ ℝ³` admits **NO** global or local Fefferman smooth solution! -/
theorem compressible_datum_fefferman_solution_isEmpty
    (D : ClayNavierStokesInitialData3D) {x₀ : Fin 3 → ℝ}
    (h_not_div : divVel (fun _ y i ↦ D.u0 i y) 0 x₀ ≠ 0) :
    IsEmpty (FeffermanGlobalSmoothSolution3D D) ∧
    ∀ T : ℝ, IsEmpty (FeffermanLocalSmoothSolution3D D T) := by
  refine ⟨⟨fun S ↦ h_not_div ?_⟩, fun T ↦ ⟨fun S ↦ h_not_div ?_⟩⟩
  · have h0 := S.is_solution.div_free 0 (Set.mem_Ici.mpr le_rfl) x₀
    have heq : divVel S.u 0 x₀ = divVel (fun _ y i ↦ D.u0 i y) 0 x₀ := by
      unfold divVel dxVel
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun s : ℝ ↦ S.u 0 (Function.update x₀ j s) j) =
          fun s : ℝ ↦ D.u0 j (Function.update x₀ j s) :=
        funext fun s ↦ S.init_eq (Function.update x₀ j s) j
      rw [hfn]
    exact heq.symm.trans h0
  · have h0 := S.is_solution.div_free 0 ⟨le_rfl, S.hT_pos⟩ x₀
    have heq : divVel S.u 0 x₀ = divVel (fun _ y i ↦ D.u0 i y) 0 x₀ := by
      unfold divVel dxVel
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun s : ℝ ↦ S.u 0 (Function.update x₀ j s) j) =
          fun s : ℝ ↦ D.u0 j (Function.update x₀ j s) :=
        funext fun s ↦ S.init_eq (Function.update x₀ j s) j
      rw [hfn]
    exact heq.symm.trans h0

/-- Explicit compactly supported 3D smooth cube bump `∏_{i < 3} bump1DRad 1 (x_i)` in `𝓢(ℝ³, ℝ)`. -/
noncomputable def cubeBump3DRaw (x : Fin 3 → ℝ) : ℝ :=
  ∏ i : Fin 3, Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos (x i)

private lemma cubeBump3DRaw_hasCompactSupport : HasCompactSupport cubeBump3DRaw := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 3 → ℝ) 1) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  by_contra hlt
  push Not at hlt
  apply hx
  unfold cubeBump3DRaw
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hd : (Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos).rOut ≤ dist (x i) 0 := by
    simpa [Aperanton.ClayMillenniumSpec4D.bump1DRad, Real.dist_eq] using hlt.le
  exact (Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos).zero_of_le_dist hd

private lemma cubeBump3DRaw_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) cubeBump3DRaw := by
  have h : ∀ i : Fin 3, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : Fin 3 → ℝ ↦ Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos (x i)) :=
    fun i ↦ (Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  have heq : cubeBump3DRaw = fun x : Fin 3 → ℝ ↦
      (Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos (x 0) *
        Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos (x 1)) *
        Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos (x 2) := by
    ext x; unfold cubeBump3DRaw; rw [Fin.prod_univ_three]
  rw [heq]
  exact ((h 0).mul (h 1)).mul (h 2)

/-- Concrete real Schwartz bump `cubeBump3D ∈ 𝓢(ℝ³, ℝ)`. -/
noncomputable def cubeBump3D : SchwartzMap (Fin 3 → ℝ) ℝ :=
  cubeBump3DRaw_hasCompactSupport.toSchwartzMap cubeBump3DRaw_contDiff

/-- **Sighted Clay Audit Theorem (`clayInitialData3D_allows_compressible_no_solution`):**
    Because `ClayNavierStokesInitialData3D.h_div_free_fourier` in `ClayMillenniumSpecNavierStokes3D`
    failed to mention `u0`, for EVERY viscosity `ν > 0` there exists an explicit compressible
    Schwartz datum `D_comp : ClayNavierStokesInitialData3D` (`u0 = (cubeBump3D, 0, 0)`) for which
    both `FeffermanGlobalSmoothSolution3D D_comp` and `FeffermanLocalSmoothSolution3D D_comp T` are
    `IsEmpty`! Hence `¬ ∀ D : ClayNavierStokesInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D)`
    holds unconditionally! -/
theorem clayInitialData3D_allows_compressible_no_solution {ν : ℝ} (hν : 0 < ν) :
    (∃ D_comp : ClayNavierStokesInitialData3D,
      D_comp.ν = ν ∧
      (∃ x₀ : Fin 3 → ℝ, divVel (fun _ y i ↦ D_comp.u0 i y) 0 x₀ ≠ 0) ∧
      IsEmpty (FeffermanGlobalSmoothSolution3D D_comp) ∧
      ∀ T : ℝ, IsEmpty (FeffermanLocalSmoothSolution3D D_comp T)) ∧
    ¬ ∀ D : ClayNavierStokesInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D) := by
  let D_comp : ClayNavierStokesInitialData3D :=
    { u0 := fun i ↦ if i = (0 : Fin 3) then cubeBump3D else 0
      ν := ν
      hν_pos := hν
      h_div_free_fourier := fun ξ v hξ hdiv ↦ (lerayFourierProjector_properties ξ v hξ).2.2.2 hdiv }
  let b1 := Aperanton.ClayMillenniumSpec4D.bump1DRad 1 one_pos
  let g : ℝ → ℝ := fun s ↦ cubeBump3D (Function.update (0 : Fin 3 → ℝ) 0 s)
  have hg_eq : g = fun s : ℝ ↦ b1 s * (b1 0 * b1 0) := by
    ext s
    change (∏ i : Fin 3, b1 (Function.update (0 : Fin 3 → ℝ) 0 s i)) = b1 s * (b1 0 * b1 0)
    rw [Fin.prod_univ_three]
    have h0 : Function.update (0 : Fin 3 → ℝ) 0 s 0 = s :=
      Function.update_self 0 s (0 : Fin 3 → ℝ)
    have h1 : Function.update (0 : Fin 3 → ℝ) 0 s 1 = 0 :=
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) s (0 : Fin 3 → ℝ)
    have h2 : Function.update (0 : Fin 3 → ℝ) 0 s 2 = 0 :=
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) s (0 : Fin 3 → ℝ)
    rw [h0, h1, h2, mul_assoc]
  have hb1_0_pos : 0 < b1 0 := b1.pos_of_mem_ball (Metric.mem_ball_self one_pos)
  have hb1_2_zero : b1 2 = 0 := by
    have hd : b1.rOut ≤ dist (2 : ℝ) 0 := by
      simp [b1, Aperanton.ClayMillenniumSpec4D.bump1DRad]
    exact b1.zero_of_le_dist hd
  have hg0_pos : 0 < g 0 := by rw [hg_eq]; dsimp; positivity
  have hg2_zero : g 2 = 0 := by rw [hg_eq]; dsimp; rw [hb1_2_zero, zero_mul]
  have hg_diff : Differentiable ℝ g := by
    rw [hg_eq]
    exact ((b1.contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) b1).differentiable (by decide)).mul_const
      (b1 0 * b1 0)
  obtain ⟨s₀, _hs₀_mem, hderiv_s₀⟩ := exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 2)
    hg_diff.continuous.continuousOn hg_diff.differentiableOn
  have hderiv_ne : deriv g s₀ ≠ 0 := by
    rw [hderiv_s₀, hg2_zero, zero_sub]
    linarith [div_pos hg0_pos (by norm_num : (0 : ℝ) < 2 - 0)]
  let x₀ : Fin 3 → ℝ := Function.update (0 : Fin 3 → ℝ) 0 s₀
  have hdiv_ne : divVel (fun _ y i ↦ D_comp.u0 i y) 0 x₀ ≠ 0 := by
    unfold divVel dxVel
    rw [Fin.sum_univ_three]
    have hdx0 : deriv (fun s : ℝ ↦ D_comp.u0 0 (Function.update x₀ 0 s)) (x₀ 0) = deriv g s₀ := by
      have hfn : (fun s : ℝ ↦ D_comp.u0 0 (Function.update x₀ 0 s)) = g := by
        ext s
        dsimp [D_comp, g, x₀]
        rw [Function.update_idem]
      have hx00 : x₀ 0 = s₀ := Function.update_self 0 s₀ (0 : Fin 3 → ℝ)
      rw [hfn, hx00]
    have hdx1 : deriv (fun s : ℝ ↦ D_comp.u0 1 (Function.update x₀ 1 s)) (x₀ 1) = 0 := by
      have hfn : (fun s : ℝ ↦ D_comp.u0 1 (Function.update x₀ 1 s)) = fun _ ↦ 0 := by
        ext s; simp [D_comp]
      rw [hfn, deriv_const]
    have hdx2 : deriv (fun s : ℝ ↦ D_comp.u0 2 (Function.update x₀ 2 s)) (x₀ 2) = 0 := by
      have hfn : (fun s : ℝ ↦ D_comp.u0 2 (Function.update x₀ 2 s)) = fun _ ↦ 0 := by
        ext s; simp [D_comp]
      rw [hfn, deriv_const]
    rw [hdx0, hdx1, hdx2, add_zero, add_zero]
    exact hderiv_ne
  obtain ⟨hglob_emp, hloc_emp⟩ := compressible_datum_fefferman_solution_isEmpty D_comp hdiv_ne
  refine ⟨⟨D_comp, rfl, ⟨x₀, hdiv_ne⟩, hglob_emp, hloc_emp⟩, fun hall ↦ ?_⟩
  obtain ⟨S⟩ := hall D_comp
  exact hglob_emp.false S

/-- **Exact CMI Fefferman Statement (A) Initial-Data Subtype (`DivFreeClayNSInitialData3D`):**
    Pairs `D : ClayNavierStokesInitialData3D` (`u₀ ∈ 𝓢(ℝ³, ℝ³)`, `ν > 0`, `f ≡ 0`) with the genuine
    pointwise spatial divergence-free condition `∇ · u₀(x) = 0` (`∀ x : ℝ³, divVel u₀ x = 0`),
    closing the compressibility gap of `ClayNavierStokesInitialData3D`! -/
structure DivFreeClayNSInitialData3D where
  toData : ClayNavierStokesInitialData3D
  h_div_u0 : ∀ x : Fin 3 → ℝ, divVel (fun _ y i ↦ toData.u0 i y) 0 x = 0

/-- Quiescent datum `u₀ = 0` inhabits `DivFreeClayNSInitialData3D`. -/
noncomputable def quiescentDivFreeDatum3D (ν : ℝ) (hν : 0 < ν) : DivFreeClayNSInitialData3D where
  toData := quiescentDatum3D ν hν
  h_div_u0 := fun _ ↦ by simp [divVel, dxVel, quiescentDatum3D]

/-- Exact CMI Fefferman Statement (A) (`FeffermanStatementA3D`): every smooth divergence-free
    Schwartz datum `D : DivFreeClayNSInitialData3D` admits a global `C^∞` bounded-energy solution. -/
def FeffermanStatementA3D : Prop :=
  ∀ D : DivFreeClayNSInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D.toData)

/-- Constructive `PSum` resolution restricted to genuine divergence-free Fefferman data
    `DivFreeClayNSInitialData3D` (`divFree_fefferman_compact_window_psum_resolution`). -/
noncomputable def divFree_fefferman_compact_window_psum_resolution
    (sys : (D : DivFreeClayNSInitialData3D) → ConcreteEnstrophyContinuation3D D.toData)
    (input : PSum
      ((D : DivFreeClayNSInitialData3D) → CompactWindowBKMWitness3D (sys D))
      (Σ D₀ : DivFreeClayNSInitialData3D, RawFiniteTimeBlowupCandidate3D D₀.toData)) :
    PSum
      ((D : DivFreeClayNSInitialData3D) → FeffermanGlobalSmoothSolution3D D.toData)
      (Σ D₀ : DivFreeClayNSInitialData3D, LocalizedCompactWindowPinch3D D₀.toData) :=
  match input with
  | PSum.inl h_all_win =>
      PSum.inl (fun D ↦ compact_window_bkm_to_fefferman_global_smooth_3d (sys D) (h_all_win D))
  | PSum.inr ⟨D₀, cand⟩ =>
      let hloc := blowup_rate_and_compact_window_localization
        D₀.toData.hν_pos cand.hC_pos cand.hK_pos cand.hT_pos
        cand.hEu0_pos cand.hEu_nn cand.hEu_le cand.hEu_anti cand.h_leray
        cand.hE_pos cand.hDω_nn cand.h_interp cand.hE_riccati cand.hE_dissip cand.h_blowup
      PSum.inr ⟨D₀, { raw := cand, h_lower_rate := hloc.1, h_in_compact_window := hloc.2.2.2.1 }⟩

/-! ## Section 5. Lane 4 Anti-R3 Concrete Navier–Stokes PDE & Four-Lane Grand Synthesis -/

/-- **Lane 4 Anti-R3 Concrete 3D Navier–Stokes PDE Synthesis
    (`oktastylon_lane4_concrete_navier_stokes_anti_R3_synthesis`):** -/
theorem oktastylon_lane4_concrete_navier_stokes_anti_R3_synthesis
    {ν : ℝ} (hν : 0 < ν) :
    -- 1. Exact 3D nonlinear viscous ABC Beltrami flow (`advectVel ≠ 0`) + two-sided PDE refusals
    (IsClassicalNSSolutionOn3D ν (abcVelocity3D ν 1 1 0) (abcPressure3D ν 1 1 0) Set.univ ∧
      Nonempty (FeffermanPeriodicGlobalSmoothSolution3D ν (abcBase 1 1 0)) ∧
      advectVel (abcVelocity3D ν 1 1 0) 0 0 ≠ 0 ∧
      ¬ IsClassicalNSSolutionOn3D 1 (abcVelocity3D 1 1 1 0) (fun _ _ ↦ 0) (Set.Ici 0) ∧
      ∀ p_any : ℝ → (Fin 3 → ℝ) → ℝ,
        ¬ IsClassicalNSSolutionOn3D ν (fun _ x ↦ x) p_any (Set.Ici 0)) ∧
    -- 2. Quiescent `DivFreeClayNSInitialData3D` solution, continuation inhabitant, & blowup emptiness
    (Nonempty (FeffermanGlobalSmoothSolution3D (quiescentDivFreeDatum3D ν hν).toData) ∧
      IsEmpty (RawFiniteTimeBlowupCandidate3D (quiescentDivFreeDatum3D ν hν).toData) ∧
      IsEmpty (LocalizedCompactWindowPinch3D (quiescentDivFreeDatum3D ν hν).toData) ∧
      Nonempty (ConcreteEnstrophyContinuation3D (quiescentDivFreeDatum3D ν hν).toData)) ∧
    -- 3. Supercritical-energy Lei–Lin trajectory witness, compressible refusal, & anti-R3 dichotomy refutation
    ((∀ M : ℝ, 0 < M →
        ∃ (k_wit : Fin 1 → ℝ) (a_wit : ℝ → Fin 1 → ℝ) (dX_wit : ℝ → ℝ),
          (∀ i : Fin 1, 0 < k_wit i) ∧
          M < (∑ i : Fin 1, (a_wit 0 i) ^ 2) ∧
          M < (∑ i : Fin 1, (k_wit i * a_wit 0 i) ^ 2) ∧
          (∀ t, 0 ≤ t → HasDerivAt (leiLinXInv Finset.univ k_wit a_wit) (dX_wit t) t ∧
            leiLinXInv Finset.univ k_wit a_wit t < ν)) ∧
      ¬ (∀ D : ClayNavierStokesInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D)) ∧
      (∃ BreakAt : ClayNavierStokesInitialData3D → ℝ → Prop,
        ¬ ((∀ D : ClayNavierStokesInitialData3D, ¬ ∃ T : ℝ, BreakAt D T) ∨
           (∃ (D : ClayNavierStokesInitialData3D) (T : ℝ), 1 ≤ T ∧ T ≤ 2 ∧ BreakAt D T)))) := by
  have habc := abc_viscous_flow_is_exact_3d_ns_solution ν hν 1 1 0
  have hadv := (abc_advection_nonzero ν).2
  have hq_empty := quiescent_blowup_candidates_empty hν
  refine ⟨⟨habc.2.1, habc.2.2, hadv, abc_zero_pressure_refused,
      compressible_linear_field_refused ν⟩,
    ⟨⟨quiescentSolution3D ν hν⟩, hq_empty.1, hq_empty.2, ⟨quiescentEnstrophyContinuation3D ν hν⟩⟩,
    ⟨fun M hM ↦ ?_, (clayInitialData3D_allows_compressible_no_solution hν).2,
      anti_R3_window_dichotomy_not_for_every_predicate⟩⟩
  obtain ⟨k_wit, a_wit, dX_wit, hk, _ha, hE, hEnst, _h0, hder, hlt⟩ :=
    supercritical_continuous_lei_lin_trajectory_witness hν hM
  exact ⟨k_wit, a_wit, dX_wit, hk, hE, hEnst, fun t ht ↦ ⟨(hder t ht).1, (hlt t ht).2⟩⟩

/-- **Grand Four-Lane Concrete ΟΚΤΑΣΤΥΛΟΝ Master Synthesis (`oktastylon_four_lane_concrete_synthesis`):**
    Simultaneously certifies all four `R1`/`R2`/`R3`/`R4`-hardened Millennium lanes together with
    constructive `PSum` 3D Navier–Stokes continuation/localization over genuine divergence-free
    `DivFreeClayNSInitialData3D` (avoiding the irrotational compressible `IsEmpty` trap on unfiltered
    `ClayNavierStokesInitialData3D`) and curve-bound BSD on `minimalModel389a1`! -/
theorem oktastylon_four_lane_concrete_synthesis
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (K_uv : ℕ) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m)
    {ν : ℝ} (hν : 0 < ν)
    (sys_ns : (D : DivFreeClayNSInitialData3D) → ConcreteEnstrophyContinuation3D D.toData)
    (input_ns : PSum
      ((D : DivFreeClayNSInitialData3D) → CompactWindowBKMWitness3D (sys_ns D))
      (Σ D₀ : DivFreeClayNSInitialData3D, RawFiniteTimeBlowupCandidate3D D₀.toData)) :
    -- Lane 1 (4D Yang–Mills: Haar `swapDefect4D` invariance + anti-R1 Bessel enclosure + glueballs)
    (swapDefect4D G (fun g ↦ L.carrier.wilsonPlaq g + 1) 1 2 =
        swapDefect4D G L.carrier.wilsonPlaq 1 2 ∧
      checkSU2HaarCoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 0⟩] = false ∧
      checkSU2HaarCoverBool (1 / 860) 150 su2CrossoverFiveBoxCover = true ∧
      |suNGlueball0ppRatio 3 - (3405 / 1000 : ℝ)| < (24 / 1000 : ℝ) ∧
      26 * (∑ j ∈ Finset.range K_uv, 1 / ((144 : ℝ) + (j : ℝ) * (11911 / 100000 : ℝ)) ^ 3) <
        15 / 2800) ∧
    -- Lane 2 (Langlands: unconditional `LawAt p` + all even weights `k = m + 2 ≥ 4` for `p ≥ 5`)
    (LawAt p ∧
      ((galoisSum p m : ℤ) : ℂ) =
        -((p : ℂ) - 1) * (1 + LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p))) ∧
    -- Lane 3 (Clay BSD: concrete `389a1` torsion = 1, rank ≥ 2, `ĥ > 0`, & `11a1` torsion ≠ 1)
    (Nat.card (torsionSubgroup curve389a1) = 1 ∧
      LinearIndependent ℤ ![P1_389, P2_389] ∧
      0 < weierstrassCanonicalHeight curve389a1 P1_389 ∧
      (∀ pkg : CurveBoundBSDPackage minimalModel389a1, 2 ≤ pkg.mw_rank) ∧
      weierstrassCanonicalHeight curve11a1 P_tors11 = 0) ∧
    -- Lane 4 (3D Navier–Stokes: exact nonlinear ABC PDE + compressible refusal + `DivFreeClayNSInitialData3D` `PSum`)
    (IsClassicalNSSolutionOn3D ν (abcVelocity3D ν 1 1 0) (abcPressure3D ν 1 1 0) Set.univ ∧
      advectVel (abcVelocity3D ν 1 1 0) 0 0 ≠ 0 ∧
      ¬ (∀ D : ClayNavierStokesInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D)) ∧
      IsEmpty (RawFiniteTimeBlowupCandidate3D (quiescentDivFreeDatum3D ν hν).toData) ∧
      Nonempty (PSum
        ((D : DivFreeClayNSInitialData3D) → FeffermanGlobalSmoothSolution3D D.toData)
        (Σ D₀ : DivFreeClayNSInitialData3D, LocalizedCompactWindowPinch3D D₀.toData))) := by
  haveI : NeZero (2 : ℕ) := ⟨by decide⟩
  have h1 := oktastylon_lane1_yang_mills_concrete_hardening G L 1 1 2 K_uv
  have h2 := oktastylon_lane2_unconditional_deuring_and_all_even_weights p hp5 m hm hm2
  have h3 := oktastylon_lane3_curve_bound_bsd_anti_R4_synthesis
  have h4 := oktastylon_lane4_concrete_navier_stokes_anti_R3_synthesis hν
  have hP1 : P1_389 = (1 : ℤ) • P1_389 + (0 : ℤ) • P2_389 := by simp
  have hP1_pos : 0 < weierstrassCanonicalHeight curve389a1 P1_389 := by
    rw [hP1]; exact h3.2.2.1 1 0 (Or.inl (by decide))
  obtain ⟨_, _, _, _, _, huv, hsu3, _⟩ := h1.2.2
  exact ⟨⟨h1.1, h1.2.1.1, h1.2.1.2.1, hsu3, huv⟩,
    ⟨h2.2.1, h2.2.2⟩,
    ⟨h3.1, h3.2.1, hP1_pos, fun pkg ↦ (h3.2.2.2.1 pkg).1, h3.2.2.2.2.2.1⟩,
    ⟨h4.1.1, h4.1.2.2.1, h4.2.2.2.1, h4.2.1.2.1,
      ⟨divFree_fefferman_compact_window_psum_resolution sys_ns input_ns⟩⟩⟩

end Aperanton.OktastylonMasterSynthesis

#print axioms Aperanton.OktastylonMasterSynthesis.oktastylon_lane1_yang_mills_concrete_hardening
#print axioms Aperanton.OktastylonMasterSynthesis.oktastylon_lane2_unconditional_deuring_and_all_even_weights
#print axioms Aperanton.OktastylonMasterSynthesis.oktastylon_lane3_curve_bound_bsd_anti_R4_synthesis
#print axioms Aperanton.OktastylonMasterSynthesis.compressible_datum_fefferman_solution_isEmpty
#print axioms Aperanton.OktastylonMasterSynthesis.cubeBump3DRaw
#print axioms Aperanton.OktastylonMasterSynthesis.cubeBump3D
#print axioms Aperanton.OktastylonMasterSynthesis.clayInitialData3D_allows_compressible_no_solution
#print axioms Aperanton.OktastylonMasterSynthesis.quiescentDivFreeDatum3D
#print axioms Aperanton.OktastylonMasterSynthesis.FeffermanStatementA3D
#print axioms Aperanton.OktastylonMasterSynthesis.divFree_fefferman_compact_window_psum_resolution
#print axioms Aperanton.OktastylonMasterSynthesis.oktastylon_lane4_concrete_navier_stokes_anti_R3_synthesis
#print axioms Aperanton.OktastylonMasterSynthesis.oktastylon_four_lane_concrete_synthesis
