/-
  Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
  The grounded theory built from a cold cover schedule, with its gap in the conclusion: the gap
  field of the constructed structure is log (20/17) over the confinement scale.
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The grounded theory with the gap of the cold box, from the cover schedule

`CentralQuotientLocalEquiv4D` builds the grounded structure from a cold cover schedule: the limit
functionals carry `OSHasMassGap … (log (20 / 17) / ℓ_conf)` and the core of the structure is built
from that gap, but the conclusion keeps only `Nonempty (GroundedYangMills4D G L)`. Here the two
lowest welds are restated with the gap of the constructed structure in the conclusion.

* `quotient_unpacked_continuum_tuple_of_general_cover_schedule_gap`: the statement and the proof
  of `quotient_unpacked_continuum_tuple_of_general_cover_schedule`, its last conjunct replaced by
  `∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf` (the gap field of the
  structure built there is that number by definition).
* `quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general_gap`: the same for
  the weld that asks the off-diagonal bound on the cover only.
-/

namespace Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.TorusH2ExactClassification4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.LatticeGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D

noncomputable section

/-- **The grounded theory with its gap, from a general cover schedule.** The statement of
`quotient_unpacked_continuum_tuple_of_general_cover_schedule` with the gap of the constructed
structure in the last conjunct. -/
theorem quotient_unpacked_continuum_tuple_of_general_cover_schedule_gap
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m)
    (Z_sc : ℕ → ℝ)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_sc m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc Z_sc m) T₀‖)
    (hschw_diff : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1)
        atTop (𝓝 0)) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (ν : ℕ → ℕ), StrictMono ν ∧
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
      ∃ (_hN'_pos : ∀ k : ℕ, 0 < N'_lat k),
        let φ_res : ∀ k : ℕ,
            Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
          fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
        (∀ k : ℕ, 0 < a'_lat k) ∧
        Tendsto a'_lat atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
        (∀ k : ℕ, 0 < β'_lat k) ∧
        Tendsto β'_lat atTop atTop ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
          (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_res k x U) ∧
        (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k (x + v) (shiftConfig v U) = φ_res k x U) ∧
        Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
          (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
          φ_res k x U = φ_res k x V) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ_res k x)) ∧
        Tendsto
          (fun k : ℕ ↦
            β'_lat k -
              oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a'_lat k)) -
              oneLoopBetaSlope4D G L *
                (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
                  (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
                Real.log (Real.log (1 / (Λ_YM * a'_lat k))))
          atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ β'_lat k / Real.log (1 / a'_lat k))
          atTop (𝓝 (oneLoopBetaSlope4D G L)) ∧
        ∃ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws C₀ S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq (β'_lat k)
                (cube4 (N'_lat k)) (a'_lat k) (φ_res k) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k))
                (cube4 (N'_lat k)) (a'_lat k)
                (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
                  (cube4 (N'_lat k))) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          (∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf) := by
  intro Λ_YM
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_lat := twoLoopTorusSide M₀ K
  have hN_pos : ∀ m : ℕ, 0 < N_lat m := twoLoopTorusSide_pos hM₀ K
  have hN_even : ∀ m : ℕ, Even (N_lat m) := twoLoopTorusSide_even M₀ K
  let a_lat := twoLoopSpacing ℓ_conf M₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  let β_lat := twoLoopBetaSchedule G L β_cross δβ
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  let Z_lat := canonicalCubeScale (killingRatio L) a_lat
  have hdecay_abs : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * |Z_sc m| ^ p) atTop (𝓝 0) := fun p ↦ by
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) (hdecay_sc p)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (Z_sc m)]) p
  have hside : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * a_lat m ≤ ℓ_conf :=
    fun m ↦ (ha_props.2.1 m).le
  have hmesh_q : ∀ m : ℕ, ∃ q : ℕ, ℓ_conf = a_lat m * (q : ℝ) :=
    fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm]; exact (ha_props.2.1 m).symm⟩
  have hmesh_sc : MeshContraction (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc)
      (Real.log (20 / 17) / ℓ_conf) ℓ_conf :=
    faithful_rescaled_cube_meshContraction_of_cold F_sc N_lat a_lat ha_props.1 ha_props.2.2.2 hIR
      β_sc hβ_sc_pos Z_sc K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
      hcold_sc hside hmesh_q hdecay_abs
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  have hmesh_G : MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ_conf) ℓ_conf := by
    have hdiff_sc : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦ faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
          rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s) atTop (𝓝 0) := by
      intro n F_s
      have hneg := (hschw_diff n F_s).neg
      rw [neg_zero] at hneg
      exact hneg.congr fun m ↦ (neg_sub _ _).trans rfl
    have hnorm_sc : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
          ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s‖ ≤ B := by
      intro n F_s
      obtain ⟨B, hB⟩ := eventually_norm_bdd_latS_of_hoffB N_lat a_lat β_lat hIR
        (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) hoffB n F_s
      have hnear : ∀ᶠ m : ℕ in atTop,
          ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
            rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ < 1 :=
        (hdiff_sc n F_s).norm.eventually_lt_const (by simp)
      refine ⟨1 + B, ?_⟩
      filter_upwards [hB, hnear] with m hm hm'
      calc ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s‖
          = ‖(faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
              rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s) +
              rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
              rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ +
            ‖rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add hm'.le hm
    exact meshContraction_of_asymptotic_schwinger_diff_of_norm_bdd hdiff_sc hnorm_sc hmesh_sc
  have hrot_G : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F_s.1)
        atTop (𝓝 0) := by
    intro k F_s
    let Q_pyth := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    let F_rot : OffDiagSchwartzSubmodule k := offDiagO4N k Q_pyth F_s
    have hd_rot := hschw_diff k F_rot
    have hd_id := hschw_diff k F_s
    have hcomb := (hd_rot.add (hrot_sc k F_s)).sub hd_id
    rw [add_zero, sub_zero] at hcomb
    exact hcomb.congr fun m ↦ by dsimp [F_rot, offDiagO4N]; ring
  have hlaws_G_m := fun m ↦ carrier_cube_rescaled_laws_and_variance L.carrier (Z_lat m) (β_lat m)
    (a_lat m) (N_lat m) R hR t₀ ht₀ f hf_bdd hf_pos
  have hr_loc :
      Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_props.2.2.2
  obtain ⟨ν, hν, S, hconv_G, hlaws⟩ :=
    exists_subseq_offDiag_laws_ball N_lat hN_even a_lat ha_props.1
      ha_props.2.2.2 hIR β_lat L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj
      L.carrier.wilsonPlaq_inv
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (fun _ ↦ 1) hr_loc
      (fun m y U V h ↦ (hlaws_G_m m).2.2.1 y U V h)
      (fun m y ↦ (hlaws_G_m m).2.2.2.1 y)
      (fun m y v U ↦ (hlaws_G_m m).2.1 y v U)
      (fun m y U ↦ (hlaws_G_m m).2.2.2.2.1 y U)
      (fun m ↦ (N_lat m : ℝ) * a_lat m / 4) (hIR.atTop_div_const (by norm_num)) C₀ hC₀ hoffB
  have hconv_sc : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
          (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
            (cube4 (N_lat (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)) := by
    intro n F_s
    have hdiff_sub : Tendsto (fun k : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
              (cube4 (N_lat (ν k)))) n F_s.1 -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) n F_s.1)
        atTop (𝓝 0) := by
      have hneg := ((hschw_diff n F_s).comp hν.tendsto_atTop).neg
      rw [neg_zero] at hneg
      exact hneg.congr fun k ↦ by dsimp [Function.comp_def]; ring
    have hadd := hdiff_sub.add (hconv_G n F_s)
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by ring
  let hS : OffDiagOSHyp S := hlaws.osHyp hC₀
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s :=
    continuum_o4_of_lattice_perm_and_asymptotic_rot01
      N_lat a_lat β_lat L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (fun m σ y U ↦ (hlaws_G_m m).2.2.2.2.2.1 σ y U)
      ν S hconv_G hS.l1 (fun n F_s ↦ (hrot_G n F_s).comp hν.tendsto_atTop)
  obtain ⟨hS1_zero_raw, _, hpv⟩ := faithful_rescaled_limit_variance_floor F_sc N_lat a_lat β_sc Z_sc
    R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc hν S hconv_sc
  have hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 :=
    hlaws.euclideanFields hC₀ ho4 ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpv⟩
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 := fun n F_s hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      ν S hconv_G n F_s hF
  have hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) :=
    offDiag_hasMassGap_of_meshContraction (hlaws.osHyp hC₀)
      (Sk := fun k ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k))
      (fun n F_s ↦ hconv_G n F_s) hΔ_pos hℓ (hmesh_G.comp hν)
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb_sc
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (Aperanton.SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc (ν k))
      S T₀ hconv_sc hδ4 hUrs_ev).2.2
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    fun f₁ ↦ by rw [hS1_zero_raw f₁, zero_mul]
  have h2loop := twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hN'_pos : ∀ k : ℕ, 0 < N_lat (ν k) := fun k ↦ hN_pos (ν k)
  let core := Aperanton.OSBorchersPositivityAndWightmanTarget4D.groundedCore_of_offDiagLimit
    (L := L)
    (fun k ↦ N_lat (ν k)) hN'_pos
    (fun k ↦ a_lat (ν k)) (fun k ↦ ha_props.1 (ν k))
    (ha_props.2.2.2.comp hν.tendsto_atTop)
    (hIR.comp hν.tendsto_atTop)
    (fun k ↦ β_lat (ν k)) (fun k ↦ hβ_props.2.1 (ν k))
    (hβ_props.2.2.comp hν.tendsto_atTop)
    (fun k ↦ rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
    (fun k ↦ (hlaws_G_m (ν k)).1)
    (fun k ↦ (hlaws_G_m (ν k)).2.1)
    (fun _ ↦ 1)
    (by simpa [Function.comp_def] using ha_props.2.2.2.comp hν.tendsto_atTop)
    (fun k ↦ (hlaws_G_m (ν k)).2.2.1)
    (fun k ↦ (hlaws_G_m (ν k)).2.2.2.1)
    S hconv_G hC₀ hlaws ho4 hreal hEuc hgap
  have hgrounded : ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf :=
    ⟨{ core with
       hPos_variance := hEuc.2.2.2.2.2.2.2
       hExcited_nonempty :=
         Aperanton.OSBorchersPositivityAndWightmanTarget4D.onePoint_laplace_schwartz_excited
           hC₀ hlaws ho4 hreal hEuc.2.2.2.2.2.2.2
       hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }, rfl⟩
  exact ⟨hΛ_pos, ν, hν, hN'_pos,
    fun k ↦ ha_props.1 (ν k),
    ha_props.2.2.2.comp hν.tendsto_atTop,
    hIR.comp hν.tendsto_atTop,
    fun k ↦ hβ_props.2.1 (ν k),
    hβ_props.2.2.comp hν.tendsto_atTop,
    fun k ↦ (hlaws_G_m (ν k)).1,
    fun k ↦ (hlaws_G_m (ν k)).2.1,
    by simpa [Function.comp_def] using ha_props.2.2.2.comp hν.tendsto_atTop,
    fun k ↦ (hlaws_G_m (ν k)).2.2.1,
    fun k ↦ (hlaws_G_m (ν k)).2.2.2.1,
    h2loop.1, h2loop.2,
    S, hlaws, hconv_G, hconv_sc, ho4, hreal, hEuc, hgap, hS1_zero, ⟨T₀, hUrs⟩, hgrounded⟩

/-- **The grounded theory with its gap, the off-diagonal bound asked on the cover only.** The
statement of `quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general` with
the gap of the constructed structure in the last conjunct. -/
theorem quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general_gap
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m)
    (Z_sc : ℕ → ℝ)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_sc m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀_sc : ℝ) (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc Z_sc m) T₀‖)
    (hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤ ε_seq m) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (ν : ℕ → ℕ), StrictMono ν ∧
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
      ∃ (_hN'_pos : ∀ k : ℕ, 0 < N'_lat k),
        let φ_res : ∀ k : ℕ,
            Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
          fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
        (∀ k : ℕ, 0 < a'_lat k) ∧
        Tendsto a'_lat atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
        (∀ k : ℕ, 0 < β'_lat k) ∧
        Tendsto β'_lat atTop atTop ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
          (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_res k x U) ∧
        (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k (x + v) (shiftConfig v U) = φ_res k x U) ∧
        Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
          (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
          φ_res k x U = φ_res k x V) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ_res k x)) ∧
        Tendsto
          (fun k : ℕ ↦
            β'_lat k -
              oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a'_lat k)) -
              oneLoopBetaSlope4D G L *
                (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
                  (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
                Real.log (Real.log (1 / (Λ_YM * a'_lat k))))
          atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ β'_lat k / Real.log (1 / a'_lat k))
          atTop (𝓝 (oneLoopBetaSlope4D G L)) ∧
        ∃ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws (C₀_sc + 1) S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq (β'_lat k)
                (cube4 (N'_lat k)) (a'_lat k) (φ_res k) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k))
                (cube4 (N'_lat k)) (a'_lat k)
                (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
                  (cube4 (N'_lat k))) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S ((C₀_sc + 1) * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp (by linarith)))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          (∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf) := by
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀_pos hK_top).2
  obtain ⟨hC₀_G, hoffB_G, hschw_diff⟩ :=
    quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff F_sc L
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) hIR
      (fun m ↦ twoLoopBetaSchedule G L β_cross δβ m)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
      β_sc Z_sc hC₀_sc hoffB_sc hsite_diff_ge2
  exact quotient_unpacked_continuum_tuple_of_general_cover_schedule_gap F_sc L hℓ hβc hδ_lo hδ_zero
    K hK_top β_sc hβ_sc_pos Z_sc hcold_sc hdecay_sc R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc
    (C₀_sc + 1) hC₀_G hoffB_G hrot_sc T₀ hδ4 hUrsell4_lb_sc hschw_diff

end

end Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
