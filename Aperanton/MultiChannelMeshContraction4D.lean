import Aperanton.MultiChannelChainWindow4D
import Aperanton.CubeMeshContraction4D
import Aperanton.TwoLoopRescaledSchedule4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The mesh contraction of a multi-channel lattice family from one cold box at every level, and
  the growth of the doublings from a sub-exponential bound
  (`Aperanton.MultiChannelMeshContraction4D`, `MM`, `MG`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9V
(commit `6969254d64`) as corrected in section 9W.4 (commit `f9a26c7a37`), module 3 of four.
2026-11-29.

## What this file proves

- `exists_mcChain_bounds`: a finite real combination of chains of several channels has a common
  radius and a common positive lower time (from `LatticeChainForm4D.exists_bounds_finset`).
- `MM` (`mc_meshContraction_of_cold`): a schedule of cubic tori of side `2 · 2^(k m) · N₀ m`,
  positive spacings that tend to `0`, a physical side that tends to infinity, couplings
  `β m ≥ 0`, one cold box `N₀ m` (`swapDefect4D ≤ 1/80`) of physical side at most `ℓ` at every
  level, a mesh `δ` that is a whole number of lattice steps at every level; a family of fields
  with the properties of `MultiChannelChainWindow4D.mc_rung` at every level, local at radii
  `r m` with `r m · a m → 0`, bounded by `B α m`; a combination `x` with THE GROWTH PREMISE
  `(17/20)^(2^(k m)) · (mcWinConst (B · m) x)² → 0`. Then for every `n` there is `e m → 0`
  with, eventually,
  `|connected of x at n δ| ≤ max (variance of x) 0 · exp(−(log(20/17)/ℓ) · n δ) + e m`.
- `MG` (`growth_of_subExp`, `growth_of_subExp_twoLoop`): for a spacing with
  `(a m)⁻¹ = A · 2^m`, bounds that are sub-exponential in `1/a m` (for every `c > 0`,
  eventually `B α m ≤ exp(c / a m)`) and `m ≤ k m`, the growth premise holds for every
  combination. The two-loop spacing `ℓ/(2^m M₁)` is of that form.
- `mc_meshContraction_twoLoop`: `MM` on the two-loop schedule (tori of side
  `twoLoopTorusSide M₁ K m`, the cold boxes `dyadicConfBase M₁ m`, the mesh `ℓ/M₁`), with the
  growth premise discharged by `MG` from the sub-exponential bound and `m ≤ K m`.

## What this file does not prove

No cold box: the cold boxes are a hypothesis at every level. No bound of the variance that is
uniform in the level: the constant of the inequality is the positive part of the variance of
the member. Nothing at a sequence of doublings that grows more slowly than the level.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.MultiChannelMeshContraction4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CubeMeshContraction4D (rate_le_exp cube4_eq_cons4)
open Aperanton.LatticeChainForm4D (exists_bounds_finset)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelChainWindow4D

noncomputable section

/-! ## Section 1. The supports of a combination of chains -/

/-- Every finite real combination of chains of several channels has a common radius and a common
positive lower time. -/
theorem exists_mcChain_bounds {ι : Type*} (x : MCPChain ι →₀ ℝ) :
    ∃ R₁ t₁ : ℝ, 0 < R₁ ∧ 0 < t₁ ∧ ∀ P ∈ x.support, ∀ (i : Fin P.1) (v : Spacetime4),
      P.2.2.1 i v ≠ 0 → euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0 := by
  classical
  obtain ⟨R₁, t₁, hR₁, ht₁, h⟩ := exists_bounds_finset (x.support.image mcToPChain)
  exact ⟨R₁, t₁, hR₁, ht₁, fun P hP i v hv ↦
    h (mcToPChain P) (Finset.mem_image_of_mem mcToPChain hP) i v hv⟩

/-! ## Section 2 (`MM`). The mesh contraction from one cold box at every level -/

section Mesh

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {ι : Type*}

/-- **`MM`. THE MESH CONTRACTION OF A MULTI-CHANNEL LATTICE FAMILY FROM ONE COLD BOX AT EVERY
LEVEL.** The constant is the positive part of the variance of the member; the error is
`12 (17/20)^(2^(k m)) (mcWinConst (B · m) x)²`, which tends to `0` by the growth premise. -/
theorem mc_meshContraction_of_cold {d : ℕ} (R : ContUnitaryRep G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 ≤ β_lat m)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G (charPlaq G R) (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (φ : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (N_lat m))), Continuous (φ α m σ))
    (hgauge : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (N_lat m)))
      (γ : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ α m σ (gaugeTransform4D γ U) = φ α m σ U)
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ α m (cellRefl0 σ) U = θ α * φ α m σ (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (m : ℕ) (j : ℤ) (σ : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ α m (shift0Site j σ) U = φ α m σ (shift0Conf j U))
    (r : ℕ → ℕ) (hr_zero : Tendsto (fun m : ℕ ↦ (r m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r m) σ e.1 → U e = V e) →
        φ α m σ U = φ α m σ V)
    (B : ι → ℕ → ℝ) (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    (hB : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G), |φ α m σ U| ≤ B α m)
    (x : MCPChain ι →₀ ℝ)
    (hgrowth : Tendsto (fun m : ℕ ↦
      (17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2) atTop (𝓝 0))
    (n : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
      |mcForm (latMixS (cube4 (N_lat m)) (charPlaq G R) (β_lat m) (a_lat m) (fun α ↦ φ α m))
            θ x (mcShiftLin ((n : ℝ) * δ) x) -
          (mcForm (latMixS (cube4 (N_lat m)) (charPlaq G R) (β_lat m) (a_lat m)
            (fun α ↦ φ α m)) θ x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
        max (mcForm (latMixS (cube4 (N_lat m)) (charPlaq G R) (β_lat m) (a_lat m)
              (fun α ↦ φ α m)) θ x x -
            (mcForm (latMixS (cube4 (N_lat m)) (charPlaq G R) (β_lat m) (a_lat m)
              (fun α ↦ φ α m)) θ x (Finsupp.single (mcVac ι) 1)) ^ 2) 0 *
            Real.exp (-(Real.log (20 / 17) / ℓ) * ((n : ℝ) * δ)) + e m := by
  obtain ⟨R₁, t₁, hR₁, ht₁, hbd⟩ := exists_mcChain_bounds x
  refine ⟨fun m ↦ 12 * ((17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2),
    ?_, ?_⟩
  · have h := hgrowth.const_mul 12
    rw [mul_zero] at h
    exact h
  · have hE1 : ∀ᶠ m : ℕ in atTop, ((r m : ℝ) + 1) * a_lat m ≤ t₁ := by
      have h := hr_zero.add ha_zero
      rw [add_zero] at h
      filter_upwards [h.eventually (eventually_le_nhds ht₁)] with m hm
      have e : ((r m : ℝ) + 1) * a_lat m = (r m : ℝ) * a_lat m + a_lat m := by ring
      rw [e]
      exact hm
    have hE2 : ∀ᶠ m : ℕ in atTop, (r m : ℝ) * a_lat m ≤ 1 :=
      hr_zero.eventually (eventually_le_nhds one_pos)
    have hE3 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 :=
      ha_zero.eventually (eventually_le_nhds one_pos)
    have hE4 : ∀ᶠ m : ℕ in atTop,
        2 * (2 * R₁ + 8 + (n : ℝ) * δ) < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop _)
    filter_upwards [hE1, hE2, hE3, hE4] with m h1 h2 h3 h4
    obtain ⟨q, hq⟩ := hmesh m
    have ha := ha_pos m
    have : NeZero (2 ^ k m * N₀ m) := ⟨(Nat.mul_pos (Nat.two_pow_pos (k m)) (hN₀ m)).ne'⟩
    have hT : (n : ℝ) * δ = a_lat m * ((n * q : ℕ) : ℝ) := by
      rw [hq]
      push_cast
      ring
    have hroom : 2 * R₁ + (4 * (r m : ℝ) + 4) * a_lat m + ((n * q : ℕ) : ℝ) * a_lat m ≤
        ((2 ^ k m * N₀ m : ℕ) : ℝ) * a_lat m := by
      have hNc : (N_lat m : ℝ) = 2 * ((2 ^ k m * N₀ m : ℕ) : ℝ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (hNlat m)
      rw [hNc, hT] at h4
      have e1 : (4 * (r m : ℝ) + 4) * a_lat m = 4 * ((r m : ℝ) * a_lat m) + 4 * a_lat m := by
        ring
      have e2 : ((n * q : ℕ) : ℝ) * a_lat m = a_lat m * ((n * q : ℕ) : ℝ) := mul_comm _ _
      have e3 : 2 * ((2 ^ k m * N₀ m : ℕ) : ℝ) * a_lat m =
          2 * (((2 ^ k m * N₀ m : ℕ) : ℝ) * a_lat m) := by ring
      rw [e3] at h4
      rw [e1, e2]
      linarith
    have hN : cube4 (N_lat m) = cons4 (2 * (2 ^ k m * N₀ m))
        (fun _ : Fin 3 ↦ 2 * (2 ^ k m * N₀ m)) :=
      (congrArg cube4 (hNlat m)).trans (cube4_eq_cons4 (2 * (2 ^ k m * N₀ m)))
    have hmain := mc_rung R (hβ m) (hN₀ m) (hcold m) (k m) (2 ^ k m * N₀ m) rfl hN ha
      (fun α ↦ φ α m) (fun α σ ↦ hcont α m σ) (fun α σ γ U ↦ hgauge α m σ γ U) θ hθ
      (fun α σ U ↦ hcell α m σ U) (fun α j σ U ↦ hshift α m j σ U)
      (fun α ↦ B α m) (fun α ↦ hB0 α m) (fun α σ U ↦ hB α m σ U) x (r m)
      (fun P _ i σ U V h ↦ hloc (P.2.1 i) m σ U V h) hR₁ hbd (n * q) h1 hroom
    have hrate := rate_le_exp (hN₀ m) ha (hℓ m) (n * q)
    rw [hT]
    have hterm1 := mul_le_mul_of_nonneg_right hrate
      (le_max_right (mcForm (latMixS (cube4 (N_lat m)) (charPlaq G R) (β_lat m) (a_lat m)
          (fun α ↦ φ α m)) θ x x -
        (mcForm (latMixS (cube4 (N_lat m)) (charPlaq G R) (β_lat m) (a_lat m)
          (fun α ↦ φ α m)) θ x (Finsupp.single (mcVac ι) 1)) ^ 2) 0)
    have hterm2 : 12 * mcWinConst (fun α ↦ B α m) x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k m) =
        12 * ((17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2) := by ring
    refine hmain.trans ?_
    rw [hterm2, mul_comm (max _ 0) (Real.exp _)]
    exact add_le_add hterm1 le_rfl

end Mesh

/-! ## Section 3 (`MG`). The growth of the doublings from a sub-exponential bound -/

/-- **`MG`. THE GROWTH PREMISE FROM A SUB-EXPONENTIAL BOUND WHEN `m ≤ k m`.** A spacing with
`(a m)⁻¹ = A · 2^m`; bounds with, for every `c > 0`, eventually `B α m ≤ exp(c / a m)`; a number
of doublings `k m ≥ m`. Then `(17/20)^(2^(k m)) · (mcWinConst (B · m) x)² → 0` for every
combination `x`. -/
theorem growth_of_subExp {ι : Type*} {a : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (ha : ∀ m : ℕ, (a m)⁻¹ = A * (2 : ℝ) ^ m) (k : ℕ → ℕ) (hk : ∀ m : ℕ, m ≤ k m)
    (B : ι → ℕ → ℝ) (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    (hBsub : ∀ (α : ι) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c / a m))
    (x : MCPChain ι →₀ ℝ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log (20 / 17) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact Real.log_pos (by norm_num)
  have hexp : Real.exp (-lam) = 17 / 20 := by
    rw [hlam, ← Real.log_inv, show ((20 / 17 : ℝ))⁻¹ = 17 / 20 by norm_num,
      Real.exp_log (by norm_num)]
  have h1720 : ∀ j : ℕ, (17 / 20 : ℝ) ^ j = Real.exp (-(lam * (j : ℝ))) := by
    intro j
    rw [← hexp, ← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℕ, D₀ = ∑ P ∈ x.support, P.1 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = ∑ P ∈ x.support,
      |x P| * ∏ i : Fin P.1, ∫ v : Spacetime4, ‖P.2.2.1 i v‖ := ⟨_, rfl⟩
  have hD1 : (0 : ℝ) < (D₀ : ℝ) + 1 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = lam / (4 * ((D₀ : ℝ) + 1) * A) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hcA : c * A * (4 * ((D₀ : ℝ) + 1)) = lam := by
    have hden : (4 * ((D₀ : ℝ) + 1) * A) ≠ 0 := by positivity
    rw [hc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hden]
    ring
  have hev : ∀ᶠ m : ℕ in atTop, ∀ P ∈ x.support, ∀ i : Fin P.1,
      B (P.2.1 i) m ≤ Real.exp (c / a m) := by
    refine (Filter.eventually_all_finset x.support).mpr fun P _ ↦ ?_
    exact Filter.eventually_all.mpr fun i ↦ hBsub (P.2.1 i) hc0
  have hT : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hg : Tendsto (fun m : ℕ ↦ C₀ ^ 2 * Real.exp (-(lam / 2 * (2 : ℝ) ^ m)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ lam / 2 * (2 : ℝ) ^ m) atTop atTop :=
      hT.const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul
      (C₀ ^ 2)
    rw [mul_zero] at h2
    exact h2.congr fun m ↦ rfl
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_ hg
  filter_upwards [hev] with m hm
  have ham : 0 < a m := by
    have hpos : 0 < (a m)⁻¹ := by
      rw [ha m]
      positivity
    exact inv_pos.mp hpos
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (c / a m) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact Real.one_le_exp (div_nonneg hc0.le ham.le)
  have hW0 : 0 ≤ mcWinConst (fun α ↦ B α m) x :=
    mcWinConst_nonneg (fun α ↦ B α m) (fun α ↦ hB0 α m) x
  have hW : mcWinConst (fun α ↦ B α m) x ≤ C₀ * E ^ D₀ := by
    unfold mcWinConst
    rw [hC₀, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hI : ∀ i : Fin P.1, 0 ≤ ∫ v : Spacetime4, ‖P.2.2.1 i v‖ := fun i ↦
      integral_nonneg fun v ↦ norm_nonneg _
    have h1 : ∏ i : Fin P.1, (B (P.2.1 i) m * ∫ v : Spacetime4, ‖P.2.2.1 i v‖) ≤
        ∏ i : Fin P.1, (E * ∫ v : Spacetime4, ‖P.2.2.1 i v‖) :=
      prod_le_prod_real (Finset.univ : Finset (Fin P.1))
        (fun i ↦ B (P.2.1 i) m * ∫ v : Spacetime4, ‖P.2.2.1 i v‖)
        (fun i ↦ E * ∫ v : Spacetime4, ‖P.2.2.1 i v‖)
        (fun i _ ↦ mul_nonneg (hB0 _ m) (hI i))
        (fun i _ ↦ mul_le_mul_of_nonneg_right (by rw [hE]; exact hm P hP i) (hI i))
    have h2 : ∏ i : Fin P.1, (E * ∫ v : Spacetime4, ‖P.2.2.1 i v‖) =
        E ^ P.1 * ∏ i : Fin P.1, ∫ v : Spacetime4, ‖P.2.2.1 i v‖ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : E ^ P.1 ≤ E ^ D₀ := by
      refine pow_le_pow_right₀ hE1 ?_
      rw [hD₀]
      exact Finset.single_le_sum (f := fun Q : MCPChain ι ↦ Q.1) (fun Q _ ↦ Nat.zero_le _) hP
    have hprodI : 0 ≤ ∏ i : Fin P.1, ∫ v : Spacetime4, ‖P.2.2.1 i v‖ :=
      Finset.prod_nonneg fun i _ ↦ hI i
    calc |x P| * ∏ i : Fin P.1, (B (P.2.1 i) m * ∫ v : Spacetime4, ‖P.2.2.1 i v‖)
        ≤ |x P| * (E ^ P.1 * ∏ i : Fin P.1, ∫ v : Spacetime4, ‖P.2.2.1 i v‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) (abs_nonneg _)
      _ ≤ |x P| * (E ^ D₀ * ∏ i : Fin P.1, ∫ v : Spacetime4, ‖P.2.2.1 i v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hprodI) (abs_nonneg _)
      _ = |x P| * (∏ i : Fin P.1, ∫ v : Spacetime4, ‖P.2.2.1 i v‖) * E ^ D₀ := by ring
  have hW2 : mcWinConst (fun α ↦ B α m) x ^ 2 ≤ C₀ ^ 2 * E ^ (D₀ * 2) := by
    have h := pow_le_pow_left₀ hW0 hW 2
    rw [mul_pow, ← pow_mul] at h
    exact h
  have hEpow : E ^ (D₀ * 2) =
      Real.exp (((D₀ * 2 : ℕ) : ℝ) * (c * (A * (2 : ℝ) ^ m))) := by
    rw [hE, div_eq_mul_inv, ha m, ← Real.exp_nat_mul]
  have hpow : (17 / 20 : ℝ) ^ (2 ^ k m) ≤ Real.exp (-(lam * (2 : ℝ) ^ m)) := by
    have h1 : (17 / 20 : ℝ) ^ (2 ^ k m) ≤ (17 / 20 : ℝ) ^ (2 ^ m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (hk m))
    have e : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_num
    rw [h1720 (2 ^ m), e] at h1
    exact h1
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hkey : ((D₀ * 2 : ℕ) : ℝ) * (c * (A * (2 : ℝ) ^ m)) ≤ lam / 2 * (2 : ℝ) ^ m := by
    have h0 : 0 ≤ c * A * (2 : ℝ) ^ m := mul_nonneg (mul_nonneg hc0.le hA.le) hT0
    rw [← hcA]
    push_cast
    nlinarith [h0]
  calc (17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2
      ≤ Real.exp (-(lam * (2 : ℝ) ^ m)) * (C₀ ^ 2 * E ^ (D₀ * 2)) :=
        mul_le_mul hpow hW2 (by positivity) (Real.exp_pos _).le
    _ = C₀ ^ 2 * Real.exp (-(lam * (2 : ℝ) ^ m) +
          ((D₀ * 2 : ℕ) : ℝ) * (c * (A * (2 : ℝ) ^ m))) := by
        rw [hEpow, Real.exp_add]
        ring
    _ ≤ C₀ ^ 2 * Real.exp (-(lam / 2 * (2 : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)

/-- **`MG` at the two-loop spacing** `ℓ/(2^m M₁)`. -/
theorem growth_of_subExp_twoLoop {ι : Type*} {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁]
    (k : ℕ → ℕ) (hk : ∀ m : ℕ, m ≤ k m) (B : ι → ℕ → ℝ)
    (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    (hBsub : ∀ (α : ι) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c / twoLoopSpacing ℓ M₁ m))
    (x : MCPChain ι →₀ ℝ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2)
      atTop (𝓝 0) := by
  have hM₁ : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  refine growth_of_subExp (A := (M₁ : ℝ) / ℓ) (div_pos hM₁ hℓ) (fun m ↦ ?_) k hk B hB0
    hBsub x
  unfold twoLoopSpacing dyadicConfBase
  push_cast
  rw [inv_div]
  ring

/-! ## Section 4. The mesh contraction on the two-loop schedule -/

section TwoLoop

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {ι : Type*}

/-- **`MM` ON THE TWO-LOOP SCHEDULE, THE GROWTH DISCHARGED BY `MG`.** Tori of side
`twoLoopTorusSide M₁ K m`, the spacing `twoLoopSpacing ℓ M₁ m`, one cold box
`dyadicConfBase M₁ m` at every level, `K → ∞` with `m ≤ K m`, fields bounded by a bound that is
sub-exponential in the inverse spacing: the mesh contraction at the mesh `ℓ/M₁` and the rate
`log(20/17)/ℓ`. -/
theorem mc_meshContraction_twoLoop {d : ℕ} (R : ContUnitaryRep G d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hKm : ∀ m : ℕ, m ≤ K m) (β : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 ≤ β m)
    (hcold : ∀ m : ℕ, swapDefect4D G (charPlaq G R) (β m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (φ : ι → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (hcont : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (φ α m σ))
    (hgauge : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m σ (gaugeTransform4D γ U) = φ α m σ U)
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (cellRefl0 σ) U = θ α * φ α m σ (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (m : ℕ) (j : ℤ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (shift0Site j σ) U = φ α m σ (shift0Conf j U))
    (r : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r m : ℝ) * twoLoopSpacing ℓ M₁ m) atTop (𝓝 0))
    (hloc : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r m) σ e.1 → U e = V e) →
        φ α m σ U = φ α m σ V)
    (B : ι → ℕ → ℝ) (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    (hBsub : ∀ (α : ι) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c / twoLoopSpacing ℓ M₁ m))
    (hB : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), |φ α m σ U| ≤ B α m)
    (x : MCPChain ι →₀ ℝ) (n : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
      |mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (mcShiftLin ((n : ℝ) * (ℓ / (M₁ : ℝ))) x) -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
        max (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
              (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x x -
            (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
              (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
              (Finsupp.single (mcVac ι) 1)) ^ 2) 0 *
            Real.exp (-(Real.log (20 / 17) / ℓ) * ((n : ℝ) * (ℓ / (M₁ : ℝ)))) + e m := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hM₁r : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₁).ne'
  obtain ⟨ha_pos, ha_box, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₁
  refine mc_meshContraction_of_cold R (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ M₁) ha_pos
    ha_zero (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2 β hβ K (dyadicConfBase M₁)
    (fun m ↦ dyadicConfBase_pos hM₁ m) (fun m ↦ rfl) hcold (fun m ↦ (ha_box m).le)
    (fun m ↦ ⟨2 ^ m, ?_⟩) φ hcont hgauge θ hθ hcell hshift r hr_zero hloc B hB0 hB x
    (growth_of_subExp_twoLoop hℓ M₁ K hKm B hB0 hBsub x) n
  unfold twoLoopSpacing dyadicConfBase
  push_cast
  field_simp

end TwoLoop

end

#print axioms exists_mcChain_bounds
#print axioms mc_meshContraction_of_cold
#print axioms growth_of_subExp
#print axioms growth_of_subExp_twoLoop
#print axioms mc_meshContraction_twoLoop

end Aperanton.MultiChannelMeshContraction4D
