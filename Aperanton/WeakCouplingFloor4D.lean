/-
  Aperanton/WeakCouplingFloor4D.lean -- THE WEAK-COUPLING FLOOR OF THE MEAN PLAQUETTE, UNIFORM IN
  THE BOX, AND WHAT IT GIVES THE SLOPE OF THE SWAP DEFECT.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-
  COUNT.md,
  section 103 (staked alone, commit 2f58239d63, 2026-11-19 22:00 EST, before any line of this file).

  For every compact group `G` and every continuous plaquette function `s : G → ℝ`:
  WF1  `exists_open_plaquette_floor`: for `η > 0` an open `W ∋ 1` on which every plaquette
       holonomy `a * b * c⁻¹ * d⁻¹` has `s 1 - η ≤ s (a * b * c⁻¹ * d⁻¹)`.
  WF2  `wilsonPartition4D_ge_smallBall`: THE SMALL BALL.  If `m ≤ s (a * b * c⁻¹ * d⁻¹)` on an
       open `W`, then `(probHaar G W) ^ #links * exp (β m #plaquettes) ≤ Z(β; N)` at every
       `β ≥ 0` and every box `N`.
  WF3  `wilsonPartition4D_le_exp_max`: if `s ≤ M`, then `Z(β; N) ≤ exp (β M #plaquettes)`.
  WF4  `ymExpect4D_plaqSum_ge_of_smallBall`: with `s ≤ s 1`, the mean action is at least
       `(2m - s 1) #plaquettes + (2/β) #links log (probHaar G W)`, by the tangent line of
       `log Z` between `β` and `β/2`.
  WF5  `plaquette_floor_uniform`: THE FLOOR.  With `s ≤ s 1`: for every `ε > 0` there is `β₀ > 0`
       with `(s 1 - ε) #plaquettes ≤ ymExpect4D G s β N (plaqSum s)` at every `β ≥ β₀` and
       EVERY box `N`.  The threshold is free of the box.
  WF6  `abs_defectSlope_le_of_floors`: from the floors of the half box and of the full box of a
       side `L`, `|defectSlope s β L| ≤ ε * (96 * L ^ 4)`.
  WF7  `abs_defectSlope_le_weak`: with `s ≤ s 1`: for every `ε > 0` there is `β₀ > 0` with
       `|defectSlope s β L| ≤ ε * (96 * L ^ 4)` at every `β ≥ β₀` and every side `L > 0`.

  WHAT THIS IS NOT.  No cold box, no gap, no limit is a hypothesis or a conclusion here.  WF7 is
  the kernel's unconditional slope bound improved by the factor `ε`; the gain per doubling it
  gives is still of the order `L ^ (-4)`.  It is not a slope bound of the order `log L`.  `(UNB)`
  is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectSlope4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D

namespace Aperanton.WeakCouplingFloor4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## WF1. A neighbourhood of the identity on which every plaquette is near its value at `1` -/

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- **WF1.**  For a continuous `s` and `η > 0` there is an open `W ∋ 1` such that the plaquette
holonomy `a * b * c⁻¹ * d⁻¹` of four elements of `W` has `s 1 - η ≤ s (a * b * c⁻¹ * d⁻¹)`. -/
theorem exists_open_plaquette_floor {s : G → ℝ} (hs : Continuous s) {η : ℝ} (hη : 0 < η) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - η ≤ s (a * b * c⁻¹ * d⁻¹) := by
  have h1 : Continuous (fun q : G × G × G × G ↦ q.1) := continuous_fst
  have h2 : Continuous (fun q : G × G × G × G ↦ q.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun q : G × G × G × G ↦ q.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h4 : Continuous (fun q : G × G × G × G ↦ q.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hf : Continuous (fun q : G × G × G × G ↦ s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)) :=
    hs.comp (((h1.mul h2).mul h3.inv).mul h4.inv)
  have hopen : IsOpen
      {q : G × G × G × G | s 1 - η < s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)} :=
    isOpen_lt continuous_const hf
  have hone : (1 : G) * 1 * (1 : G)⁻¹ * (1 : G)⁻¹ = 1 := by
    rw [inv_one, mul_one, mul_one, mul_one]
  have hmem : ((1 : G), (1 : G), (1 : G), (1 : G)) ∈
      {q : G × G × G × G | s 1 - η < s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)} := by
    change s 1 - η < s ((1 : G) * 1 * (1 : G)⁻¹ * (1 : G)⁻¹)
    rw [hone]
    linarith
  obtain ⟨u1, v1, hu1, hv1, h1u1, h1v1, hsub1⟩ := isOpen_prod_iff.mp hopen 1 (1, 1, 1) hmem
  obtain ⟨u2, v2, hu2, hv2, h1u2, h1v2, hsub2⟩ := isOpen_prod_iff.mp hv1 1 (1, 1) h1v1
  obtain ⟨u3, u4, hu3, hu4, h1u3, h1u4, hsub3⟩ := isOpen_prod_iff.mp hv2 1 1 h1v2
  refine ⟨u1 ∩ u2 ∩ u3 ∩ u4, ((hu1.inter hu2).inter hu3).inter hu4,
    ⟨⟨⟨h1u1, h1u2⟩, h1u3⟩, h1u4⟩, ?_⟩
  intro a ha b hb c hc d hd
  have hcd : (c, d) ∈ v2 := hsub3 ⟨hc.1.2, hd.2⟩
  have hbcd : (b, c, d) ∈ v1 := hsub2 ⟨hb.1.1.2, hcd⟩
  have hq : (a, b, c, d) ∈
      {q : G × G × G × G | s 1 - η < s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)} :=
    hsub1 ⟨ha.1.1.1, hbcd⟩
  exact le_of_lt hq

/-! ## WF2 and WF3. The partition function between a small ball and its maximum -/

/-- **WF2, THE SMALL BALL.**  If every plaquette holonomy of four elements of an open `W` has
`m ≤ s`, the partition function of every box is at least the Haar mass of the box `W ^ links`
times the Boltzmann weight of the floor `m` on every plaquette. -/
theorem wilsonPartition4D_ge_smallBall {s : G → ℝ} (hs : Continuous s) {W : Set G}
    (hW : IsOpen W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ((probHaar G) W).toReal ^ Fintype.card (Link4D N) *
        Real.exp (β * (m * (Fintype.card (Plaquette4D N) : ℝ))) ≤
      wilsonPartition4D G s β N := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Link4D N → G), B = Set.pi Set.univ (fun _ : Link4D N ↦ W) :=
    ⟨_, rfl⟩
  have hBmeas : MeasurableSet B := by
    rw [hB]
    exact MeasurableSet.univ_pi (fun _ ↦ hW.measurableSet)
  have hpt : ∀ U : Link4D N → G,
      B.indicator (fun _ ↦ Real.exp (β * (m * (Fintype.card (Plaquette4D N) : ℝ)))) U ≤
        wilsonBoltzmann4D s β U := by
    intro U
    by_cases hU : U ∈ B
    · rw [Set.indicator_of_mem hU, wilsonBoltzmann4D_eq_exp_plaqSum]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
      rw [hB] at hU
      have hmemW : ∀ e : Link4D N, U e ∈ W := fun e ↦ hU e (Set.mem_univ e)
      have hconst : ∑ _p : Plaquette4D N, m = m * (Fintype.card (Plaquette4D N) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      rw [← hconst]
      change ∑ _p : Plaquette4D N, m ≤ ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      change m ≤ s (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹)
      exact hm _ (hmemW _) _ (hmemW _) _ (hmemW _) _ (hmemW _)
    · rw [Set.indicator_of_notMem hU]
      exact (wilsonBoltzmann4D_pos s β U).le
  have hint : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)
  have hind : Integrable
      (B.indicator (fun _ : Link4D N → G ↦
        Real.exp (β * (m * (Fintype.card (Plaquette4D N) : ℝ))))) (linkHaar4D G N) :=
    (integrable_const _).indicator hBmeas
  have hmono := integral_mono hind hint hpt
  rw [integral_indicator_const _ hBmeas, smul_eq_mul] at hmono
  have hμB : (linkHaar4D G N).real B = ((probHaar G) W).toReal ^ Fintype.card (Link4D N) := by
    rw [measureReal_def, hB]
    unfold linkHaar4D
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
  rw [hμB] at hmono
  exact hmono

/-- **WF3.**  If `s ≤ M` everywhere, the partition function of every box is at most the
Boltzmann weight of `M` on every plaquette. -/
theorem wilsonPartition4D_le_exp_max {s : G → ℝ} (hs : Continuous s) {M : ℝ}
    (hM : ∀ g, s g ≤ M) {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β N ≤
      Real.exp (β * (M * (Fintype.card (Plaquette4D N) : ℝ))) := by
  have hint : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)
  have hpt : ∀ U : Link4D N → G, wilsonBoltzmann4D s β U ≤
      Real.exp (β * (M * (Fintype.card (Plaquette4D N) : ℝ))) := by
    intro U
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
    have hconst : ∑ _p : Plaquette4D N, M = M * (Fintype.card (Plaquette4D N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    change ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) ≤ ∑ _p : Plaquette4D N, M
    exact Finset.sum_le_sum fun p _ ↦ hM _
  have h := integral_mono hint (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

/-! ## WF4. The mean action from below, by the tangent line of `log Z` -/

/-- The mean action is at most `M` times the number of plaquettes when `s ≤ M`. -/
theorem ymExpect4D_plaqSum_le_max {s : G → ℝ} (hs : Continuous s) {M : ℝ}
    (hM : ∀ g, s g ≤ M) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (plaqSum s) ≤ M * (Fintype.card (Plaquette4D N) : ℝ) := by
  have hle : ∀ U : Link4D N → G, plaqSum s U ≤ M * (Fintype.card (Plaquette4D N) : ℝ) := by
    intro U
    have hconst : ∑ _p : Plaquette4D N, M = M * (Fintype.card (Plaquette4D N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    change ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) ≤ ∑ _p : Plaquette4D N, M
    exact Finset.sum_le_sum fun p _ ↦ hM _
  have h := ymExpect4D_mono G hs β N (continuous_plaqSum hs) continuous_const hle
  rwa [ymExpect4D_const G hs β N] at h

/-- **WF4.**  With `s ≤ s 1` and a floor `m` of the plaquette on an open `W ∋ 1`: at every
`β > 0` and every box the mean action is at least `(2m - s 1)` per plaquette plus
`(2/β) log (probHaar G W)` per link. -/
theorem ymExpect4D_plaqSum_ge_of_smallBall {s : G → ℝ} (hs : Continuous s)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 < β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (2 * m - s 1) * (Fintype.card (Plaquette4D N) : ℝ) +
        2 / β * ((Fintype.card (Link4D N) : ℝ) * Real.log (((probHaar G) W).toReal)) ≤
      ymExpect4D G s β N (plaqSum s) := by
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  have hlow := wilsonPartition4D_ge_smallBall hs hW hm hβ.le N
  have hβ2 : (0 : ℝ) ≤ β / 2 := by linarith
  have hup := wilsonPartition4D_le_exp_max hs hmax hβ2 N
  have hZ2 := wilsonPartition4D_pos G hs (β / 2) N
  have hlogLow : (Fintype.card (Link4D N) : ℝ) * Real.log (((probHaar G) W).toReal) +
      β * (m * (Fintype.card (Plaquette4D N) : ℝ)) ≤
        Real.log (wilsonPartition4D G s β N) := by
    have h := Real.log_le_log (mul_pos (pow_pos hv _) (Real.exp_pos _)) hlow
    rwa [Real.log_mul (pow_pos hv _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h
  have hlogUp : Real.log (wilsonPartition4D G s (β / 2) N) ≤
      β / 2 * (s 1 * (Fintype.card (Plaquette4D N) : ℝ)) := by
    have h := Real.log_le_log hZ2 hup
    rwa [Real.log_exp] at h
  have htan := log_wilsonPartition4D_tangent hs β (β / 2) N
  have hkey : β / 2 * ((2 * m - s 1) * (Fintype.card (Plaquette4D N) : ℝ) +
      2 / β * ((Fintype.card (Link4D N) : ℝ) * Real.log (((probHaar G) W).toReal))) ≤
        β / 2 * ymExpect4D G s β N (plaqSum s) := by
    have hexp : β / 2 * ((2 * m - s 1) * (Fintype.card (Plaquette4D N) : ℝ) +
        2 / β * ((Fintype.card (Link4D N) : ℝ) * Real.log (((probHaar G) W).toReal))) =
          (Fintype.card (Link4D N) : ℝ) * Real.log (((probHaar G) W).toReal) +
            β * (m * (Fintype.card (Plaquette4D N) : ℝ)) -
              β / 2 * (s 1 * (Fintype.card (Plaquette4D N) : ℝ)) := by
      field_simp
      ring
    rw [hexp]
    linarith
  exact le_of_mul_le_mul_left hkey (by linarith)

/-! ## WF5. The floor, uniform in the box -/

/-- **WF5, THE FLOOR.**  For a continuous plaquette function that is largest at the identity
and every `ε > 0` there is a coupling `β₀ > 0` beyond which the mean action of EVERY box is at
least `s 1 - ε` per plaquette.  The threshold does not depend on the box. -/
theorem plaquette_floor_uniform {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      (s 1 - ε) * (Fintype.card (Plaquette4D N) : ℝ) ≤ ymExpect4D G s β N (plaqSum s) := by
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  obtain ⟨W, hW, h1W, hfl⟩ := exists_open_plaquette_floor hs hε4
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  have hv1 : ((probHaar G) W).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := probHaar G) (s := W))
    rwa [ENNReal.toReal_one] at h
  obtain ⟨lv, hlv⟩ : ∃ lv : ℝ, lv = Real.log (((probHaar G) W).toReal) := ⟨_, rfl⟩
  have hlv0 : lv ≤ 0 := by
    rw [hlv]
    exact Real.log_nonpos hv.le hv1
  refine ⟨max 1 (8 * (-lv) / (3 * ε)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro β hβ N _
  have hβ1 : (1 : ℝ) ≤ β := le_trans (le_max_left _ _) hβ
  have hβpos : 0 < β := lt_of_lt_of_le one_pos hβ1
  have hβ2 : 8 * (-lv) / (3 * ε) ≤ β := le_trans (le_max_right _ _) hβ
  have h3ε : (0 : ℝ) < 3 * ε := by linarith
  have h3 : 8 * (-lv) ≤ 3 * ε * β := by
    have h := (div_le_iff₀ h3ε).mp hβ2
    linarith
  have hkey := ymExpect4D_plaqSum_ge_of_smallBall hs hmax hW h1W hfl hβpos N
  rw [← hlv] at hkey
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ((∏ μ : Fin 4, N μ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Nat.cast_nonneg _
  have hL : (Fintype.card (Link4D N) : ℝ) = 4 * V := by
    rw [card_link4D, Nat.cast_mul, Nat.cast_ofNat, hV]
  have hP : (Fintype.card (Plaquette4D N) : ℝ) = 6 * V := by
    rw [card_plaquette4D, Nat.cast_mul, Nat.cast_ofNat, hV]
  rw [hP, hL] at hkey
  rw [hP]
  have hVβ : 0 ≤ V / β := div_nonneg hV0 hβpos.le
  have h4 : V / β * (8 * (-lv)) ≤ V / β * (3 * ε * β) := mul_le_mul_of_nonneg_left h3 hVβ
  have h5 : V / β * (3 * ε * β) = 3 * ε * V := by
    field_simp
  have h6 : 2 / β * (4 * V * lv) = -(V / β * (8 * (-lv))) := by
    ring
  have h7 : (2 * (s 1 - ε / 4) - s 1) * (6 * V) = (s 1 - ε) * (6 * V) + 3 * ε * V := by
    ring
  linarith

/-! ## WF6 and WF7. What the floor gives the slope of the swap defect -/

/-- **WF6.**  From the floors of the mean action of the half box and of the full box of a side
`L`, the slope of the swap defect is at most `ε` times the number of plaquettes of the full
box. -/
theorem abs_defectSlope_le_of_floors {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1)
    {ε β : ℝ} {L : ℕ} [NeZero L]
    (hh : (s 1 - ε) * (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) ≤
      ymExpect4D G s β (boxHalf4D L) (plaqSum s))
    (hf : (s 1 - ε) * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) ≤
      ymExpect4D G s β (boxFull4D L) (plaqSum s)) :
    |defectSlope s β L| ≤ ε * (96 * (L : ℝ) ^ 4) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hPh : (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) = 48 * (L : ℝ) ^ 4 := by
    rw [card_plaquette4D_half]
    push_cast
    ring
  have hPf : (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) = 96 * (L : ℝ) ^ 4 := by
    rw [card_plaquette4D_full]
    push_cast
    ring
  have huh := ymExpect4D_plaqSum_le_max hs hmax β (boxHalf4D L)
  have huf := ymExpect4D_plaqSum_le_max hs hmax β (boxFull4D L)
  rw [hPh] at hh huh
  rw [hPf] at hf huf
  have hslope : defectSlope s β L =
      2 * ymExpect4D G s β (boxHalf4D L) (plaqSum s) -
        ymExpect4D G s β (boxFull4D L) (plaqSum s) := by
    unfold defectSlope
    rw [meanActionHalf_of_pos s β hL, meanActionFull_of_pos s β hL]
  rw [hslope, abs_le]
  constructor <;> linarith

/-- **WF7.**  For a continuous plaquette function that is largest at the identity and every
`ε > 0` there is a coupling `β₀ > 0` beyond which the slope of the swap defect of every side
`L > 0` is at most `ε * (96 * L ^ 4)` in absolute value. -/
theorem abs_defectSlope_le_weak {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ L : ℕ, 0 < L →
      |defectSlope s β L| ≤ ε * (96 * (L : ℝ) ^ 4) := by
  obtain ⟨β₀, hβ₀, hfloor⟩ := plaquette_floor_uniform hs hmax hε
  refine ⟨β₀, hβ₀, fun β hβ L hL ↦ ?_⟩
  have : NeZero L := ⟨hL.ne'⟩
  exact abs_defectSlope_le_of_floors hs hmax (hfloor β hβ (boxHalf4D L))
    (hfloor β hβ (boxFull4D L))

end

end Aperanton.WeakCouplingFloor4D

#print axioms Aperanton.WeakCouplingFloor4D.exists_open_plaquette_floor
#print axioms Aperanton.WeakCouplingFloor4D.wilsonPartition4D_ge_smallBall
#print axioms Aperanton.WeakCouplingFloor4D.wilsonPartition4D_le_exp_max
#print axioms Aperanton.WeakCouplingFloor4D.ymExpect4D_plaqSum_ge_of_smallBall
#print axioms Aperanton.WeakCouplingFloor4D.plaquette_floor_uniform
#print axioms Aperanton.WeakCouplingFloor4D.abs_defectSlope_le_of_floors
#print axioms Aperanton.WeakCouplingFloor4D.abs_defectSlope_le_weak
