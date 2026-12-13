/-
  Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D
  The sharpness that holds the rotations at the coarse sites is FREE: for a gauge-invariant
  observable the conditional expectation given the coarse field can be written, exactly, with a
  block kernel of any sharpness `b` holding those rotations and the kernel of the tower's own
  sharpness `a` entering only through its average over them.
  (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

/-!
# An exactly normalised gauge-fixing weight, and the fibre with a free sharpness

WHY. Row `TSCM` holds the rotations at the coarse sites by the soft penalty of the block kernel,
whose sharpness `a = a_ker β` has to stay small against the coupling. In a ladder of levels that
penalty competes with an error that grows with the level (the desk note
`unify/schur/HOFFB_LADDER_PROOF_LINE_2026-12-07.md`, section 5). This module proves the exact
identity that separates the two roles of the kernel.

WHAT IT HOLDS, FOR EVERY COMPACT GROUP, COUPLING AND PAIR OF SHARPNESSES, WITH NO PREMISE.

* `SFG0` (`continuous_gaugeAveraged`, `gaugeAveraged_pos`). The averaged kernel factor is
  continuous, and positive for a positive factor.
* `SFG1` (`gaugeAveraged_div_self_eq_one`). For a law of the gauge functions that does not change
  under left translations, the weight `ρ₀ / (average of ρ₀)` has the average `1` at every
  configuration.
* `SFG2` (`integral_gaugeFixingWeight_insert_eq`). That weight may be inserted in the integral of
  a gauge-invariant density against a gauge-invariant observable (the exact form of the
  Faddeev–Popov step, with no determinant: the normalisation is the average itself).
* `SFG3` (`integral_kernel_eq_gaugeFixed_averaged`). For two kernel factors `Ka`, `Kb`:
  `∫ Ka w F = ∫ (Kb / K̄b) (K̄a w) F`.
* `SFG4` (`condFluctExpect_eq_sharpnessFree_gaugeFixed`). ON `condFluctExpect`: for every `b`,
  the conditional expectation at the sharpness `a` is the expectation under the density
  `(K_b / K̄_b) · K̄_a · wilsonBoltzmann4D`.
* `SFG5` (`gaugeFixed_density_same_sharpness`). THE KNOWN ANSWER: at `b = a` that density is
  `K_a · wilsonBoltzmann4D`, the fibre of the definition.
* `SFG6` (`condFluctExpect_eq_sharpnessFree_nonTree_integral`). The same in the tree gauge inside
  the blocks: a ratio of integrals over the non-tree bonds, with unit Jacobian.

WHAT IT IS NOT. A bound. The convexity of the density of `SFG4` on a chart box for a large `b`
is not in this module.
-/

namespace Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 0 (`SFG0`). The averaged factor is continuous and positive -/

/-- **`SFG0a` (`continuous_gaugeAveraged`).** The average of a continuous kernel factor is
    continuous. -/
theorem continuous_gaugeAveraged {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsFiniteMeasure ν]
    {K : (Link4D N → G) → ℝ} (hK : Continuous K) :
    Continuous (gaugeAveraged G ν K) := by
  change Continuous fun U : Link4D N → G ↦ ∫ g, K (gaugeTransform4D g⁻¹ U) ∂ν
  exact continuous_integral_compact ν
    (fun (U : Link4D N → G) (g : Site4D N → G) ↦ K (gaugeTransform4D g⁻¹ U))
    (hK.comp ((continuous_gaugeTransform4D_pair G).comp
      ((continuous_snd.inv).prodMk continuous_fst)))

/-- **`SFG0b` (`gaugeAveraged_pos`).** The average of a continuous positive kernel factor under
    a probability is positive. -/
theorem gaugeAveraged_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    {K : (Link4D N → G) → ℝ} (hK : Continuous K) (hpos : ∀ U, 0 < K U)
    (U : Link4D N → G) :
    0 < gaugeAveraged G ν K U := by
  obtain ⟨U₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hK.continuousOn
  have hle : ∀ g : Site4D N → G, K U₀ ≤ K (gaugeTransform4D g⁻¹ U) := fun g ↦
    hmin (Set.mem_univ _)
  have hint : Integrable (fun g : Site4D N → G ↦ K (gaugeTransform4D g⁻¹ U)) ν :=
    (hK.comp ((continuous_gaugeTransform4D_pair G).comp
      (continuous_inv.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (K U₀)) hint hle
  rw [integral_const, probReal_univ, one_smul] at h
  exact lt_of_lt_of_le (hpos U₀) h

/-! ## Section 1 (`SFG1`, `SFG2`, `SFG3`). The normalised weight and its insertion -/

/-- **`SFG1` (`gaugeAveraged_div_self_eq_one`).** For a probability on the gauge functions that
    does not change under left translations, the weight `ρ₀ / (average of ρ₀)` has the average
    `1`. -/
theorem gaugeAveraged_div_self_eq_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    (hν : ∀ (h : Site4D N → G) (φ : (Site4D N → G) → ℝ),
      ∫ g, φ (h * g) ∂ν = ∫ g, φ g ∂ν)
    {ρ₀ : (Link4D N → G) → ℝ} (hρ : Continuous ρ₀) (hpos : ∀ U, 0 < ρ₀ U)
    (U : Link4D N → G) :
    gaugeAveraged G ν (fun U' ↦ ρ₀ U' / gaugeAveraged G ν ρ₀ U') U = 1 := by
  have hN_inv : ∀ g : Site4D N → G,
      gaugeAveraged G ν ρ₀ (gaugeTransform4D g⁻¹ U) = gaugeAveraged G ν ρ₀ U := fun g ↦
    gaugeAveraged_gaugeTransform4D_of_left_invariant G ν ρ₀ g⁻¹
      (fun φ ↦ hν (g⁻¹)⁻¹ φ) U
  have hN_pos : 0 < gaugeAveraged G ν ρ₀ U := gaugeAveraged_pos G ν hρ hpos U
  have hstep : gaugeAveraged G ν (fun U' ↦ ρ₀ U' / gaugeAveraged G ν ρ₀ U') U =
      ∫ g, ρ₀ (gaugeTransform4D g⁻¹ U) / gaugeAveraged G ν ρ₀ U ∂ν := by
    change ∫ g, ρ₀ (gaugeTransform4D g⁻¹ U) /
        gaugeAveraged G ν ρ₀ (gaugeTransform4D g⁻¹ U) ∂ν = _
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change ρ₀ (gaugeTransform4D g⁻¹ U) /
        gaugeAveraged G ν ρ₀ (gaugeTransform4D g⁻¹ U) = _
    rw [hN_inv g]
  rw [hstep, integral_div]
  change gaugeAveraged G ν ρ₀ U / gaugeAveraged G ν ρ₀ U = 1
  exact div_self hN_pos.ne'

/-- **`SFG2` (`integral_gaugeFixingWeight_insert_eq`).** The normalised weight may be inserted
    in the integral of a continuous gauge-invariant density `J` against a continuous
    gauge-invariant observable `F`. -/
theorem integral_gaugeFixingWeight_insert_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    (hν : ∀ (h : Site4D N → G) (φ : (Site4D N → G) → ℝ),
      ∫ g, φ (h * g) ∂ν = ∫ g, φ g ∂ν)
    {ρ₀ J F : (Link4D N → G) → ℝ} (hρ : Continuous ρ₀) (hpos : ∀ U, 0 < ρ₀ U)
    (hJ : Continuous J) (hF : Continuous F)
    (hJ_inv : ∀ (g : Site4D N → G) (U : Link4D N → G), J (gaugeTransform4D g U) = J U)
    (hF_inv : ∀ (g : Site4D N → G) (U : Link4D N → G), F (gaugeTransform4D g U) = F U) :
    ∫ U, (ρ₀ U / gaugeAveraged G ν ρ₀ U) * J U * F U ∂(linkHaar4D G N) =
      ∫ U, J U * F U ∂(linkHaar4D G N) := by
  have hK : Continuous fun U : Link4D N → G ↦ ρ₀ U / gaugeAveraged G ν ρ₀ U :=
    hρ.div (continuous_gaugeAveraged G ν hρ)
      (fun U ↦ (gaugeAveraged_pos G ν hρ hpos U).ne')
  calc ∫ U, (ρ₀ U / gaugeAveraged G ν ρ₀ U) * J U * F U ∂(linkHaar4D G N)
      = ∫ U, gaugeAveraged G ν (fun U' ↦ ρ₀ U' / gaugeAveraged G ν ρ₀ U') U * J U * F U
          ∂(linkHaar4D G N) :=
        (integral_gaugeAveraged_mul_eq G ν hK hJ hF hJ_inv hF_inv).symm
    _ = ∫ U, J U * F U ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
        change gaugeAveraged G ν (fun U' ↦ ρ₀ U' / gaugeAveraged G ν ρ₀ U') U * J U * F U =
          J U * F U
        rw [gaugeAveraged_div_self_eq_one G ν hν hρ hpos U, one_mul]

/-- **`SFG3` (`integral_kernel_eq_gaugeFixed_averaged`).** For two continuous kernel factors
    `Ka`, `Kb` (`Kb` positive), a continuous gauge-invariant weight and a continuous
    gauge-invariant observable: the kernel `Ka` may be replaced by `(Kb / K̄b) · K̄a`. -/
theorem integral_kernel_eq_gaugeFixed_averaged {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    (hν : ∀ (h : Site4D N → G) (φ : (Site4D N → G) → ℝ),
      ∫ g, φ (h * g) ∂ν = ∫ g, φ g ∂ν)
    {Ka Kb w F : (Link4D N → G) → ℝ} (hKa : Continuous Ka) (hKb : Continuous Kb)
    (hKb_pos : ∀ U, 0 < Kb U) (hw : Continuous w) (hF : Continuous F)
    (hw_inv : ∀ (g : Site4D N → G) (U : Link4D N → G), w (gaugeTransform4D g U) = w U)
    (hF_inv : ∀ (g : Site4D N → G) (U : Link4D N → G), F (gaugeTransform4D g U) = F U) :
    ∫ U, Ka U * w U * F U ∂(linkHaar4D G N) =
      ∫ U, (Kb U / gaugeAveraged G ν Kb U) * (gaugeAveraged G ν Ka U * w U) * F U
        ∂(linkHaar4D G N) := by
  have hJ_c : Continuous fun U : Link4D N → G ↦ gaugeAveraged G ν Ka U * w U :=
    (continuous_gaugeAveraged G ν hKa).mul hw
  have hJ_inv : ∀ (g : Site4D N → G) (U : Link4D N → G),
      gaugeAveraged G ν Ka (gaugeTransform4D g U) * w (gaugeTransform4D g U) =
        gaugeAveraged G ν Ka U * w U := fun g U ↦ by
    rw [gaugeAveraged_gaugeTransform4D_of_left_invariant G ν Ka g (fun φ ↦ hν g⁻¹ φ) U,
      hw_inv g U]
  calc ∫ U, Ka U * w U * F U ∂(linkHaar4D G N)
      = ∫ U, gaugeAveraged G ν Ka U * w U * F U ∂(linkHaar4D G N) :=
        (integral_gaugeAveraged_mul_eq G ν hKa hw hF hw_inv hF_inv).symm
    _ = ∫ U, (Kb U / gaugeAveraged G ν Kb U) * (gaugeAveraged G ν Ka U * w U) * F U
          ∂(linkHaar4D G N) :=
        (integral_gaugeFixingWeight_insert_eq G ν hν hKb hKb_pos hJ_c hF hJ_inv hF_inv).symm

/-- **`SFG5` (`gaugeFixed_density_same_sharpness`).** THE KNOWN ANSWER: with the same kernel
    factor in both roles the density is the kernel factor times the weight. -/
theorem gaugeFixed_density_same_sharpness {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    {K : (Link4D N → G) → ℝ} (hK : Continuous K) (hpos : ∀ U, 0 < K U)
    (w : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    (K U / gaugeAveraged G ν K U) * (gaugeAveraged G ν K U * w U) = K U * w U := by
  have hne : gaugeAveraged G ν K U ≠ 0 := (gaugeAveraged_pos G ν hK hpos U).ne'
  field_simp

/-! ## Section 2 (`SFG4`, `SFG6`). The conditional expectation given the coarse field -/

/-- **`SFG4` (`condFluctExpect_eq_sharpnessFree_gaugeFixed`).** For every sharpness `b`: the
    conditional expectation of a continuous gauge-invariant observable given the coarse field,
    at the sharpness `a`, is the expectation under the density
    `(K_b / K̄_b) · K̄_a · wilsonBoltzmann4D`, the bars the Haar averages over the gauge
    functions. -/
theorem condFluctExpect_eq_sharpnessFree_gaugeFixed {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a b β : ℝ) {F : (Link4D Nf → G) → ℝ} (hF_c : Continuous F)
    (hF_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), F (gaugeTransform4D g U) = F U)
    (V : Link4D Nc → G) :
    condFluctExpect G s a β F V =
      (∫ U, (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U V /
              gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V) U) *
            (gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
              wilsonBoltzmann4D s β U) * F U ∂(linkHaar4D G Nf)) /
        ∫ U, (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U V /
              gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V) U) *
            (gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
              wilsonBoltzmann4D s β U) ∂(linkHaar4D G Nf) := by
  have hKa : Continuous fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hKb : Continuous fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs b V
  have hKb_pos : ∀ U : Link4D Nf → G, 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U V :=
    fun U ↦ stapledBlockKer_pos G hs b U V
  have hw : Continuous fun U : Link4D Nf → G ↦ wilsonBoltzmann4D s β U :=
    continuous_wilsonBoltzmann4D G hs β
  have hw_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      wilsonBoltzmann4D s β (gaugeTransform4D g U) = wilsonBoltzmann4D s β U :=
    fun g U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β g U
  have hν : ∀ (h : Site4D Nf → G) (φ : (Site4D Nf → G) → ℝ),
      ∫ g, φ (h * g) ∂(siteHaar4D G Nf) = ∫ g, φ g ∂(siteHaar4D G Nf) :=
    fun h φ ↦ siteHaar4D_left_invariant G Nf h φ
  have hnum := integral_kernel_eq_gaugeFixed_averaged G (siteHaar4D G Nf) hν hKa hKb hKb_pos
    hw hF_c hw_inv hF_inv
  have hden := integral_kernel_eq_gaugeFixed_averaged G (siteHaar4D G Nf) hν hKa hKb hKb_pos
    hw (continuous_const : Continuous fun _ : Link4D Nf → G ↦ (1 : ℝ)) hw_inv
    (fun _ _ ↦ rfl)
  simp only [mul_one] at hden
  unfold condFluctExpect coarseBoltzmann4D
  rw [hnum, hden]

/-- **`SFG6` (`condFluctExpect_eq_sharpnessFree_nonTree_integral`).** The form of `SFG4` in the
    tree gauge inside the blocks: a ratio of integrals over the non-tree bonds, with unit
    Jacobian. -/
theorem condFluctExpect_eq_sharpnessFree_nonTree_integral {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a b β : ℝ) {F : (Link4D Nf → G) → ℝ} (hF_c : Continuous F)
    (hF_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), F (gaugeTransform4D g U) = F U)
    (V : Link4D Nc → G) :
    condFluctExpect G s a β F V =
      (∫ W : NonTreeLink4D Nc Nf → G,
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b (extendTreeOne W) V /
              gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V)
                (extendTreeOne W)) *
            (gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V)
                (extendTreeOne W) *
              wilsonBoltzmann4D s β (extendTreeOne W)) * F (extendTreeOne W)
          ∂(nonTreeHaar4D G Nc Nf)) /
        ∫ W : NonTreeLink4D Nc Nf → G,
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b (extendTreeOne W) V /
              gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V)
                (extendTreeOne W)) *
            (gaugeAveraged G (siteHaar4D G Nf)
                (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V)
                (extendTreeOne W) *
              wilsonBoltzmann4D s β (extendTreeOne W))
          ∂(nonTreeHaar4D G Nc Nf) := by
  have hKa : Continuous fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hKb : Continuous fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs b V
  have hKb_pos : ∀ U : Link4D Nf → G, 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U V :=
    fun U ↦ stapledBlockKer_pos G hs b U V
  have hw : Continuous fun U : Link4D Nf → G ↦ wilsonBoltzmann4D s β U :=
    continuous_wilsonBoltzmann4D G hs β
  have hν : ∀ (h : Site4D Nf → G) (φ : (Site4D Nf → G) → ℝ),
      ∫ g, φ (h * g) ∂(siteHaar4D G Nf) = ∫ g, φ g ∂(siteHaar4D G Nf) :=
    fun h φ ↦ siteHaar4D_left_invariant G Nf h φ
  have hAa := continuous_gaugeAveraged G (siteHaar4D G Nf) hKa
  have hAb := continuous_gaugeAveraged G (siteHaar4D G Nf) hKb
  have hAb_ne : ∀ U : Link4D Nf → G, gaugeAveraged G (siteHaar4D G Nf)
      (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V) U ≠ 0 := fun U ↦
    (gaugeAveraged_pos G (siteHaar4D G Nf) hKb hKb_pos U).ne'
  have hD_c : Continuous fun U : Link4D Nf → G ↦
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U V /
          gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V) U) *
        (gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
          wilsonBoltzmann4D s β U) :=
    (hKb.div hAb hAb_ne).mul (hAa.mul hw)
  have hD_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b (gaugeTransform4D g U) V /
          gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V)
            (gaugeTransform4D g U)) *
        (gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V)
            (gaugeTransform4D g U) *
          wilsonBoltzmann4D s β (gaugeTransform4D g U)) =
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U V /
          gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s b U' V) U) *
        (gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
          wilsonBoltzmann4D s β U) := by
    intro g hgc U
    rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj b hgc U V,
      gaugeAveraged_gaugeTransform4D_of_left_invariant G (siteHaar4D G Nf) _ g
        (fun φ ↦ hν g⁻¹ φ) U,
      gaugeAveraged_gaugeTransform4D_of_left_invariant G (siteHaar4D G Nf) _ g
        (fun φ ↦ hν g⁻¹ φ) U,
      wilsonBoltzmann4D_gauge_invariant s hs_conj β g U]
  have hnum := integral_linkHaar4D_eq_nonTree_integral G hNf (hD_c.mul hF_c)
    (fun g hgc U ↦ by
      have h1 := hD_inv g hgc U
      have h2 := hF_inv g U
      simp only [Pi.mul_apply]
      rw [h1, h2])
  have hden := integral_linkHaar4D_eq_nonTree_integral G hNf hD_c hD_inv
  rw [condFluctExpect_eq_sharpnessFree_gaugeFixed G hs hs_conj a b β hF_c hF_inv V]
  exact congrArg₂ (· / ·) hnum hden

end

end Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D
