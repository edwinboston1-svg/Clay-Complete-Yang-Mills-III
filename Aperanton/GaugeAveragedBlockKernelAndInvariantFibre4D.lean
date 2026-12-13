/-
  Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
  The rotations at the sites are integrated exactly: the block kernel averaged over gauge changes
  gives the same conditional expectation of every gauge-invariant observable, and the averaged
  fibre density is invariant under every gauge change.
  (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.CovariantStapledBlockGauge4D

/-!
# The block kernel averaged over gauge changes, and the gauge-invariant fibre

WHY. On the line that gives `hoffB` (the increment bound `hmgf`, row `OL2`) the moment bounds are
proved level by level along a tower of block steps. The fibre of one step is Wilson's weight
times the block kernel `stapledBlockKer`, and the kernel is NOT invariant under the gauge changes
at the coarse sites (the roots of the trees inside the blocks): row `TSCM` holds those directions
by the convexity of the soft penalty. A direction held by the penalty alone limits a ladder of
levels (the desk note `unify/schur/HOFFB_LADDER_PROOF_LINE_2026-12-07.md`, section 5). This
module proves the exact statement that removes those directions.

WHAT IT HOLDS, FOR EVERY COMPACT GROUP, EVERY COUPLING AND EVERY SHARPNESS, WITH NO PREMISE.

* `GAK1` (`integral_gaugeAveraged_mul_eq`). For a continuous kernel factor `K`, a continuous
  gauge-invariant weight `w`, a continuous gauge-invariant observable `F` and ANY probability `ν`
  on the gauge functions: `∫ K̄ w F = ∫ K w F`, with `K̄ U = ∫ K (g⁻¹ • U) dν(g)`.
* `GAK2` (`gaugeAveraged_gaugeTransform4D_of_left_invariant`). If `ν` does not change under the
  left translation by `h⁻¹`, then `K̄ (h • U) = K̄ U`.
* `GAK3` (`condFluctExpect_eq_gaugeAveraged_kernel`). ON `condFluctExpect`: the conditional
  expectation of a continuous gauge-invariant observable given the coarse field is the
  expectation under Wilson's weight times the averaged kernel.
* `GAK4` (`siteHaar4D`, `siteHaar4D_left_invariant`) and `GAK5`
  (`condFluctExpect_eq_haarAveraged_kernel_and_fibre_gauge_inv`). With the product Haar
  probability on the gauge functions: the form of `GAK3`, and the density
  `K̄ · wilsonBoltzmann4D` of the fibre is invariant under EVERY gauge change of the fine lattice.
  The kernel is already invariant under the changes at the sites that are not coarse sites
  (row `stapledBlockKer_intraBlock_gauge_inv`), so the average is the average over the rotations
  at the roots.
* `GAK0` (`gaugeAveraged_const`): a constant kernel factor is its own average (the degenerate
  instance).

WHAT IT IS NOT. A bound. The convexity of `-log K̄` in a chart, and the tree gauge that also
fixes the roots, are not in this module.
-/

namespace Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 0. The gauge action is continuous in both arguments; the averaged kernel -/

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The gauge change is continuous in the gauge function and the configuration together. -/
theorem continuous_gaugeTransform4D_pair {N : Fin 4 → ℕ} :
    Continuous (fun p : (Site4D N → G) × (Link4D N → G) ↦ gaugeTransform4D p.1 p.2) := by
  refine continuous_pi fun e ↦ ?_
  change Continuous fun p : (Site4D N → G) × (Link4D N → G) ↦
    p.1 e.1 * p.2 e * (p.1 (shiftSite4D e.1 e.2))⁻¹
  exact (((continuous_apply e.1).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    ((continuous_apply (shiftSite4D e.1 e.2)).comp continuous_fst).inv

/-- The kernel factor `K` averaged over the gauge changes drawn from `ν`:
    `K̄ U = ∫ K (g⁻¹ • U) dν(g)`. -/
def gaugeAveraged {N : Fin 4 → ℕ} (ν : Measure (Site4D N → G))
    (K : (Link4D N → G) → ℝ) (U : Link4D N → G) : ℝ :=
  ∫ g, K (gaugeTransform4D g⁻¹ U) ∂ν

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [TopologicalSpace G] in
/-- **`GAK0` (`gaugeAveraged_const`).** A constant kernel factor is its own average. -/
theorem gaugeAveraged_const {N : Fin 4 → ℕ} (ν : Measure (Site4D N → G))
    [IsProbabilityMeasure ν] (c : ℝ) (U : Link4D N → G) :
    gaugeAveraged G ν (fun _ ↦ c) U = c := by
  unfold gaugeAveraged
  rw [integral_const, probReal_univ, one_smul]

/-! ## Section 1 (`GAK1`, `GAK2`). The averaging identity and the invariance -/

omit [T2Space G] in
/-- **`GAK1` (`integral_gaugeAveraged_mul_eq`).** For a continuous kernel factor, a continuous
    gauge-invariant weight, a continuous gauge-invariant observable and any probability on the
    gauge functions, the kernel may be replaced by its average under the integral. -/
theorem integral_gaugeAveraged_mul_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    {K w F : (Link4D N → G) → ℝ} (hK : Continuous K) (hw : Continuous w) (hF : Continuous F)
    (hw_inv : ∀ (g : Site4D N → G) (U : Link4D N → G), w (gaugeTransform4D g U) = w U)
    (hF_inv : ∀ (g : Site4D N → G) (U : Link4D N → G), F (gaugeTransform4D g U) = F U) :
    ∫ U, gaugeAveraged G ν K U * w U * F U ∂(linkHaar4D G N) =
      ∫ U, K U * w U * F U ∂(linkHaar4D G N) := by
  have hconst : ∀ g : Site4D N → G,
      ∫ U, K (gaugeTransform4D g⁻¹ U) * w U * F U ∂(linkHaar4D G N) =
        ∫ U, K U * w U * F U ∂(linkHaar4D G N) := by
    intro g
    set me := (gaugeHomeomorph4D G (N := N) g⁻¹).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
      measurePreserving_gaugeTransform4D G (N := N) g⁻¹
    conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change K (gaugeTransform4D g⁻¹ U) * w U * F U =
      K (gaugeTransform4D g⁻¹ U) * w (gaugeTransform4D g⁻¹ U) * F (gaugeTransform4D g⁻¹ U)
    rw [hw_inv g⁻¹ U, hF_inv g⁻¹ U]
  have hcont : Continuous
      (Function.uncurry fun (g : Site4D N → G) (U : Link4D N → G) ↦
        K (gaugeTransform4D g⁻¹ U) * w U * F U) := by
    change Continuous fun p : (Site4D N → G) × (Link4D N → G) ↦
      K (gaugeTransform4D p.1⁻¹ p.2) * w p.2 * F p.2
    exact ((hK.comp ((continuous_gaugeTransform4D_pair G).comp
      ((continuous_fst.inv).prodMk continuous_snd))).mul (hw.comp continuous_snd)).mul
      (hF.comp continuous_snd)
  have hint : Integrable
      (Function.uncurry fun (g : Site4D N → G) (U : Link4D N → G) ↦
        K (gaugeTransform4D g⁻¹ U) * w U * F U) (ν.prod (linkHaar4D G N)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Link4D N → G, gaugeAveraged G ν K U * w U * F U =
      ∫ g, K (gaugeTransform4D g⁻¹ U) * w U * F U ∂ν := by
    intro U
    unfold gaugeAveraged
    rw [integral_mul_const, integral_mul_const]
  simp_rw [hpt]
  rw [← integral_integral_swap hint]
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [TopologicalSpace G] in
/-- **`GAK2` (`gaugeAveraged_gaugeTransform4D_of_left_invariant`).** If the law `ν` of the gauge
    functions does not change under the left translation by `h⁻¹`, the averaged kernel does not
    change under the gauge change by `h`. -/
theorem gaugeAveraged_gaugeTransform4D_of_left_invariant {N : Fin 4 → ℕ}
    (ν : Measure (Site4D N → G)) (K : (Link4D N → G) → ℝ) (h : Site4D N → G)
    (hν : ∀ φ : (Site4D N → G) → ℝ, ∫ g, φ (h⁻¹ * g) ∂ν = ∫ g, φ g ∂ν)
    (U : Link4D N → G) :
    gaugeAveraged G ν K (gaugeTransform4D h U) = gaugeAveraged G ν K U := by
  unfold gaugeAveraged
  have hpt : ∀ g : Site4D N → G,
      K (gaugeTransform4D g⁻¹ (gaugeTransform4D h U)) =
        K (gaugeTransform4D (h⁻¹ * g)⁻¹ U) := by
    intro g
    rw [← gaugeTransform4D_mul, mul_inv_rev, inv_inv]
  simp_rw [hpt]
  exact hν (fun g ↦ K (gaugeTransform4D g⁻¹ U))

/-! ## Section 2 (`GAK3`). The conditional expectation given the coarse field -/

omit [T2Space G] in
/-- **`GAK3` (`condFluctExpect_eq_gaugeAveraged_kernel`).** The conditional expectation of a
    continuous gauge-invariant observable given the coarse field `V` is the expectation under
    Wilson's weight times the block kernel averaged over the gauge changes drawn from any
    probability `ν`. -/
theorem condFluctExpect_eq_gaugeAveraged_kernel {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {F : (Link4D Nf → G) → ℝ} (hF_c : Continuous F)
    (hF_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), F (gaugeTransform4D g U) = F U)
    (ν : Measure (Site4D Nf → G)) [IsProbabilityMeasure ν] (V : Link4D Nc → G) :
    condFluctExpect G s a β F V =
      (∫ U, gaugeAveraged G ν
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
          wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G Nf)) /
        ∫ U, gaugeAveraged G ν
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
          wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf) := by
  have hK : Continuous fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hw : Continuous fun U : Link4D Nf → G ↦ wilsonBoltzmann4D s β U :=
    continuous_wilsonBoltzmann4D G hs β
  have hw_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      wilsonBoltzmann4D s β (gaugeTransform4D g U) = wilsonBoltzmann4D s β U :=
    fun g U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β g U
  have hnum := integral_gaugeAveraged_mul_eq G ν hK hw hF_c hw_inv hF_inv
  have hden := integral_gaugeAveraged_mul_eq G ν hK hw
    (continuous_const : Continuous fun _ : Link4D Nf → G ↦ (1 : ℝ)) hw_inv (fun _ _ ↦ rfl)
  simp only [mul_one] at hden
  unfold condFluctExpect coarseBoltzmann4D
  rw [hnum, hden]

/-! ## Section 3 (`GAK4`, `GAK5`). The Haar law on the gauge functions -/

/-- The product Haar probability on the gauge functions `Site4D N → G`. -/
def siteHaar4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Measure (Site4D N → G) :=
  Measure.pi (fun _ : Site4D N ↦ probHaar G)

instance instIsProbabilityMeasureSiteHaar4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    IsProbabilityMeasure (siteHaar4D G N) := by
  unfold siteHaar4D
  infer_instance

omit [T2Space G] [SecondCountableTopology G] in
/-- **`GAK4` (`siteHaar4D_left_invariant`).** The Haar law on the gauge functions does not
    change under a left translation. -/
theorem siteHaar4D_left_invariant (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (h : Site4D N → G) (φ : (Site4D N → G) → ℝ) :
    ∫ g, φ (h * g) ∂(siteHaar4D G N) = ∫ g, φ g ∂(siteHaar4D G N) := by
  unfold siteHaar4D
  exact integral_mul_left_eq_self φ h

omit [T2Space G] in
/-- **`GAK5` (`condFluctExpect_eq_haarAveraged_kernel_and_fibre_gauge_inv`).** With the Haar law
    on the gauge functions: (1) the conditional expectation of a continuous gauge-invariant
    observable given the coarse field is the expectation under Wilson's weight times the
    Haar-averaged block kernel; (2) that density is invariant under every gauge change of the
    fine lattice. -/
theorem condFluctExpect_eq_haarAveraged_kernel_and_fibre_gauge_inv {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (V : Link4D Nc → G) :
    (∀ {F : (Link4D Nf → G) → ℝ}, Continuous F →
      (∀ (g : Site4D Nf → G) (U : Link4D Nf → G), F (gaugeTransform4D g U) = F U) →
      condFluctExpect G s a β F V =
        (∫ U, gaugeAveraged G (siteHaar4D G Nf)
              (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
            wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G Nf)) /
          ∫ U, gaugeAveraged G (siteHaar4D G Nf)
              (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
            wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf)) ∧
    ∀ (h : Site4D Nf → G) (U : Link4D Nf → G),
      gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V)
            (gaugeTransform4D h U) *
          wilsonBoltzmann4D s β (gaugeTransform4D h U) =
        gaugeAveraged G (siteHaar4D G Nf)
            (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
          wilsonBoltzmann4D s β U := by
  refine ⟨fun {F} hF_c hF_inv ↦
    condFluctExpect_eq_gaugeAveraged_kernel G hs hs_conj a β hF_c hF_inv (siteHaar4D G Nf) V,
    fun h U ↦ ?_⟩
  rw [gaugeAveraged_gaugeTransform4D_of_left_invariant G (siteHaar4D G Nf) _ h
      (fun φ ↦ siteHaar4D_left_invariant G Nf h⁻¹ φ) U,
    wilsonBoltzmann4D_gauge_invariant s hs_conj β h U]

end

end Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
