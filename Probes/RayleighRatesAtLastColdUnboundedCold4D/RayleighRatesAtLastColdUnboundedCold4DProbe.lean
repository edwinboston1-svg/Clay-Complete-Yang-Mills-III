import Aperanton.RayleighRatesAtLastColdUnboundedCold4D

/-! Known answers of `RayleighRatesAtLastColdUnboundedCold4D`:
RL1 at `β₁ = β₀`; RL3 with `γ_up = γ_dn`; the hypothesis of RL2 from its left side, and RL2 on
it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.PairLawChainFormAndOneStepSlope4D
open Aperanton.RayleighRatesAtLastColdUnboundedCold4D

/-- RL1 at `β₁ = β₀`: the step of length zero. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β₀ γ_dn γ_up S_max : ℝ} (hβ₀ : 0 < β₀)
    (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 80)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₀,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ_dn * polyAxis0Defect G R b K N (slice4 N) + γ_up * (1 / 75) ≤ S_max ∧
          GramSliceRayleighRates G (slice4 N) R b K γ_dn γ_up) :
    swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 75 :=
  swapDefect4D_step_of_eventually_rayleigh_stretch G R hβ₀ le_rfl hγ_dn hγ_up hS
    (by rw [sub_self, mul_zero]; norm_num) N hA₀ hsub_ev

open scoped Classical in
/-- RL3 with one constant on both sides. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    {γ : ℝ} (i₀ : SliceMode M d K)
    (htop : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (hpos₀ : 0 < gramEig G M R β K i₀)
    (W : Matrix (SliceMode M d K) (SliceMode M d K) ℝ)
    (hW : ∀ i, W i i = gramRayleighDiag G M R β K i)
    (hdn : GeneratorFormAt
      (W.submatrix (Subtype.val : {i : SliceMode M d K // 0 < gramEig G M R β K i} → _)
        Subtype.val)
      (fun i ↦ gramEig G M R β K i.1) ⟨i₀, hpos₀⟩ γ)
    (hup : GeneratorFormAt
      ((-W).submatrix (Subtype.val : {i : SliceMode M d K // 0 < gramEig G M R β K i} → _)
        Subtype.val)
      (fun i ↦ gramEig G M R β K i.1) ⟨i₀, hpos₀⟩ γ) :
    GramSliceRayleighRates G M R β K γ γ :=
  gramSliceRayleighRates_of_generatorForms G M R β K i₀ htop hpos₀ W hW hdn hup

/-- The hypothesis of RL2 holds, with any constants, where the last cold couplings of the dyadic
    sides pass every ceiling infinitely often (its left side); RL2 on it. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (h : ∀ B : ℝ, ∃ᶠ k : ℕ in atTop, B ≤ lastColdOf G L (2 ^ k * (2 * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_rayleighRates_at_lastCold G L hM (by
    intro B _
    exact ⟨0, 0, 1, 1 / 1950, le_rfl, le_rfl, one_pos, by norm_num, by norm_num,
      (h B).mono fun _ hk ↦ Or.inl hk⟩)
