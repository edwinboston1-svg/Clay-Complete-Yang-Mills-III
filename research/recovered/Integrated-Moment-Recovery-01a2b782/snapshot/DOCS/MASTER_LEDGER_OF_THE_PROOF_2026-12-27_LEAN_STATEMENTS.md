# The Lean statements of the master ledger, copied from the files

2026-12-27. Written by `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/vf/ledger_extract.cjs` from `LEAN/aperanton/Aperanton/`; nothing here is typed by hand. A theorem is shown to the end of its statement, without its proof.
A statement with hypotheses is an implication; which of its hypotheses are open is said in the ledger. The number after a file is its root, the line of its import in the root file at the commit named in the ledger.

## The target

### `ClayYangMillsStatement4D`

`ClayCompleteJaffeWittenTarget4D.lean`, line 1573, root 391, sha256 `f5b74e2962eafdb0…`

```lean
def ClayYangMillsStatement4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G],
    Nonempty (IsCompactConnectedSimpleLieGroup G) →
    ∃ L : IsCompactConnectedSimpleLieGroup G,
      Nonempty (ClayCompleteYangMills4D G L)
```

### `ClayCompleteYangMills4D`

`ClayCompleteJaffeWittenTarget4D.lean`, line 1532, root 391, sha256 `f5b74e2962eafdb0…`

```lean
structure ClayCompleteYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    extends GroundedYangMills4D G L where
  jw1_local_poly :
    MultiChannelCurvatureFieldSystem4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
  jw2_asymptotic_freedom :
    ShortDistanceAsymptoticFreedomClause4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
  jw3_stress_tensor :
    ConservedContinuumStressTensorClause4D G L
      toGroundedYangMills4D.toGroundedYangMills4DCore jw1_local_poly
  jw4_wilson_ope :
    ShortDistanceWilsonOPEClause4D G L toGroundedYangMills4D jw1_local_poly jw2_asymptotic_freedom
  cp10_tube_holo :
    ForwardTubeHolomorphyClause4D G L toGroundedYangMills4D.toGroundedYangMills4DCore jw1_local_poly
```

### `GroundedYangMills4D`

`ClayMillenniumSpec4D.lean`, line 1582, not itself a line of the root file, sha256 `23d36e8ef67b0206…`

```lean
structure GroundedYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    extends GroundedYangMills4DCore G L where
  /-- Strictly positive connected positive-time variance. -/
  hPos_variance : ∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 < (schwinger 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖schwinger 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
        ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
          (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖ ^ 2
  /-- A state orthogonal to the vacuum: the mass `m` of the source is finite. -/
  hExcited_nonempty : ∃ ψ : H, ⟪Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0
  /-- Non-Gaussian interacting 4D theory: nonzero shift-invariant 4-point Ursell cumulant. -/
  hUrsell4_ne_zero : ∃ T : SeparatedTestQuadruple4D, ursellCumulant4 schwinger T ≠ 0
```

### `GroundedYangMills4DCore`

`ClayMillenniumSpec4D.lean`, line 1412, not itself a line of the root file, sha256 `23d36e8ef67b0206…`

```lean
structure GroundedYangMills4DCore
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) where
  /-- Lattice torus side sequence `N_lat m > 0`. -/
  N_lat : ℕ → ℕ
  hN_pos : ∀ m : ℕ, 0 < N_lat m
  /-- UV lattice spacing sequence `a_lat m > 0` with `a_lat m → 0`. -/
  a_lat : ℕ → ℝ
  ha_pos : ∀ m : ℕ, 0 < a_lat m
  ha_tendsto_zero : Filter.Tendsto a_lat Filter.atTop (nhds 0)
  /-- Mandatory growing physical IR box side `(N_lat m : ℝ) * a_lat m → +∞`. -/
  hIR_tendsto_atTop : Filter.Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) Filter.atTop Filter.atTop
  /-- Weak-coupling Wilson inverse coupling schedule `β_lat m > 0` with `β_lat m → +∞`. -/
  β_lat : ℕ → ℝ
  hβ_pos : ∀ m : ℕ, 0 < β_lat m
  hβ_tendsto_atTop : Filter.Tendsto β_lat Filter.atTop Filter.atTop
  /-- Gauge-invariant, torus-translation-covariant local lattice site observable `φ_lat m`. -/
  φ_lat : ∀ m : ℕ,
    Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)) →
    (Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G) → ℝ
  hφ_gauge_inv : ∀ (m : ℕ)
    (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)))
    (g : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G)
    (U : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G),
    φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U
  hφ_shift_cov : ∀ (m : ℕ)
    (x v : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)))
    (U : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G),
    φ_lat m (x + v) (Aperanton.Peristrophe.shiftConfig v U) = φ_lat m x U
  /-- Locality and continuity of the lattice field (added 2026-11-15, page §6): `φ_lat m x` is a
      continuous function of the links whose base site lies within `r_loc m` lattice steps of
      `x`, and the radius shrinks to a point in the physical units. -/
  r_loc : ℕ → ℕ
  hr_loc_tendsto_zero :
    Filter.Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) Filter.atTop (nhds 0)
  hφ_local : ∀ (m : ℕ)
    (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)))
    (U V : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G),
    (∀ e : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)),
      SiteNear4D (Aperanton.Peristrophe.cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
    φ_lat m x U = φ_lat m x V
  hφ_cont : ∀ (m : ℕ)
    (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m))),
    Continuous (φ_lat m x)
  /-- Continuum Euclidean off-diagonal Schwinger functionals `S_n : 𝓓_n →ₗ[ℂ] ℂ`. -/
  schwinger : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  /-- Genuine 4D Haar-Wilson lattice origin for EVERY order `n` and off-diagonal test `F`. -/
  hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    Filter.Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        Aperanton.Peristrophe.latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
          (Aperanton.Peristrophe.cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
      Filter.atTop (nhds (schwinger n F))
  /-- Normalization `S_0(F) = F(0)`. -/
  hSchwinger_zero : ∀ F : OffDiagSchwartzSubmodule 0, schwinger 0 F = F.1 0
  /-- Osterwalder-Schrader `(E0')`/`(P_3)` off-diagonal Schwartz temperedness: a bound by the
      Schwartz norm of the order `q_OS * (n + 1)`, linear in the order `n` of the functional
      (corrected 2026-11-15: one seminorm fixed in `n` admits no term, page §5). -/
  C_OS : ℝ
  q_OS : ℕ
  hC_OS_pos : 0 < C_OS
  hSchwinger_tempered : ∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
    IsOffDiagWithSep n δ R F.1 →
    ‖schwinger n F‖ ≤
      C_OS ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
        (Finset.Iic (q_OS * (n + 1), q_OS * (n + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) F.1
  /-- Full Euclidean `E(4) = ℝ^4 ⋊ O(4)` and Bose permutation invariance on `𝓓_n`. -/
  hSchwinger_shift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
    schwinger n (offDiagShiftN n a F) = schwinger n F
  hSchwinger_o4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    schwinger n (offDiagO4N n R F) = schwinger n F
  hSchwinger_perm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
    schwinger n (offDiagPermN n σ F) = schwinger n F
  /-- Two-point reflection positivity. -/
  hSchwinger_rp2 : ∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 ≤ (schwinger 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re
  /-- Separable complete complex relativistic Hilbert space `(H, Ω, U_poincare, U_tube)`. -/
  H : SeparableComplexHilbert
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  U_poincare : PoincareProper4D → (H →L[ℂ] H)
  hU_one : U_poincare 1 = ContinuousLinearMap.id ℂ H
  hU_mul : ∀ g₁ g₂ : PoincareProper4D,
    U_poincare (g₁ * g₂) = (U_poincare g₁).comp (U_poincare g₂)
  hU_vacuum : ∀ g : PoincareProper4D, U_poincare g Ω = Ω
  hU_unitary : ∀ (g : PoincareProper4D) (φ ψ : H),
    ⟪U_poincare g φ, U_poincare g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ
  hU_trans_cont : ∀ ψ : H, Continuous (fun a : Spacetime4 ↦ U_poincare ⟨a, 1⟩ ψ)
  /-- Global Minkowski Wightman tempered distributions `W_n ∈ 𝓢'((ℝ^4)^n, ℂ)`. -/
  wightman : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  hWightman_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, wightman 0 F = F 0
  hWightman_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
    wightman n (schwartzShiftN n a F) = wightman n F
  hWightman_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
    wightman n (schwartzLorentzN n Λ F) = wightman n F
  hWightman_locality : ∀ (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
    wightman n (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = wightman n F
  /-- Borchers / GNS state map reconstructing `H` from `wightman`: the CONTINUOUS map
      `wightmanState r F = ∫ F(x) φ(x₀) ⋯ φ(x_{r-1}) Ω dx`, the vacuum cyclic (the linear SPAN of
      the ranges dense), the covariance `U(a, Λ) φ(F) Ω = φ(F ∘ (a, Λ)⁻¹) Ω`, and the Wightman
      inner product at EVERY pair `(r, s)` on products of one-point functions of compact support
      (corrected 2026-11-15, page §5: the state map was linear only, the union of the ranges was
      asked to be dense, the covariance composed with `Λ`, and the inner product was tied at the
      pair `(1, 1)` only, with a conjugation on the state side). -/
  wightmanState : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] H
  hState_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, wightmanState 0 F = F 0 • Ω
  hState_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanState r)) : Set H)
  hState_poincare : ∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN r) ℂ),
    U_poincare ⟨a, Λ⟩ (wightmanState r F) =
      wightmanState r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))
  hState_vacuum_inner : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
    ⟪Ω, wightmanState r F⟫_ℂ = wightman r F
  hState_inner : ∀ (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪wightmanState r (schwartzProdOfCpt r R f hR hf),
      wightmanState s (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      wightman (r + s)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
  /-- Single holomorphic forward-tube function `tubeFn m` bridging `schwinger (m + 1)` and `wightman (m + 1)`. -/
  tubeFn : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ
  hTube_holo : ∀ (m : ℕ) (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
    (∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) →
    DifferentiableAt ℂ (fun z : ℂ ↦ tubeFn m (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
      (ζ₀ j₀ μ₀)
  hTube_schwinger_bridge : ∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    schwinger (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn m (wickDiff m x)
  hTube_wightman_boundary : ∀ (m : ℕ) (η : Spacetime4), η ∈ ForwardCone4D →
    ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * tubeFn m (minkowskiTubeDiff m η ε x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (wightman (m + 1) F))
  /-- Strict physical mass gap `Δ > 0`, Streater-Wightman spectral support, & forward-tube contraction. -/
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hFourier_spec_all : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_poincare ⟨x, 1⟩ ψ⟫_ℂ) = 0
  hFourier_spec_perp : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    ⟪Ω, ψ⟫_ℂ = 0 →
    (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_poincare ⟨x, 1⟩ ψ⟫_ℂ) = 0
  U_tube : Spacetime4 → Spacetime4 → (H →L[ℂ] H)
  hTube_real : ∀ x : Spacetime4, U_tube x 0 = U_poincare ⟨x, 1⟩
  hTube_semigroup : ∀ (x₁ y₁ x₂ y₂ : Spacetime4),
    y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
    U_tube (x₁ + x₂) (y₁ + y₂) = (U_tube x₁ y₁).comp (U_tube x₂ y₂)
  hTube_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4),
    y ∈ ClosedForwardCone4D →
    (U_poincare ⟨0, Λ⟩).comp ((U_tube x y).comp (U_poincare ⟨0, Λ⁻¹⟩)) =
      U_tube (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y)
  hTube_massGap : ∀ (ψ : H) (x y : Spacetime4),
    ⟪Ω, ψ⟫_ℂ = 0 →
    y ∈ ClosedForwardCone4D →
    ‖U_tube x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖
```

## The end theorems

### `su2_complete_of_cold_schedule_with_furtherMixing`

`EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean`, line 1326, root 2908, sha256 `11d86960efe38fae…`

```lean
theorem su2_complete_of_cold_schedule_with_furtherMixing
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T : CurvatureRenormTower4D,
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv)
          r_UV γ_lf C_v D →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign higherEquiv.toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂)
```

### `complete_of_cold_schedule_annulus_orders_and_reduced_tower`

`EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D.lean`, line 527, root 2631, sha256 `062f47635e82c129…`

```lean
theorem complete_of_cold_schedule_annulus_orders_and_reduced_tower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hred : ReducedTowerBoundsAtSchedule L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e) K
      F_faith) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)
```

### `complete_of_cold_schedule_and_annulus_orders`

`CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D.lean`, line 465, root 2374, sha256 `3bd79ccba97e95b9…`

```lean
theorem complete_of_cold_schedule_and_annulus_orders
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))
```

### `statement_of_one_torus_sequence_per_group`

`StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D.lean`, line 59, root 1606, sha256 `69baa9f492c86fe2…`

```lean
theorem statement_of_one_torus_sequence_per_group
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G],
      Nonempty (IsCompactConnectedSimpleLieGroup G) →
      ∃ (L : IsCompactConnectedSimpleLieGroup G) (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_hℓ : 0 < ℓ_conf) (M₁ : ℕ) (_ : NeZero M₁)
        (β_sc₁ : ℝ) (_hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
        (δβ_sc₁ : ℕ → ℝ) (_hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
        (β_cross : ℝ) (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        (δβ_G : ℕ → ℝ) (_hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
        (_hδG_zero : Tendsto δβ_G atTop (𝓝 0)) (Δβ_1loop : ℝ)
        (K : ℕ → ℕ) (_hK : ∀ m : ℕ, m ≤ K m)
        (d_F : ℕ) (F_faith : FaithfulGaugeCarrier G d_F),
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
        (∀ m : ℕ,
          killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
            faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) ∧
        CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) ∧
        (∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
              let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
              let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_sc L *
                canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
        MixedBoundsForCarrier (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
          Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K F_faith) :
    ClayYangMillsStatement4D
```

## The schedule

### `twoLoopSpacing`

`TwoLoopRescaledSchedule4D.lean`, line 152, root 471, sha256 `875a4239266ea3b2…`

```lean
def twoLoopSpacing (ℓ_conf : ℝ) (M₀ m : ℕ) : ℝ :=
  ℓ_conf / (dyadicConfBase M₀ m : ℝ)
```

### `dyadicConfBase`

`TwoLoopRescaledSchedule4D.lean`, line 144, root 471, sha256 `875a4239266ea3b2…`

```lean
def dyadicConfBase (M₀ m : ℕ) : ℕ :=
  2 ^ m * M₀
```

### `twoLoopTorusSide`

`TwoLoopRescaledSchedule4D.lean`, line 439, root 471, sha256 `875a4239266ea3b2…`

```lean
def twoLoopTorusSide (M₀ : ℕ) (k : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * (2 ^ k m * dyadicConfBase M₀ m)
```

### `twoLoopBetaSchedule`

`TwoLoopRescaledSchedule4D.lean`, line 249, root 471, sha256 `875a4239266ea3b2…`

```lean
def twoLoopBetaSchedule (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) : ℝ :=
  let c₁ := oneLoopBetaSlope4D G L
  β_cross + (m : ℝ) * (c₁ * Real.log 2) +
    c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m
```

### `faithfulTwoLoopBetaSchedule`

`GroundedYangMillsSimplyConnected4D.lean`, line 616, root 492, sha256 `c07a77f3653e74a6…`

```lean
def faithfulTwoLoopBetaSchedule {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) : ℝ :=
  let c₁ := faithfulOneLoopSlope F
  β_cross + (m : ℝ) * (c₁ * Real.log 2) +
    c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m
```

### `uvAnnulusRadius`

`UVCompositeOperatorLocalization4D.lean`, line 2426, root 552, sha256 `dc211f9f5ab03e27…`

```lean
def uvAnnulusRadius (δ a : ℝ) : ℕ :=
  Nat.floor (δ / (16 * a))
```

## Premise one

### `ColdSchedule`

`SignedWilsonIntervals4D.lean`, line 125, root 1501, sha256 `8956e12e6ab47098…`

```lean
def ColdSchedule (M : ℕ) (b : ℝ) (e : ℕ → ℝ) : Prop :=
  2 * faithfulOneLoopSlope F ≤ b ∧ (∀ m, -faithfulOneLoopSlope F ≤ e m) ∧
  Tendsto e atTop (𝓝 0) ∧ ∀ m, swapDefect4D G F.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F b e m) (dyadicConfBase M m) ≤ 1/80
```

## Premise two

### `CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp`

`CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean`, line 483, root 2565, sha256 `25310df4bb4a819e…`

```lean
def CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressExcessSmearedAxisSteps F_sc hℓ M₁ K β_sc)
```

### `CoverAnnulusOrdersWithLayer2AHyp`

`EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D.lean`, line 228, root 2489, sha256 `ad32f6320e5907a6…`

```lean
def CoverAnnulusOrdersWithLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (P₂ P₄ : Prop) : Prop :=
  ∃ (C_ann δ_uv : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    P₂ ∧ P₄
```

### `TwoPointStepsBeyondReach`

`CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D.lean`, line 610, root 2460, sha256 `751ed40a0be381ef…`

```lean
def TwoPointStepsBeyondReach {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
        |torusPair F ℓ_conf M₁ K β_sc (m + 1) x - torusPair F ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F ℓ_conf M₁ K β_sc m x|
```

### `StressExcessSmearedAxisSteps`

`CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean`, line 322, root 2565, sha256 `25310df4bb4a819e…`

```lean
def StressExcessSmearedAxisSteps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (e lam : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β_sc j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∃ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧ (∀ k, 0 < lam j k) ∧
      ∀ m, j ≤ m →
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) ∧
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) ∧
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
        StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (e j m) (lam j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
        StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (e j m) (lam j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1))
          (axisSym hℓ M₁ j ((t j : ℤ) - 1))
```

### `CoverAnnulusOrdersLayer2AHyp`

`AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D.lean`, line 144, root 2371, sha256 `2a50fba995c386bc…`

```lean
def CoverAnnulusOrdersLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann δ_uv : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ4 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)
```

## The three pairs

### `PairRungStepsFrequently`

`CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D.lean`, line 126, root 2574, sha256 `a781d9f0ef4dab26…`

```lean
def PairRungStepsFrequently (S : ℕ → SpacetimeN 2 → ℝ) (a : ℕ → ℝ) (side : ℕ → ℕ)
    (β : ℕ → ℝ) (cone : SiteZ4 → Prop) : Prop :=
  ∃ (t : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, 16 * t j ^ 36 ≤ side j) ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∃ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        cone (cellGap (a j) x) → |S (m + 1) x - S m x| ≤ e j m * |S m x|
```

## The signed annulus estimate and what it gives

### `boxTilt`

`SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean`, line 704, root 2314, sha256 `86459995616d9950…`

```lean
def boxTilt (c : ℝ) (p R : ℕ) : ℝ := 32 * (c⁻¹ * (R : ℝ) ^ p) / (R : ℝ) ^ 4
```

### `sourceSum`

`SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean`, line 124, root 2314, sha256 `86459995616d9950…`

```lean
def sourceSum (H : J → (Link4D N → G) → ℝ) (a : J → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ i, a i * H i U
```

### `jointExcessVar`

`SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean`, line 134, root 2314, sha256 `86459995616d9950…`

```lean
def jointExcessVar (s : G → ℝ) (β : ℝ) (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)]
    (H : J → (Link4D N → G) → ℝ) (a : J → ℝ) (r : ℝ) (W : Link4D N → G) : ℝ :=
  ∑ i, a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W -
    torusTiltVar G s β (sourceSum H a) r
```

### `JointExcessVarianceHyp`

`SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean`, line 766, root 2314, sha256 `86459995616d9950…`

```lean
def JointExcessVarianceHyp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) (r_UV γ_lf C_v D : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
    ∃ C_lf : ℝ, 0 ≤ C_lf ∧ ∀ᶠ m : ℕ in atTop,
      ∀ z : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
          (torusInfDist (twoLoopTorusSide M₁ K m) (z i) (z j) : ℝ)) →
        ∃ E : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), MeasurableSet E ∧
          (∀ W ∈ E, ∀ j < uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m), ∀ a : Fin n → ℝ,
            (∀ i, |a i| = boxTilt (c_weib (αs i)) (p_uv (αs i))
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))) →
            ∀ r ∈ Set.Icc (0 : ℝ) 1, -(n * C_v) ≤ jointExcessVar G s (β_sc m)
              (fun i ↦ ballLinkPred (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j) (z i))
              (fun i ↦ coreSum (ψ_sc (αs i) m) (coreBoxAt (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (z i))) a r W) ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (E.indicator fun W ↦
            Real.exp (∑ i, boxTilt (c_weib (αs i)) (p_uv (αs i))
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) *
              |coreOsc s (β_sc m) (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (ψ_sc (αs i) m) (coreBoxAt (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (z i)) (z i) W|)) ≤ D ^ n ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            C_lf * Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))
```

### `AnnulusBoundOfTheTowerAtScheduleHyp`

`FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean`, line 312, root 2571, sha256 `82da902582662fc6…`

```lean
def AnnulusBoundOfTheTowerAtScheduleHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) : Prop :=
    ∃ (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ),
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (αs i) m)
                    (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))
```

### `annulusBound_of_jointExcessVariance`

`FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean`, line 826, root 2571, sha256 `82da902582662fc6…`

```lean
theorem annulusBound_of_jointExcessVariance
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp F_sc.wilsonPlaq ℓ_conf M₁ K
      (twoLoopBetaSchedule G L β_cross δβ) p_uv c_weib
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv) r_UV γ_lf C_v D) :
    AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
```

### `ReducedTowerBoundsAtSchedule`

`EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D.lean`, line 199, root 2631, sha256 `062f47635e82c129…`

```lean
def ReducedTowerBoundsAtSchedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_c : ℕ} (F_sc : FaithfulGaugeCarrier G d_c)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal
```

### `reducedTowerBounds_of_furtherMixing`

`EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean`, line 856, root 2908, sha256 `11d86960efe38fae…`

```lean
theorem reducedTowerBounds_of_furtherMixing [SimplyConnectedSpace G]
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {z_tr₀ : ℝ} (hz_ne : z_tr₀ ≠ 0) (β_sc : ℕ → ℝ) (hK_top : Tendsto K atTop atTop)
    (β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |β_G m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M₁) d_F)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw F_faith.rep (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (p_uv : FullChannelIdx4D → ℕ) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (T : CurvatureRenormTower4D)
    (hT : T = withFurtherMixing
      (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) X)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv)
    (hcurv : ReflectionAtCurvatureChannelsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hrot : RotationConjunctAtRanksHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      higherRank higherEquiv)
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K T)
    (hf0 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D .pseudoscalar0mp)))
    (hf1 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D (.stress2pp 0 1))))
    (hf2 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U))
    (hlim : EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K T
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K T p_uv) :
    ReducedTowerBoundsAtSchedule L F_sc ℓ_conf M₁ β_cross δβ β_sc K F_faith
```

## The other hypotheses on the tower

### `withFurtherMixing`

`EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean`, line 184, root 2908, sha256 `11d86960efe38fae…`

```lean
def withFurtherMixing (T : CurvatureRenormTower4D)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    CurvatureRenormTower4D :=
  { T with
    curvQuadMix := fun i j k l m a b c d' ↦
      T.curvQuadMix i j k l m a b c d' + X i j k l m a b c d' }
```

### `ReflectionAtCurvatureChannelsHyp`

`EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean`, line 771, root 2908, sha256 `11d86960efe38fae…`

```lean
def ReflectionAtCurvatureChannelsHyp (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ : FullChannelIdx4D → ℝ) : Prop :=
  ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), (∃ i : Fin n, IsCurvatureChannel (αs i)) →
    ∀ F_s : OffDiagSchwartzSubmodule n,
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ (αs i))
              (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m) F_s.1)
        atTop (𝓝 0)
```

### `RotationConjunctAtRanksHyp`

`EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean`, line 160, root 2769, sha256 `9397cc50d491b122…`

```lean
def RotationConjunctAtRanksHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D) : Prop :=
      (∀ (n : ℕ) (us : Fin n → Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  (p_uv (kroneckerBasisEmbed higherEquiv.toEmbedding (us i))))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                  (kroneckerBasisEmbed higherEquiv.toEmbedding (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
              ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (kroneckerBasisEmbed higherEquiv.toEmbedding ⟨(us i).1, js i⟩)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (kroneckerBasisEmbed higherEquiv.toEmbedding ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0))
```

### `WardConjunctOfTheTowerAtScheduleHyp`

`FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean`, line 403, root 2571, sha256 `82da902582662fc6…`

```lean
def WardConjunctOfTheTowerAtScheduleHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) : Prop :=
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)) (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0))
```

### `ChargeRelationAtSignsHyp`

`EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean`, line 200, root 2769, sha256 `9397cc50d491b122…`

```lean
def ChargeRelationAtSignsHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (θ_sign : FullChannelIdx4D → ℝ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (_ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (_hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ms := mcGNSState W_sys hpos_sys
          ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
```

### `ExpansionConjunctsOfTheTowerAtScheduleLimitHyp`

`FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean`, line 658, root 2571, sha256 `82da902582662fc6…`

```lean
def ExpansionConjunctsOfTheTowerAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ∃ (r_base : ℝ) (E_ope : OPERemainderExponent4D)
      (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → FullChannelIdx4D)
      (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
      (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ)
      (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
      (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
      (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2)
              ((twoLoopTorusSide M₁ K m_idx : ℝ) * twoLoopSpacing ℓ_conf M₁ m_idx / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) (n + 2)
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                      (p_uv ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i)))
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx))
                  x : ℝ) : ℂ) -
              ((if a' = .scalar0pp ∧ b' = .scalar0pp then
                  (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
                else offScalarIdentityC a' b' z) *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) n
                    (fun j ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^ (p_uv (γs j)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (γs j) m_idx))
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (n + 1)
                    (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                        (p_uv ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                        ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i) m_idx))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)
```

## From one cold box to the gap

### `cube_rung_contraction`

`CubeMeshContraction4D.lean`, line 359, root 372, sha256 `ba3a7ae1f5ad408a…`

```lean
theorem cube_rung_contraction {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80) (k : ℕ) (M : ℕ) [NeZero M]
    (hM : M = 2 ^ k * N₀) {a : ℝ} (ha : 0 < a) (c κ : ℝ) (x : PChain →₀ ℝ) {R₁ t₁ : ℝ}
    (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (ha1 : a ≤ t₁) (hroom : 2 * R₁ + 4 * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    0 ≤ form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x x -
        (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2 ∧
    |form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (shiftLin (a * (j : ℝ)) x) -
        (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
              (aff c κ (plaqCubeCellField C.wilsonPlaq))) x x -
            (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
              (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2) +
        12 * winConst d c κ x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k)
```

### `MeshContraction`

`OffDiagGapMeshLimit4D.lean`, line 175, root 293, sha256 `4b74222be1dd6c34…`

```lean
def MeshContraction (Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (Δ δ : ℝ) : Prop :=
  ∀ (x : PChain →₀ ℝ) (n : ℕ), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
    |form (Sk k) x (shiftLin ((n : ℝ) * δ) x) - (form (Sk k) x (Finsupp.single vac 1)) ^ 2| ≤
      (form (Sk k) x x - (form (Sk k) x (Finsupp.single vac 1)) ^ 2) *
        Real.exp (-Δ * ((n : ℝ) * δ)) + e k
```

### `rescaled_cube_meshContraction_of_cold`

`RescaledScheduleGroundedBridge4D.lean`, line 237, root 461, sha256 `6ed5c49de4258744…`

```lean
theorem rescaled_cube_meshContraction_of_cold
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (Z_lat : ℕ → ℝ)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ,
      Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * |Z_lat m| ^ p) atTop (𝓝 0)) :
    MeshContraction (rescaledCubeFam C N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ) δ
```

### `offDiag_hasMassGap_of_meshContraction`

`OffDiagGapMeshLimit4D.lean`, line 191, root 293, sha256 `4b74222be1dd6c34…`

```lean
theorem offDiag_hasMassGap_of_meshContraction (hS : OffDiagOSHyp S)
    {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk k n F) atTop (𝓝 (S n F)))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (h : MeshContraction Sk Δ δ) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ
```

## Cold couplings

### `su2_coldCoupling_upto_first_rung`

`EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean`, line 1514, root 2882, sha256 `4252ad44e83bd2d5…`

```lean
theorem su2_coldCoupling_upto_first_rung {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β
```

### `wilson_box_under_the_mirrors`

`MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean`, line 922, root 2850, sha256 `9f2bcbea0b4aff91…`

```lean
theorem wilson_box_under_the_mirrors {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (hN : 0 < N) (hA : swapDefect4D G (charPlaq G R) β N < 31 / 200) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 32 / 5 * swapDefect4D G (charPlaq G R) β N ^ 2 ∧
      ∃ M : ℕ, 0 < M ∧ swapDefect4D G (charPlaq G R) β M ≤ 1 / 80
```

### `su2_second_rung_of_other_choices_mirrors`

`SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean`, line 246, root 2851, sha256 `6f7358f84d2e8f10…`

```lean
theorem su2_second_rung_of_other_choices_mirrors
    (hoth : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
        42025 / 1000000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10)))
```

### `level_cold_of_signedMoves`

`SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean`, line 183, root 2878, sha256 `da44655a8ec09306…`

```lean
theorem level_cold_of_signedMoves (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ M : ℕ, 0 < M ∧ levelDefect s β (k + 1) M ≤ 1 / 80) {ℓ : ℝ} (hℓ : ℓ < 31 / 200)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, -ℓ ≤ weightedMove s β k N) :
    ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80
```

### `coldSequence_of_threeHalvesScalingViolation`

`ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D.lean`, line 331, root 2092, sha256 `34c8a06a5f3689ad…`

```lean
theorem coldSequence_of_threeHalvesScalingViolation {x : ℝ} (hx : 0 < x) {M₀ : ℕ}
    (hM₀ : 0 < M₀) (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80)
    {Cη Cκ : ℝ} (hCη : 0 ≤ Cη) (hCκ : 0 ≤ Cκ) (hsmall : Cη / (x * Real.sqrt x) ≤ 1 / 2)
    (hstep : ∀ r j : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          Real.exp (Cκ / ((carrierTwoLoopStep F)^[j] x *
              Real.sqrt ((carrierTwoLoopStep F)^[j] x))) *
            (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
              (2 ^ j * (2 ^ r * M₀))) ^
              (1 - Cη / ((carrierTwoLoopStep F)^[j] x *
                Real.sqrt ((carrierTwoLoopStep F)^[j] x)))) :
    ∃ r : ℕ,
      ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)
          (2 ^ r * M₀) x ∧
        ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)
```

## Towards the chance of a rough place

### `chain_energy_le`

`TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D.lean`, line 2242, root 2904, sha256 `aafd098d606ee760…`

```lean
theorem chain_energy_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (A : (j : ℕ) → FramedAverage G (N j) (N (j + 1))) (hA : ∀ j, (A j).Near ρ) (T : ℕ)
    (W : (j : ℕ) → Link4D (N j) → G) :
    ∑ P : Plaquette4D (N 0), offOne ρ (plaquetteHolonomy4D (W 0) P) ^ 2 ≤
      2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) *
        (∑ p : Plaquette4D (N T), offOne ρ (plaquetteHolonomy4D (W T) p) ^ 2 +
          1 / 2 * ∑ j ∈ Finset.range T,
            ∑ ℓ, ‖ρ (W j ℓ) - (A j).mean ρ (W (j + 1)) ℓ‖ ^ 2)
```

### `exists_filling`

`AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean`, line 1789, root 2907, sha256 `de551283f4a9e446…`

```lean
theorem exists_filling [Finite ι] {η₀ : ℝ} (hη₀ : 0 ≤ η₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (b : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) (S : Finset ι) (η : ℝ), UnitField b → 0 < L →
      2 ≤ S.card → S.card ≤ 4 → 0 ≤ η → η ≤ η₀ →
      (∀ x μ ν, RimPlaq z L S x μ ν → defect b x μ ν ≤ η / L ^ 2) →
      (S.card = 2 → ∀ i ∈ S, ∀ k ∈ S, i ≠ k →
        ‖run b z k L * run b (up z k L) i L - run b z i L * run b (up z i L) k L‖ ≤ η) →
      ∃ u : (ι → ℤ) → ι → ℍ, UnitField u ∧ (∀ x μ, RimLink z L S x μ → u x μ = b x μ) ∧
        ∀ x μ ν, PlaqIn z L S x μ ν → defect u x μ ν ≤ C * (η / L ^ 2)
```

### `exists_filling_of_box`

`AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean`, line 2782, root 2911, sha256 `6bcec7dfd96eebcf…`

```lean
theorem exists_filling_of_box : ∃ C : ℝ, 0 < C ∧ ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ),
    UnitField b → ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
      (∀ x μ, ¬InnerLink (2 ^ (k + 3)) x μ → u x μ = b x μ) ∧
      boxEnergy u (2 ^ (k + 3)) ≤ boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) +
        C * min (boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k))
          ((boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k)) ^ (4 / 5 : ℝ))
```

### `exists_cut_off`

`AFieldOfSU2IsCutOffRoundABoxAtTheSizeOfItsPlaquettesThere4D.lean`, line 1158, root 2913, sha256 `ef8de14fa8ae0a0e…`

```lean
theorem exists_cut_off : ∃ C : ℝ, 0 < C ∧ ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ) (s : ℝ),
    UnitField b → 0 ≤ s →
    (∀ x μ ν, BoxPlaq (2 ^ (k + 1)) x μ ν → ¬BoxPlaq (2 ^ k) x μ ν → defect b x μ ν ≤ s) →
    ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
      (∀ x μ, BoxLink (2 ^ k) x μ → u x μ = b x μ) ∧
      (∀ x μ, ¬InnerLink (2 ^ (k + 2)) x μ → u x μ = 1) ∧
      ∀ x μ ν, ¬BoxPlaq (2 ^ k) x μ ν → defect u x μ ν ≤ C * s
```

### `chanceOn_le_of_resampled`

`AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean`, line 290, root 2912, sha256 `743cc49d7803ed98…`

```lean
theorem chanceOn_le_of_resampled {ι : Type*} (hs : Continuous s) (hW : Continuous W)
    (hW0 : ∀ U, 0 < W U) (P : Finset ι) {R E : ι → Set (Link4D Nf → G)} {F : Set (Link4D Nf → G)}
    {B : ι → Link4D Nf → Prop} [∀ p, DecidablePred (B p)] (hq0 : 0 ≤ q)
    (hBS : ∀ p ∈ P, ∀ e, B p e → S e) (hR : ∀ p ∈ P, MeasurableSet (R p))
    (hE : ∀ p ∈ P, MeasurableSet (E p)) (hF : MeasurableSet F)
    (hq : ∀ p ∈ P, ∀ U, chanceOn s a W (B p) (R p) V U ≤ q)
    (hread : ∀ p ∈ P, ∀ (u : Subtype (B p) → G) (U : Link4D Nf → G),
      patchLinks (B p) u U ∈ E p ↔ U ∈ E p)
    (hcover : ∀ p ∈ P, F ∩ R p ⊆ E p)
    (hφF : chanceOn s a W S (F ∩ cleanOn P R) V U ≤ φ)
    (hφE : ∀ p ∈ P, chanceOn s a W S (E p ∩ cleanOn P R) V U ≤ φ) :
    chanceOn s a W S F V U ≤ φ + P.card * q * (φ + P.card * q)
```

### `far_le_rough_add`

`WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D.lean`, line 1436, root 2906, sha256 `cfaa192a9dfc5db3…`

```lean
theorem far_le_rough_add (H : LiftSetting L N hN a a₀ A S k m V) (hF : ContDiff ℝ ∞ F)
    {s₀ s sV ρ b c δ₀ δ : ℝ}
    (hc : CleanBounds L F (Set.range (heldLast L N S k m V)) s₀ s c δ₀ δ) (hs : 0 ≤ s)
    (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV) (hρ : 0 < ρ) (hs₀ : sV + 4 * ρ ≤ s₀) (hb : 0 < b)
    (hsb : liftDist m * s ≤ b) :
    heldMean L N a S k m F V (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ ≤
      heldMean L N a S k m F V (cleanSet L N S k m V s)ᶜ +
        Real.exp (((chainFrozen N S k m)ᶜ.card : ℝ) * linkPrice L A ρ m + δ₀ + δ -
          192 * a₀ * s ^ 2)
```

### `healed`

`AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D.lean`, line 911, root 2920, sha256 `25c8c0cbfe361ebb…`

```lean
theorem healed (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hAv : ∀ j, (Av j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ}
    {s q w₀ A β n₀ n₁ k₁ m : ℕ} {r r' rc ε : ℝ} (hs : 2 * w₀ + 18 ≤ s)
    (hq : 2 * (s + w₀ + 10) ≤ q) (hβ : s + w₀ + 10 ≤ β) (hA : β + (s + w₀ + 10) + q ≤ 2 * A)
    (hn₁ : s + w₀ + 10 ≤ 2 ^ n₁) (hk₁ : k₁ ≠ 0) (hm : n₀ + n₁ + k₁ ≤ m)
    (hnum : HealingNumbers ‖(1 : M)‖ s w₀ k₁ r r' rc ε)
    (hR : ∀ j, j ≠ 0 → j ≤ m → RepairRule ρ s q r r' rc (W j) (X j))
    (hno : NoiseWhereClean Av ρ W X n c A β w₀ m r
      (NoiseNeeded ρ X c A β n₀ m (s + w₀ + 9) (n₁ + k₁) rc))
    (hn : ∑ j ∈ Finset.range m, ∑ e : Link4D (N j), n j e ^ 2 ≤ ε)
    (hE : ∑ z ∈ offBall c A β (2 ^ n₀) m, cellEnergyAt ρ (W m) z ≤ ε) {P : Site4D (N 0)}
    (hP : siteInfDist P (c 0) + β ≤ A) (μ ν : Fin 4) : cell ρ (W 0) P μ ν ≤ r / 2
```

### `CanSave`

`AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean`, line 781, root 2926, sha256 `66657723d45167d1…`

```lean
def CanSave (s : G → ℝ) (E : Set G) (δ : ℝ) (R : ℕ) : Prop :=
  ∀ (b : (Fin 4 → ℤ) → Fin 4 → G) (pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
    fieldPlaq b 0 pl.1.1 pl.1.2 ∈ E → ∃ R' ≤ R, ∃ u : (Fin 4 → ℤ) → Fin 4 → G,
      (∀ y μ, ¬ InnerOf R' y μ → u y μ = b y μ) ∧ boxSum s b R' + δ ≤ boxSum s u R'
```

### `exists_chance_le_of_canSave`

`AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean`, line 809, root 2926, sha256 `66657723d45167d1…`

```lean
theorem exists_chance_le_of_canSave {s : G → ℝ} (hs : Continuous s) {E : Set G}
    (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hsave : CanSave s E δ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T] (h : (Link4D Nf → G) → ℝ)
      (β b : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → Continuous h → (∀ U', 0 < h U') →
      0 ≤ β → (∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ BallLink p.1 R e → U₁ e = U₂ e) →
        h U₁ ≤ Real.exp b * h U₂) →
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D s β U' * h U') T
        (fun U' ↦ E.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) Vc U ≤
          C * Real.exp (b - β * (δ / 2))
```

### `su2_rough_chance_le`

`ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean`, line 419, root 2927, sha256 `0e5a3527b3011180…`

```lean
theorem su2_rough_chance_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T]
      (h : (Link4D Nf → SU2Group) → ℝ) (β b : ℝ) (Vc : Link4D Nc → SU2Group)
      (U : Link4D Nf → SU2Group),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → Continuous h → (∀ U', 0 < h U') →
      0 ≤ β → (∀ U₁ U₂ : Link4D Nf → SU2Group, (∀ e, ¬ BallLink p.1 R e → U₁ e = U₂ e) →
        h U₁ ≤ Real.exp b * h U₂) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U' * h U') T
        (fun U' ↦ {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g}.indicator
          (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) Vc U ≤
          C * Real.exp (b - β * (δ / 4))
```
