# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-ac69297a3dddd0d64`  
Public research responses: 1  
First retained response: 2026-11-22T06:32:21.268Z  
Last retained response: 2026-11-22T06:32:21.268Z

---

## Response 1 · 2026-11-22T06:32:21.268Z

Original response SHA-256: `92dd7844e25103f2e2fefce41854ff23c5346b270e6ac6ca768c748f3b17d655`

All 19 statements were read in full, from each declaration line to its `:= by` or `:=`. Nothing was edited and nothing was run. Every line number refers to `C:\Users\Edwin Boston\OneDrive\Desktop\III\STDLIB\build\aperanton\exothen2\snapshot_2026-11-21_2046\Aperanton\MultiChannelContinuumDischarges4D.lean`.

**Shorthand used below:**
- **W** = `boundaryDistOfTubeMixed tubeFn_mixed <holo> <poly>`, written with the holo/poly names the declaration itself uses.
- **ch** = `mcGNSChannelState W hpos_W` and **Ω_f** = `mcGNSVacuum W hpos_W`.
- **core₀** = `groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap`.
- **b₀** = `oneLoopBetaSlope4D G L`.
- **"compactly supported f"** = `∃ R > 0, f` with `f v ≠ 0 → euclidNormSq4 v ≤ R^2`.
- **"type/instance (standard)"** = `{G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]`.

The contents of `OffDiagLimitLaws`, `EuclideanFields`, `MultiChannelCurvatureFieldSystem4D`, `GroundedYangMills4DCore`, `CurvatureRenormTower4D` and `FaithfulGaugeCarrier` are defined outside this file. The file itself shows only two facts about them:
- **Line 2132:** `MCOffDiagOSHyp` has five fields, filled as `⟨hθ_sq, hZero, hShift, hShell, reflection positivity⟩`.
- **Lines 5112–5115:** `hEuclid.2.2.2.2.2.2.2` is used as `hPos_variance`, and `hUrsell4_ne_zero := hUrs`.

**Rule for the "Open-statement" line.** It lists every hypothesis about `S`, `S_mix`, the lattice correlators, `tubeFn_mixed`, W, the `mcGNS*` states, or `jw1.*` / `jw2.*`. It leaves out data, schedule, lattice-structural and renormalization-tower binders.

---

## canonicalCenteredRenormTower4D (def, line 113)
**Conclusion:** `CurvatureRenormTower4D`, built as follows:
- `r_mix := fixedChannelRadius`
- `polyMix` / `c_poly := plaqCenteredMix` / `plaqCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w`
- `loopPolyMix` / `c_loopPoly := loopCenteredMix` / `loopCenteredConst … C.rep p`
- `auxLoopMix` / `c_auxLoop` are the same with `R_aux`
- every `Z_*`, `curvQuadMix` and `c_curvQuad_*` is passed through unchanged

**Hypotheses:**
- type/instance: `(G : Type*)` is explicit, then the standard instances, `{d d_aux : ℕ}`
- `C : CompactNonAbelianGaugeCarrier G d` — data
- `R_aux : ContUnitaryRep G d_aux` — data
- `N_lat : ℕ → ℕ` — data
- `hN_pos : ∀ m, 0 < N_lat m` — schedule-property
- `β_lat : ℕ → ℝ` — data (no hypothesis on it)
- `Z_0mp` — data; `hZ_0mp_pos : ∀ m, 0 < Z_0mp m` — renormalization-tower
- `Z_2pp_diag` — data; `hZ_2pp_diag_pos` — renormalization-tower
- `Z_2pp_off` — data; `hZ_2pp_off_pos` — renormalization-tower
- `Z_trace_mix c_trace_sub : ℕ → ℝ` — data (no hypotheses)
- `Z_curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ` — data; `hZ_curvQuad_pos` — renormalization-tower
- `curvQuadMix` — data
- `c_curvQuad_trace c_curvQuad_sub` — data
- `Z_poly` — data; `hZ_poly_pos` — renormalization-tower
- `Z_loopPoly` — data; `hZ_loopPoly_pos` — renormalization-tower
- `Z_auxLoop` — data; `hZ_auxLoop_pos` — renormalization-tower

**Open-statement hypotheses:** none.

## reconstruct_jw1_and_cp10_with_wickPhase (def, line 666)
**Conclusion (933–937):** `let core := core₀; Σ' jw1 : MultiChannelCurvatureFieldSystem4D G L core, ForwardTubeHolomorphyClause4D G L core jw1`. Here W uses `hTube_mixed_holo_on hTube_mixed_poly`.

**Hypotheses:**
- type/instance (standard)
- `L : IsCompactConnectedSimpleLieGroup G` — data
- `N_lat` — data
- `hN_pos : ∀ m, 0 < N_lat m` — schedule-property
- `a_lat` — data
- `ha_pos` — schedule-property
- `ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0)` — schedule-property
- `hIR_tendsto_atTop : Tendsto (N_lat m * a_lat m) atTop atTop` — schedule-property
- `β_lat` — data
- `hβ_pos` — schedule-property
- `hβ_tendsto_atTop : Tendsto β_lat atTop atTop` — schedule-property
- `φ_lat : ∀ m, Site4D (cube4 (N_lat m)) → (Link4D … → G) → ℝ` — data
- `hφ_gauge_inv` — lattice-structural (gauge invariance)
- `hφ_shift_cov : φ_lat m (x+v) (shiftConfig v U) = φ_lat m x U` — lattice-structural
- `r_loc` — data
- `hr_loc_tendsto_zero : Tendsto (r_loc m * a_lat m) atTop (𝓝 0)` — schedule-property
- `hφ_local` (depends only on links within `SiteNear4D … (r_loc m)`) — lattice-structural
- `hφ_cont : Continuous (φ_lat m x)` — lattice-structural
- `S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` — data
- `hLattice_origin : Tendsto (latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1) atTop (𝓝 (S n F))` — limit-existence
- `{C₀}`, `hC₀ : 1 ≤ C₀` — other: constant
- `hlaws : OffDiagLimitLaws C₀ S` — OS-law
- `ho4 : S n (offDiagO4N n Q F) = S n F` for every `Q` in `O(4)` — rotation/symmetry
- `hreal : (∀ x, (F.1 x).im = 0) → (S n F).im = 0` — other: reality
- `{C_OS} {q_OS}`, `hEuclid : EuclideanFields S C_OS q_OS` — euclidean-variance
- `{Δ}`, `hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ` — mass-gap
- `{d_aux}`, `R_aux` — data
- `renorm : CurvatureRenormTower4D` — data (no hypotheses on it here)
- `wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ` — data
- `hWickPhase_inr_norm : ‖wickPhase_inr s‖ = 1` — other: unit-modulus phases
- `S_mix` — data
- `hLat_mix : Tendsto (latticeMixedSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ latticeChannelObs4D L.carrier R_aux N_lat φ_lat renorm (αs i) m) F.1) atTop (𝓝 (S_mix n αs F))` — limit-existence
- `M_shell` — data
- `hM_shell` — off-diagonal-bound. Its content: for `δ > 0`, eventually in m, every `y ∈ offDiagShell4D n δ` with `y ∈ ballN n (N_lat m * a_lat m / 4)` satisfies `|latticeMixedSiteCorr … y| ≤ M_shell n αs δ`.
- `tubeFn_mixed` — data
- `hTube_mixed_holo_on : DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m)` — tube-holomorphy
- `hTube_mixed_poly : HasBoundedImTubePolyBound m (tubeFn_mixed m αs)` — tube-holomorphy
- `hTube_scalar_eq : tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) = core₀.tubeFn m` — tube-holomorphy (bridge identity)
- `hTube_mixed_schwinger_bridge` — tube-holomorphy (Wick bridge). Its content: when the support is time-ordered, `(∏ fullWickPhase4D wickPhase_inr (αs i)) * S_mix (m+1) αs F = ∫ F.1 x * tubeFn_mixed m αs (wickDiff m x)`.
- `hLocality_mixed` (swapping a spacelike-separated adjacent pair leaves `W n` unchanged) — other: Wightman locality of W
- `hPseudo_so4` (the pseudoscalar tube function is SO(4)-invariant on time-ordered Wick points) — tube-holomorphy
- `hStress_so4` (the stress2pp tube function transforms by `wickConjMat2 (embedSO4Real R)`) — tube-holomorphy
- `hCurv_so4` (the curvQuad tube function transforms by `wickConjMat4 (embedSO4Real R)`) — tube-holomorphy
- `hpos_W : MCBorchersPosDef W` — wightman-positivity
- `L_alg : ProperOrthochronousLorentz4 → (MCBorchersAlg FullChannelIdx4D →ₗ[ℂ] …)` — data
- `hL_one` — other: action law of `L_alg`
- `hL_mul` — other: action law of `L_alg`
- `hL_vac` — other: action law of `L_alg`
- `hL_shift` — other: action law of `L_alg`
- `hL_form : mcBorchersForm W (L_alg Λ φ) (L_alg Λ ψ) = mcBorchersForm W φ ψ` — rotation/symmetry (Lorentz invariance of W's form)
- `hL_scalar` (`L_alg` acts on scalar0pp components by `schwartzLorentzN n Λ⁻¹`) — other
- `{Δ_full}`, `hΔ_full_pos : 0 < Δ_full` — other
- `hΔ_full_le : Δ_full ≤ Δ` — other
- `{θ_sign}`, `hmc_os : MCOffDiagOSHyp S_mix θ_sign` — OS-law
- `hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full` — mass-gap
- `J_os : mcSeparableHilbert W hpos_W →ₗᵢ[ℂ] OSHilbertC (mcOSData hmc_os)` — data
- `hJ_vac : J_os (mcGNSVacuum W hpos_W) = osVacuumC (mcOSData hmc_os)` — other: identifies the Wightman (GNS) Hilbert space with the OS Hilbert space
- `hJ_time : J_os (mcGNSPoincare … ⟨![t,0,0,0],1⟩ v) = osRealTime (mcOSData hmc_os) (-t) (J_os v)` — other: same identification
- `hCurvQuad_antisymm_left : ch (curvQuad j i k l) = -ch (curvQuad i j k l)` — other: algebraic symmetry of GNS channel states
- `hCurvQuad_antisymm_right` — other: algebraic symmetry of GNS channel states
- `hCurvQuad_pair_symm` — other: algebraic symmetry of GNS channel states
- `hExcited_curvQuad_weyl` — other: excitation/independence of GNS states. Its content: there are indices i j k l and a compactly supported f such that `ch (curvQuad i j k l) f` is orthogonal to Ω_f and is not in the span of `ch scalar0pp f`, `ch pseudoscalar0mp f` and `ch (stress2pp μ ν) f`.
- `hParity_orthog : ⟪ch scalar0pp f, ch pseudoscalar0mp g⟫ = 0` — other
- `hExcited_scalar0pp` (a compactly supported f with `⟪Ω_f, ch scalar0pp f⟫ = 0 ∧ ch scalar0pp f ≠ 0`) — other: excitation
- `hExcited_pseudoscalar0mp` — other: excitation
- `hExcited_stress01` (the stress2pp 0 1 channel) — other: excitation
- `hPoly_excited` (the same for `ch (embedPoly4D w)` for every proper w) — other
- `q_norm : ℕ` — data
- `hLoopPoly_norm_upper` (seminorm-sup ≤ 1 implies `‖ch(loop p) f − ⟪Ω_f,·⟫Ω_f‖ ≤ 1`) — other: norm bound on GNS states
- `hLoopPoly_norm_lower` (there is an f with seminorm ≤ 1, orthogonal to the vacuum, and `‖ch(loop p) f‖ ≥ 1/2`) — other
- `hDim_filtration_unbounded` (for every D: D proper words and D nontrivial loops with `fullChanDim ≥ D`, whose channel maps and states are linearly independent) — other

**Open-statement hypotheses:** hLattice_origin, hlaws, ho4, hreal, hEuclid, hgap, hLat_mix, hM_shell, hTube_mixed_holo_on, hTube_mixed_poly, hTube_scalar_eq, hTube_mixed_schwinger_bridge, hLocality_mixed, hPseudo_so4, hStress_so4, hCurv_so4, hpos_W, hL_form, hmc_os, hgap_mc, hJ_vac, hJ_time, hCurvQuad_antisymm_left, hCurvQuad_antisymm_right, hCurvQuad_pair_symm, hExcited_curvQuad_weyl, hParity_orthog, hExcited_scalar0pp, hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, hLoopPoly_norm_upper, hLoopPoly_norm_lower, hDim_filtration_unbounded.

## reconstruct_jw1_and_cp10_from_euclidean (def, line 1121)
**Conclusion (1386–1390):** identical to the declaration above. The body is a single call to it with `wickPhase_inr := fun _ ↦ 1`.

**Hypotheses** (types are identical to the declaration above unless noted):
- type/instance (standard)
- `L` — data
- `N_lat` — data; `hN_pos` — schedule-property
- `a_lat` — data; `ha_pos` — schedule-property
- `ha_tendsto_zero` — schedule-property
- `hIR_tendsto_atTop` — schedule-property
- `β_lat` — data; `hβ_pos` — schedule-property
- `hβ_tendsto_atTop` — schedule-property
- `φ_lat` — data
- `hφ_gauge_inv` — lattice-structural
- `hφ_shift_cov` — lattice-structural
- `r_loc` — data; `hr_loc_tendsto_zero` — schedule-property
- `hφ_local` — lattice-structural
- `hφ_cont` — lattice-structural
- `S` — data; `hLattice_origin` — limit-existence
- `{C₀}`, `hC₀` — other
- `hlaws` — OS-law
- `ho4` — rotation/symmetry
- `hreal` — other
- `{C_OS} {q_OS}`, `hEuclid` — euclidean-variance
- `{Δ}`, `hgap` — mass-gap
- `{d_aux}`, `R_aux` — data
- `renorm` — data
- `S_mix` — data; `hLat_mix` — limit-existence
- `M_shell` — data; `hM_shell` — off-diagonal-bound
- `tubeFn_mixed` — data
- `hTube_mixed_holo_on` — tube-holomorphy
- `hTube_mixed_poly` — tube-holomorphy
- `hTube_scalar_eq` (right-hand side `core₀.tubeFn m`) — tube-holomorphy
- `hTube_mixed_schwinger_bridge` — tube-holomorphy. The only change in type: the phase is `fullWickPhase4D (fun _ ↦ 1)`.
- `hLocality_mixed` — other: Wightman locality
- `hPseudo_so4` — tube-holomorphy
- `hStress_so4` — tube-holomorphy
- `hCurv_so4` — tube-holomorphy
- `hpos_W` — wightman-positivity
- `L_alg` — data
- `hL_one` — other; `hL_mul` — other; `hL_vac` — other; `hL_shift` — other
- `hL_form` — rotation/symmetry
- `hL_scalar` — other
- `{Δ_full}`, `hΔ_full_pos` — other; `hΔ_full_le` — other
- `{θ_sign}`, `hmc_os` — OS-law
- `hgap_mc` — mass-gap
- `J_os` — data
- `hJ_vac` — other: OS–Wightman identification
- `hJ_time` — other: OS–Wightman identification
- `hCurvQuad_antisymm_left` — other
- `hCurvQuad_antisymm_right` — other
- `hCurvQuad_pair_symm` — other
- `hExcited_curvQuad_weyl` — other
- `hParity_orthog` — other
- `hExcited_scalar0pp` — other
- `hExcited_pseudoscalar0mp` — other
- `hExcited_stress01` — other
- `hPoly_excited` — other
- `q_norm` — data
- `hLoopPoly_norm_upper` — other
- `hLoopPoly_norm_lower` — other
- `hDim_filtration_unbounded` — other

The binders `wickPhase_inr` and `hWickPhase_inr_norm` are absent.

**Open-statement hypotheses:** the same 34 as the declaration above.

## reconstruct_jw2_from_twoLoop_and_radial (def, line 1408)
**Conclusion:** `ShortDistanceAsymptoticFreedomClause4D G L core₀`.

**Hypotheses:**
- type/instance (standard)
- `L` through `hgap` exactly as in `reconstruct_jw1_and_cp10_with_wickPhase`, one line each:
  - `L` — data
  - `N_lat` — data; `hN_pos` — schedule-property
  - `a_lat` — data; `ha_pos`, `ha_tendsto_zero`, `hIR_tendsto_atTop` — schedule-property
  - `β_lat` — data; `hβ_pos`, `hβ_tendsto_atTop` — schedule-property
  - `φ_lat` — data
  - `hφ_gauge_inv`, `hφ_shift_cov` — lattice-structural
  - `r_loc` — data; `hr_loc_tendsto_zero` — schedule-property
  - `hφ_local`, `hφ_cont` — lattice-structural
  - `S` — data; `hLattice_origin` — limit-existence
  - `{C₀}`, `hC₀` — other
  - `hlaws` — OS-law
  - `ho4` — rotation/symmetry
  - `hreal` — other
  - `{C_OS} {q_OS}`, `hEuclid` — euclidean-variance
  - `{Δ}`, `hgap` — mass-gap
- `hSchw1_zero : S 1 f₁ = 0 * ∫ f₁.1` — euclidean-variance (the one-point function vanishes)
- `{Λ_YM c_AF}`, `hΛ_pos : 0 < Λ_YM` — other
- `hc_AF_pos : 0 < c_AF` — other
- `hTwoLoop : Tendsto (β_lat m − b₀ log(1/(Λ_YM a_lat m)) − b₀ (Hyperbaino.ymBeta1 (dualCoxeter) / (2 ymBeta0(dualCoxeter)²)) log log(1/(Λ_YM a_lat m))) atTop (𝓝 0)` — schedule-property
- `hAF_lim : Tendsto (r^8 (log(1/r))^2 * twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r) (nhdsWithin 0 (Ioi 0)) (𝓝 c_AF)` — two-point-model (an asymptotic-freedom assumption on the continuum two-point function)

**Open-statement hypotheses:** hLattice_origin, hlaws, ho4, hreal, hEuclid, hgap, hSchw1_zero, hAF_lim.

## reconstruct_jw3_from_ward_and_plateau (def, line 1483)
**Conclusion:** `ConservedContinuumStressTensorClause4D G L core jw1`.

**Hypotheses:**
- type/instance (standard)
- `{L : IsCompactConnectedSimpleLieGroup G}` — data
- `{core : GroundedYangMills4DCore G L}` — data
- `jw1 : MultiChannelCurvatureFieldSystem4D G L core` — data
- `hW_symm : jw1.wightman_mixed n (update ξ i₀ (stress2pp a b)) = jw1.wightman_mixed n (update ξ i₀ (stress2pp b a))` — other: stress symmetry of jw1's Wightman distributions
- `hW_div : ∑ μ, η_μ * jw1.wightman_mixed (r+(s+1)) (…, stress2pp μ ν, βs) (schwartzStarRevProd … (schwartzCons (∂_μ f) G_fn)) = 0` — Glaser/UV input (Ward identity)
- `{c_trace_anom}`, `hc_trace_anom_ne_zero : c_trace_anom ≠ 0` — other
- `hQuantum_trace_anomaly : ∑ μ, η_μ • jw1.channelState (stress2pp μ μ) f = c_trace_anom • jw1.channelState scalar0pp f` — other: trace-anomaly identity on jw1's states
- `hStress00_nonzero : ∃ f, jw1.channelState (stress2pp 0 0) f ≠ 0` — other
- `hWeak_plateau : Tendsto (R_idx ↦ ⟪φ, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx) ⟨jw1.mixedState r αs F, _⟩⟫) atTop (𝓝 ⟪φ, P_borchers jw1 ν ⟨…⟩⟫)` — Glaser/UV input (plateau)

**Open-statement hypotheses:** hW_symm, hW_div, hQuantum_trace_anomaly, hStress00_nonzero, hWeak_plateau.

## reconstruct_jw4_from_wilson_ope (def, line 1526)
**Conclusion:** `ShortDistanceWilsonOPEClause4D G L base jw1 jw2`.

**Hypotheses:**
- type/instance (standard)
- `{L}` — data
- `{base : GroundedYangMills4D G L}` — data
- `{jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}` — data
- `{jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}` — data
- `r_base` — data
- `hr_base_pos : 0 < r_base` — other
- `opeBasis : … → (K : ℕ) → Fin K → jw1.ChannelIdx` — data
- `offScalarIdentityC` — data
- `wilsonC` — data
- `logPower` — data
- `ampBound` — data
- `hWilsonC_power_log_bound` — Glaser/UV input. Its content: for `0 < |z| ≤ r_base`, `‖wilsonC a b K k z‖ ≤ ampBound·|z|^(chanDim(opeBasis) − chanDim a − chanDim b)·(1+|log|z||)^logPower`.
- `remConst` — data
- `hOPE_remainder` — Glaser/UV input (Wilson OPE remainder). Its content:
  - It applies under support and separation conditions on `f_left`, `f_right` and `g`, with `ρ ≤ |z|^(⌈max 0 (K−5)⌉+9)`.
  - It bounds `‖jw1.schwinger_mixed (n+2) (a,b,γs) F_ab − (cid z ∫f_left ∫f_right · jw1.schwinger_mixed n γs F_spec + ∑ k, wilsonC … ∫f_right · jw1.schwinger_mixed (n+1) (opeBasis…,γs) F_center)‖` by `remConst … · (∫‖f_left‖)(∫‖f_right‖)·|z|^(K−5)`.
  - `cid` is `jw2.twoPointRadial (|w|)` for (scalar0pp, scalar0pp), and `offScalarIdentityC a b` otherwise.

**Open-statement hypotheses:** hOPE_remainder. `hWilsonC_power_log_bound` constrains only the supplied coefficient data (`wilsonC`, `ampBound`, `logPower`), measured in `jw1.chanDim`.

## exists_cantor_mixed_limit_along_twoLoop_subseq (theorem, line 1669)
**Conclusion:** `let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross; 0 < Λ_YM ∧ ∃ μ, StrictMono μ ∧ …`. The sequences are taken along `ν' = ν ∘ μ`:
- `N'` = `twoLoopTorusSide`
- `a'` = `twoLoopSpacing`
- `β'` = `twoLoopBetaSchedule`
- `φ'` = `rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) …)`
- `renorm' = subseqRenormTower4D renorm μ`

It then asserts:
- `StrictMono ν'`
- `N' > 0` and `Even N'`
- `a' > 0`, `a' → 0` and `N'a' → ∞`
- `β' > 0` and `β' → ∞`
- φ′ is gauge-invariant, shift-covariant, local at radius 1 with `1·a' → 0`, and continuous
- the two-loop asymptotics with `Λ_YM` hold, and `β'/log(1/a') → b₀`
- the scalar lattice Schwinger functions converge to `S`
- `∃ S_mix` such that:
  - the mixed lattice Schwinger functions (with `renorm'`) converge to `S_mix`
  - `S_mix n (scalar0pp…) = S n`
  - `S_mix` is shift-invariant
  - `S_mix 0 αs F = F.1 0`
  - `‖S_mix n αs F‖ ≤ max 0 (M_shell n αs δ) * ∫‖F.1‖` for F supported in `offDiagShell4D n δ`

**Hypotheses:**
- type/instance (standard)
- `L` — data
- `{d_aux}`, `R_aux` — data
- `{ℓ_conf}`, `hℓ : 0 < ℓ_conf` — schedule-property
- `{M₀ : ℕ} [NeZero M₀]` — schedule-property
- `{β_cross}`, `hβc : 2 * b₀ ≤ β_cross` — schedule-property
- `{δβ}`, `hδ_lo : ∀ m, −b₀ ≤ δβ m` — schedule-property
- `hδ_zero : Tendsto δβ atTop (𝓝 0)` — schedule-property
- `K : ℕ → ℕ` — data; `hK_top : Tendsto K atTop atTop` — schedule-property
- `{ν}`, `hν : StrictMono ν` — schedule-property
- `S` — data
- `hconv_G : Tendsto (k ↦ latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule … (ν k)) (cube4 (twoLoopTorusSide M₀ K (ν k))) (twoLoopSpacing ℓ_conf M₀ (ν k)) (rescaledCubeField …) n F_s.1) atTop (𝓝 (S n F_s))` — limit-existence
- `renorm` — data
- `M_shell` — data
- `hM_shell` — off-diagonal-bound. Its content: eventually in k, `|latticeMixedSiteCorr … (two-loop schedule along ν, rescaledCubeField, renorm) y| ≤ M_shell n αs δ` on `offDiagShell4D n δ ∩ ballN n (N·a/4)`.

**Open-statement hypotheses:** hconv_G, hM_shell. `S_mix` appears in the conclusion; it is not a hypothesis here.

## mcOffDiagOSHyp_of_lattice_cellRefl0 (theorem, line 2095)
**Conclusion:** `MCOffDiagOSHyp S_mix θ_sign`. The proof is `refine ⟨hθ_sq, hZero, hShift, hShell, ?_⟩`, so four fields come from inputs and reflection positivity is proved.

**Hypotheses:**
- type/instance (standard)
- `{ι : Type*}` — data
- `N_lat` — data
- `[∀ m, NeZero (N_lat m)]` — schedule-property
- `hN_even : ∀ m, Even (N_lat m)` — schedule-property
- `a_lat β_lat` — data (no hypothesis on `β_lat`)
- `ha_pos` — schedule-property
- `ha_zero` — schedule-property
- `hIR` — schedule-property
- `{s : G → ℝ}` — data
- `hs : Continuous s` — lattice-structural
- `hs_conj : s (g u g⁻¹) = s u` — lattice-structural
- `hs_inv : s u⁻¹ = s u` — lattice-structural
- `φ_m : ι → ∀ m, Site4D … → … → ℝ` — data
- `r_chan : ι → ℕ → ℕ` — data
- `hr_zero : Tendsto (r_chan α m * a_lat m) atTop (𝓝 0)` — schedule-property
- `hloc` — lattice-structural
- `hcont` — lattice-structural
- `θ_sign : ι → ℝ` — data
- `hθ_sq : θ_sign α * θ_sign α = 1` — other: signs are ±1
- `hcell : φ_m α m (cellRefl0 x) U = θ_sign α * φ_m α m x (reflLinkConfig0 U)` — lattice-structural (time-reflection covariance)
- `S_mix` — data
- `hLat_mix : Tendsto (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_m (αs i) m) F.1) atTop (𝓝 (S_mix n αs F))` — limit-existence
- `hZero : S_mix 0 αs F = F.1 0` — OS-law
- `hShift : S_mix n αs (offDiagShiftN n a F) = S_mix n αs F` — OS-law
- `hShell` (for each `δ > 0` there is `B ≥ 0` with `‖S_mix n αs F‖ ≤ B ∫‖F.1‖` for F supported in `offDiagShell4D n δ`) — off-diagonal-bound (also an OS-law field)

**Open-statement hypotheses:** hLat_mix, hZero, hShift, hShell.

## loopPoly_schwartz_ball_rescaling (theorem, line 2333)
**Conclusion:** `∃ α_loop : ClosedLoopPoly4D → ℝ` with:
- `0 < α_loop p` for every p
- for nontrivial p, seminorm-sup f ≤ 1 implies `‖(α_loop p • ch_loop p) f − ⟪Ω,·⟫Ω‖ ≤ 1`
- for nontrivial p, there is a compactly supported f with seminorm ≤ 1, `⟪Ω, (α • ch_loop p) f⟫ = 0` and `1/2 ≤ ‖(α • ch_loop p) f‖`

**Hypotheses:**
- type/instance: `{G} [Group G] [TopologicalSpace G]`, `{d}`, `{H} [NormedAddCommGroup H] [InnerProductSpace ℂ H]`
- `R_rep : ContUnitaryRep G d` — data
- `Ω : H` — data
- `hΩ : ‖Ω‖ = 1` — other
- `q_norm` — data
- `ch_loop : ClosedLoopPoly4D → (SchwartzMap Spacetime4 ℂ →L[ℂ] H)` — data
- `h_orth : ∀ p f, ⟪Ω, ch_loop p f⟫ = 0` (for all p, not only nontrivial ones) — other: vacuum orthogonality
- `h_bound` (for nontrivial p, `∃ C_up > 0` with `‖ch_loop p f‖ ≤ C_up · seminorm-sup f`) — other: seminorm continuity
- `h_excited` (for nontrivial p, a compactly supported f₀ with `ch_loop p f₀ ≠ 0`) — other: non-triviality

**Open-statement hypotheses:** none as written. `H`, `Ω` and `ch_loop` are arbitrary, and no lattice, limit or tube object appears.

## curvQuad_channelState_symmetries_of_renorm (theorem, line 2697)
**Conclusion:** `let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W` and:
- `ch (curvQuad j i k l) = −ch (curvQuad i j k l)`
- `ch (curvQuad i j l k) = −ch (curvQuad i j k l)`
- `ch (curvQuad k l i j) = ch (curvQuad i j k l)`

**Hypotheses:**
- type/instance (standard)
- `{d d_aux}`, `C : CompactNonAbelianGaugeCarrier G d` — data
- `R_aux` — data
- `N_lat` — data
- `[∀ m, NeZero (N_lat m)]` — schedule-property
- `a_lat β_lat` — data (no hypotheses)
- `φ_0pp` — data (no hypotheses)
- `P : CurvatureRenormTower4D` — data
- `hZ_symm` (`P.Z_curvQuad` is symmetric under i↔j, k↔l and (ij)↔(kl)) — renormalization-tower
- `hMix_zero : P.curvQuadMix … = 0` — renormalization-tower
- `hTr_zero : P.c_curvQuad_trace … = 0` — renormalization-tower
- `hSub_zero : P.c_curvQuad_sub … = 0` — renormalization-tower
- `wickPhase_inr` — data
- `hWickPhase_inr_norm` — other
- `S_mix` — data
- `hLat_mix : Tendsto (latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1) atTop (𝓝 (S_mix n αs F))` — limit-existence
- `tubeFn_mixed` — data
- `hHolo` — tube-holomorphy
- `hPoly` — tube-holomorphy
- `hBridge` (Wick bridge with `wickPhase_inr`) — tube-holomorphy
- `hpos_W : MCBorchersPosDef (W)` — wightman-positivity

**Open-statement hypotheses:** hLat_mix, hHolo, hPoly, hBridge, hpos_W.

## wightman_stress_symm_of_lattice_origin (theorem, line 2888)
**Conclusion:** `boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n (update ξ i₀ (stress2pp μ ν)) = boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n (update ξ i₀ (stress2pp ν μ))`.

**Hypotheses:**
- type/instance (standard)
- `{d d_aux}`, `C` — data
- `R_aux` — data
- `N_lat` — data
- `[∀ m, NeZero (N_lat m)]` — schedule-property
- `a_lat β_lat` — data (no hypotheses)
- `φ_0pp` — data (no hypotheses)
- `P` — data (no hypotheses)
- `wickPhase_inr` — data (no norm hypothesis)
- `S_mix` — data
- `hLat_mix` (same form as in `curvQuad_channelState_symmetries_of_renorm`) — limit-existence
- `tubeFn_mixed` — data
- `hHolo` — tube-holomorphy
- `hPoly` — tube-holomorphy
- `hBridge` — tube-holomorphy
- `n ξ i₀ μ ν` — data (the statement's universally quantified slots)

There is no `hpos_W` in this statement.

**Open-statement hypotheses:** hLat_mix, hHolo, hPoly, hBridge.

## quantum_trace_anomaly_of_renorm (theorem, line 3163)
**Conclusion:** `let ch := …; -z_tr ≠ 0 ∧ ∀ f, ∑ μ, (minkowskiMetricSign μ) • ch (stress2pp μ μ) f = ((-z_tr : ℝ) : ℂ) • ch scalar0pp f`.

**Hypotheses:**
- type/instance (standard)
- `{d d_aux}`, `C` — data
- `R_aux` — data
- `N_lat` — data
- `[∀ m, NeZero (N_lat m)]` — schedule-property
- `a_lat β_lat` — data (no hypotheses)
- `φ_0pp` — data
- `hφ_0pp_cont : Continuous (φ_0pp m x)` — lattice-structural
- `P` — data
- `hc_sub_zero : ∀ m, P.c_trace_sub m = 0` — renormalization-tower
- `{z_tr}`, `hz_tr_ne : z_tr ≠ 0` — renormalization-tower
- `hZ_tr_lim : Tendsto P.Z_trace_mix atTop (𝓝 z_tr)` — renormalization-tower
- `wickPhase_inr` — data (no norm hypothesis)
- `S_mix` — data
- `hLat_mix` — limit-existence
- `tubeFn_mixed` — data
- `hHolo` — tube-holomorphy
- `hPoly` — tube-holomorphy
- `hBridge` — tube-holomorphy
- `hpos_W` — wightman-positivity

**Open-statement hypotheses:** hLat_mix, hHolo, hPoly, hBridge, hpos_W.

## stress00_nonzero_of_trace_anomaly (theorem, line 3438)
**Conclusion:** `∃ f, jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0`.

**Hypotheses:**
- type/instance (standard)
- `{L}` — data
- `{core : GroundedYangMills4DCore G L}` — data
- `jw1 : MultiChannelCurvatureFieldSystem4D G L core` — data. The docstring says the argument uses jw1's own fields `hWightman_stress1_lorentz` and `hExcited_scalar0pp`.
- `{c_trace_anom}`, `hc_ne : c_trace_anom ≠ 0` — other
- `hTrace : ∑ μ, η_μ • jw1.channelState (stress2pp μ μ) f = c_trace_anom • jw1.channelState scalar0pp f` — other: trace-anomaly identity

**Open-statement hypotheses:** hTrace, plus whatever the supplied structure `jw1` contains.

## excited_scalar0pp_of_pos_variance (theorem, line 3889)
**Conclusion:** `let ch, Ω_f; ∃ R > 0, f` compactly supported with `⟪Ω_f, ch scalar0pp f⟫ = 0 ∧ ch scalar0pp f ≠ 0`.

**Hypotheses:**
- `{C₀ C_OS : ℝ} {q_OS : ℕ}` — data
- `hC₀ : 1 ≤ C₀` — other
- `{S}` — data
- `hlaws` — OS-law
- `ho4` — rotation/symmetry
- `hreal` — other
- `hEuclid` — euclidean-variance
- `hS1_zero : S 1 f₁ = 0 * ∫ f₁.1` — euclidean-variance
- `tubeFn_mixed` — data
- `hHolo` — tube-holomorphy
- `hPoly` — tube-holomorphy
- `hTube_scalar_eq : tubeFn_mixed m (scalar0pp…) = tubeKernel hC₀ hlaws ho4 hreal m` — tube-holomorphy (bridge)
- `hpos_W` — wightman-positivity

No lattice object appears in this statement.

**Open-statement hypotheses:** hlaws, ho4, hreal, hEuclid, hS1_zero, hHolo, hPoly, hTube_scalar_eq, hpos_W.

## parity_orthog_of_lattice_reflAxis3_and_so3 (theorem, line 4001)
**Conclusion:** `let ch; ∀ f g, ⟪ch scalar0pp f, ch pseudoscalar0mp g⟫ = 0`.

**Hypotheses:**
- type/instance (standard)
- `{d d_aux}`, `C` — data
- `R_aux` — data
- `N_lat` — data
- `[∀ m, NeZero (N_lat m)]` — schedule-property
- `a_lat β_lat Z_0pp` — data
- `ha_pos` — schedule-property
- `P` — data (no hypotheses)
- `wickPhase_inr` — data (no norm hypothesis)
- `S_mix` — data
- `hLat_mix` (observable field `fun k ↦ rescaledCubeField C (Z_0pp k) (β_lat k) (cube4 (N_lat k))`) — limit-existence
- `hSO3_sp : S_mix 2 ![scalar0pp, pseudoscalar0mp] (offDiagO4N 2 (blockSO3Orthogonal R) F) = S_mix 2 ![…] F` for every `R` in `SO(3)` — rotation/symmetry
- `tubeFn_mixed` — data
- `hHolo` — tube-holomorphy
- `hPoly` — tube-holomorphy
- `hBridge` — tube-holomorphy
- `hpos_W` — wightman-positivity

**Open-statement hypotheses:** hLat_mix, hSO3_sp, hHolo, hPoly, hBridge, hpos_W.

## mcOffDiag_hasMassGap_of_mesh_limit (theorem, line 4418)
**Conclusion:** `Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ`.

**Hypotheses:**
- `{ι}` — data
- `{S_mix}` — data
- `{θ_sign}` — data
- `hmc_os : MCOffDiagOSHyp S_mix θ_sign` — OS-law
- `S_seq : ℕ → ∀ n, (Fin n → ι) → … →ₗ[ℂ] ℂ` — data
- `hconv : Tendsto (S_seq m n αs F) atTop (𝓝 (S_mix n αs F))` — limit-existence
- `{Δ δ}`, `hΔ : 0 < Δ` — other
- `hδ : 0 < δ` — other
- `K : (MCPChain ι →₀ ℝ) → ℝ` — data
- `hgapE` — mass-gap (uniform exponential clustering at mesh times nδ). Its content: for each x and n there are `κ, e : ℕ → ℝ` with `κ → K x` and `e → 0` such that, eventually, `|mcForm (S_seq m) θ_sign x (mcShiftLin (nδ) x) − (mcForm (S_seq m) θ_sign x (single (mcVac ι) 1))²| ≤ κ m · exp(−Δ·nδ) + e m`.

**Open-statement hypotheses:** hmc_os, hconv, hgapE.

## shortDistanceAF_of_lattice_siteCorr_model (def, line 4458)
**Conclusion:** `ShortDistanceAsymptoticFreedomClause4D G L core₀`. The docstring says `c_AF = c_AF_ym G L`.

**Hypotheses:**
- type/instance (standard)
- `L` through `hgap` exactly as in `reconstruct_jw2_from_twoLoop_and_radial`, one line each:
  - `L` — data
  - `N_lat` — data; `hN_pos` — schedule-property
  - `a_lat` — data; `ha_pos`, `ha_tendsto_zero`, `hIR_tendsto_atTop` — schedule-property
  - `β_lat` — data; `hβ_pos`, `hβ_tendsto_atTop` — schedule-property
  - `φ_lat` — data
  - `hφ_gauge_inv`, `hφ_shift_cov` — lattice-structural
  - `r_loc` — data; `hr_loc_tendsto_zero` — schedule-property
  - `hφ_local`, `hφ_cont` — lattice-structural
  - `S` — data; `hLattice_origin` — limit-existence
  - `{C₀}`, `hC₀` — other
  - `hlaws` — OS-law
  - `ho4` — rotation/symmetry
  - `hreal` — other
  - `{C_OS} {q_OS}`, `hEuclid` — euclidean-variance
  - `{Δ}`, `hgap` — mass-gap
- `hSchw1_zero` — euclidean-variance
- `{Λ_YM}`, `hΛ_pos` — other
- `hTwoLoop` (same form as in `reconstruct_jw2_from_twoLoop_and_radial`) — schedule-property
- `hLat_af` — two-point-model. Its content:
  - For every `ε > 0` there is `r₀ > 0` such that, for every `r ∈ (0, r₀]` and every `δ ∈ (0, r)`, the following holds eventually in m.
  - For every `x : SpacetimeN 2` with `|x 0| ≤ δ` and `|x 1 − (r,0,0,0)| ≤ δ`: `r^8 (log(1/r))^2 · |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x − twoPointAFModel G L (|x 0 − x 1|)| ≤ ε`.

**Open-statement hypotheses:** hLattice_origin, hlaws, ho4, hreal, hEuclid, hgap, hSchw1_zero, hLat_af.

## nonempty_clayComplete_and_faithful_of_unpacked_euclidean (theorem, line 4739)
**Conclusion:** `Nonempty (ClayCompleteYangMills4D G L) ∧ Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)`. The proof (5110–5115) builds `base` with `hPos_variance := hEuclid.2.2.2.2.2.2.2` and `hUrsell4_ne_zero := hUrs`.

**Hypotheses:**
- type/instance (standard)
- `L` — data
- `{d_F}`, `F_faith : FaithfulGaugeCarrier G d_F` — data
- `N_lat` — data; `hN_pos` — schedule-property
- `a_lat` — data; `ha_pos` — schedule-property
- `ha_tendsto_zero` — schedule-property
- `hIR_tendsto_atTop` — schedule-property
- `β_lat` — data; `hβ_pos` — schedule-property
- `hβ_tendsto_atTop` — schedule-property
- `φ_lat` — data
- `hφ_gauge_inv` — lattice-structural
- `hφ_shift_cov` — lattice-structural
- `r_loc` — data; `hr_loc_tendsto_zero` — schedule-property
- `hφ_local` — lattice-structural
- `hφ_cont` — lattice-structural
- `S` — data
- `hLattice_origin` (test function named `F_s`) — limit-existence
- `{C₀}`, `hC₀` — other
- `hlaws` — OS-law
- `ho4` — rotation/symmetry
- `hreal` — other
- `{C_OS} {q_OS}`, `hEuclid` — euclidean-variance
- `{Δ}`, `hgap : OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ` — mass-gap
- `hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0` — cumulant/Ursell
- `hSchw1_zero` — euclidean-variance
- `{Λ_YM c_AF}`, `hΛ_pos` — other
- `hc_AF_pos` — other
- `hTwoLoop` — schedule-property
- `hAF_lim` (on `twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal`) — two-point-model
- `renorm` — data (no hypotheses on it)
- `S_mix` — data
- `hLat_mix` (observables `latticeChannelObs4D L.carrier F_faith.rep N_lat φ_lat renorm`) — limit-existence
- `M_shell` — data
- `hM_shell` (with `F_faith.rep`) — off-diagonal-bound
- `tubeFn_mixed` — data
- `hTube_mixed_holo_on` — tube-holomorphy
- `hTube_mixed_poly` — tube-holomorphy
- `hTube_scalar_eq` (right-hand side `core₀.tubeFn m`) — tube-holomorphy
- `hTube_mixed_schwinger_bridge` (phase `fun _ ↦ 1`) — tube-holomorphy
- `hLocality_mixed` — other: Wightman locality
- `hPseudo_so4` — tube-holomorphy
- `hStress_so4` — tube-holomorphy
- `hCurv_so4` — tube-holomorphy
- `hpos_W` — wightman-positivity
- `L_alg` — data
- `hL_one` — other; `hL_mul` — other; `hL_vac` — other; `hL_shift` — other
- `hL_form` — rotation/symmetry
- `hL_scalar` — other
- `{Δ_full}`, `hΔ_full_pos` — other; `hΔ_full_le` — other
- `{θ_sign}`, `hmc_os` — OS-law
- `hgap_mc : OSHasMassGap (mcOSData hmc_os) Δ_full` — mass-gap
- `J_os` — data
- `hJ_vac` — other: OS–Wightman identification
- `hJ_time` — other: OS–Wightman identification
- `hCurvQuad_antisymm_left` — other
- `hCurvQuad_antisymm_right` — other
- `hCurvQuad_pair_symm` — other
- `hExcited_curvQuad_weyl` — other
- `hParity_orthog` — other
- `hExcited_scalar0pp` — other
- `hExcited_pseudoscalar0mp` — other
- `hExcited_stress01` — other
- `hPoly_excited` — other
- `q_norm` — data
- `hLoopPoly_norm_upper` — other
- `hLoopPoly_norm_lower` — other
- `hDim_filtration_unbounded` — other
- `hW_div` (the Ward identity stated directly on W) — Glaser/UV input
- `{c_trace_anom}`, `hc_trace_anom_ne_zero` — other
- `hQuantum_trace_anomaly` (on ch) — other: trace-anomaly identity
- `hWeak_plateau` (on `mcGNSState W hpos_W`; the limit is `⟪φ, I • ms r αs (schwartzDirDerivCLM … basisVec4 ν_dir) F_r⟫`) — Glaser/UV input
- `r_base` — data; `hr_base_pos` — other
- `opeBasis` (→ `FullChannelIdx4D`) — data
- `offScalarIdentityC` — data
- `wilsonC` — data
- `logPower` — data
- `ampBound` — data
- `hWilsonC_power_log_bound` (measured in `fullChanDim4D`) — Glaser/UV input
- `remConst` — data
- `hOPE_remainder` (on `S_mix`; `cid` uses `twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal`) — Glaser/UV input

There is no `R_aux` binder (`F_faith.rep` takes its place), no `hW_symm` and no `hStress00_nonzero`, as the docstring states.

**Open-statement hypotheses:** hLattice_origin, hlaws, ho4, hreal, hEuclid, hgap, hUrs, hSchw1_zero, hAF_lim, hLat_mix, hM_shell, hTube_mixed_holo_on, hTube_mixed_poly, hTube_scalar_eq, hTube_mixed_schwinger_bridge, hLocality_mixed, hPseudo_so4, hStress_so4, hCurv_so4, hpos_W, hL_form, hmc_os, hgap_mc, hJ_vac, hJ_time, hCurvQuad_antisymm_left, hCurvQuad_antisymm_right, hCurvQuad_pair_symm, hExcited_curvQuad_weyl, hParity_orthog, hExcited_scalar0pp, hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, hLoopPoly_norm_upper, hLoopPoly_norm_lower, hDim_filtration_unbounded, hW_div, hQuantum_trace_anomaly, hWeak_plateau, hOPE_remainder.

Both `hgap` and `hgap_mc` are hypotheses. `S_mix` and `hLat_mix` are hypotheses too; they are not obtained from `exists_cantor_…`.

## nonempty_clayComplete_and_faithful_of_glaser_and_uv_inputs (theorem, line 5191)
**Conclusion:** the same as the declaration above.

**Docstring (5172–5190), quoted:** the theorem "automatically discharges":
- `Λ_YM > 0` and the two-loop 51/121 scaling
- `ShortDistanceAsymptoticFreedomClause4D` with `c_AF_ym`
- `hCurvQuad_antisymm_left`, `hCurvQuad_antisymm_right`, `hCurvQuad_pair_symm`
- `hExcited_scalar0pp`
- `hParity_orthog`
- `hW_symm`
- `hc_trace_anom_ne_zero`, `hQuantum_trace_anomaly`
- `hStress00_nonzero`
- `hLieDim`

It continues: "accepting ONLY the multi-channel Glaser/OS boost-tube bundle and the UV composite/Ward/OPE bundle from `MultiChannelGlaserBoostAndOPE4D`". The statement as written takes those items as separate binders, together with every other binder listed below.

**Hypotheses:**
- type/instance (standard)
- `L` — data
- `{d_F}`, `F_faith` — data
- `{ℓ_conf}`, `hℓ` — schedule-property
- `{M₀} [NeZero M₀]` — schedule-property
- `{β_cross}`, `hβc` — schedule-property
- `{δβ}`, `hδ_lo` — schedule-property
- `hδ_zero` — schedule-property
- `K` — data; `hK_top` — schedule-property
- `{ν}`, `hν : StrictMono ν` — schedule-property
- `{C₀}`, `hC₀` — other
- `S` — data
- `hlaws` — OS-law
- `hconv_G` (scalar lattice Schwinger functions along the two-loop schedule and ν converge to `S`) — limit-existence
- `ho4` — rotation/symmetry
- `hreal` — other
- `{C_OS} {q_OS}`, `hEuclid` — euclidean-variance
- `{Δ}`, `hgap` — mass-gap
- `hSchw1_zero` — euclidean-variance
- `hUrs` — cumulant/Ursell
- `hLat_af` (the `siteCorr` versus `twoPointAFModel` comparison along the two-loop schedule) — two-point-model
- `renorm` — data
- `hc_sub_zero : renorm.c_trace_sub k = 0` — renormalization-tower
- `{z_tr}`, `hz_tr_ne` — renormalization-tower
- `hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr)` — renormalization-tower
- `hZ_curv_symm` — renormalization-tower
- `hMix_zero` — renormalization-tower
- `hTr_zero` — renormalization-tower
- `hSub_zero` — renormalization-tower
- `S_mix` — data
- `hLat_mix` (two-loop schedule, `F_faith.rep`, `rescaledCubeField`) — limit-existence
- `M_shell` — data
- `hM_shell` (two-loop schedule) — off-diagonal-bound
- `hSO3_sp` — rotation/symmetry
- `tubeFn_mixed` — data
- `hTube_mixed_holo_on` — tube-holomorphy
- `hTube_mixed_poly` — tube-holomorphy
- `hTube_scalar_eq` (right-hand side `tubeKernel hC₀ hlaws ho4 hreal m`) — tube-holomorphy
- `hTube_mixed_schwinger_bridge` (phase 1) — tube-holomorphy
- `hLocality_mixed` — other: Wightman locality
- `hPseudo_so4` — tube-holomorphy
- `hStress_so4` — tube-holomorphy
- `hCurv_so4` — tube-holomorphy
- `hpos_W` — wightman-positivity
- `L_alg` — data
- `hL_one` — other; `hL_mul` — other; `hL_vac` — other; `hL_shift` — other
- `hL_form` — rotation/symmetry
- `hL_scalar` — other
- `{Δ_full}`, `hΔ_full_pos` — other; `hΔ_full_le` — other
- `{θ_sign}`, `hmc_os` — OS-law
- `hgap_mc` — mass-gap
- `J_os` — data
- `hJ_vac` — other
- `hJ_time` — other
- `hExcited_curvQuad_weyl` — other
- `hExcited_pseudoscalar0mp` — other
- `hExcited_stress01` — other
- `hPoly_excited` — other
- `q_norm` — data
- `hLoopPoly_norm_upper` — other
- `hLoopPoly_norm_lower` — other
- `hDim_filtration_unbounded` — other
- `hW_div` — Glaser/UV input
- `hWeak_plateau` — Glaser/UV input
- `r_base` — data; `hr_base_pos` — other
- `opeBasis` — data
- `offScalarIdentityC` — data
- `wilsonC` — data
- `logPower` — data
- `ampBound` — data
- `hWilsonC_power_log_bound` — Glaser/UV input
- `remConst` — data
- `hOPE_remainder` — Glaser/UV input

**Absent compared with the unpacked version:**
- `N_lat`, `a_lat`, `β_lat`, `φ_lat`, `r_loc` and their hypotheses (replaced by the two-loop schedule)
- `hLattice_origin` (replaced by `hconv_G`)
- `Λ_YM`, `c_AF`, `hTwoLoop`, `hAF_lim` (replaced by `hLat_af`)
- `hCurvQuad_*`, `hParity_orthog`, `hExcited_scalar0pp`
- `c_trace_anom` and `hQuantum_trace_anomaly`

**Open-statement hypotheses:** hconv_G, hlaws, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hLat_af, hLat_mix, hM_shell, hSO3_sp, hTube_mixed_holo_on, hTube_mixed_poly, hTube_scalar_eq, hTube_mixed_schwinger_bridge, hLocality_mixed, hPseudo_so4, hStress_so4, hCurv_so4, hpos_W, hL_form, hmc_os, hgap_mc, hJ_vac, hJ_time, hExcited_curvQuad_weyl, hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, hLoopPoly_norm_upper, hLoopPoly_norm_lower, hDim_filtration_unbounded, hW_div, hWeak_plateau, hOPE_remainder.

Three facts about this statement:
- Both `hgap` and `hgap_mc` are hypotheses.
- `hmc_os` is a hypothesis, although `mcOffDiagOSHyp_of_lattice_cellRefl0` is in this file.
- `S_mix` and `hLat_mix` are hypotheses, whereas `exists_cantor_mixed_limit_along_twoLoop_subseq` produces an `S_mix` in its conclusion.

---

## Identifier search (whole file)
- **`hoffB`:** 0 hits.
- **`hrot`:** 0 hits.
- **`hUrsell4_lb`:** 0 hits. The nearest is `hUrs : ∃ T₀, ursellCumulant4 S T₀ ≠ 0`, a non-vanishing statement rather than a lower bound. It is a hypothesis of the two `nonempty_clayComplete_*` theorems (4777, 5225) and is assigned as `hUrsell4_ne_zero := hUrs` at 5115.
- **`cold` / `Cold`:** 0 hits; a case-insensitive search also returns 0.
- **`UNB`:** 0 hits. Case-insensitively, `unb` matches only `hDim_filtration_unbounded`.
- **`hM_shell`:** a hypothesis in five declarations:
  - `reconstruct_jw1_and_cp10_with_wickPhase` (715)
  - `reconstruct_jw1_and_cp10_from_euclidean` (1168)
  - `exists_cantor_mixed_limit_along_twoLoop_subseq` (1695)
  - `…_unpacked_euclidean` (4804)
  - `…_glaser_and_uv_inputs` (5267)

  It is used at 946, 1394, 1852, 5119 and 5595. `mcOffDiagOSHyp_of_lattice_cellRefl0` has `hShell` instead.
- **`hgap` as a statement binder** (`OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ`):
  - `…with_wickPhase` (701)
  - `…from_euclidean` (1156)
  - `reconstruct_jw2…` (1443)
  - `shortDistanceAF_of_lattice_siteCorr_model` (4493)
  - `…unpacked_euclidean` (4776)
  - `…glaser_and_uv_inputs` (5222)

  It is also passed into `groundedCore_of_offDiagLimit` inside those statements.
- **Related gap binders:**
  - `hgap_mc` (`OSHasMassGap (mcOSData hmc_os) Δ_full`) appears at 803, 1256, 4892 and 5363 (both jw1 constructors and both Clay theorems).
  - `hgapE` appears at 4425 (`mcOffDiag_hasMassGap_of_mesh_limit`).
- **Proof-local `hgap` with a different meaning:** lambda binders for time separation, unrelated to the mass gap, inside four proofs — `curvQuad_channelState_symmetries_of_renorm` (2814), `wightman_stress_symm_of_lattice_origin` (2971), `quantum_trace_anomaly_of_renorm` (3300) and `parity_orthog_of_lattice_reflAxis3_and_so3` (4216). Other proof-local variants: `hgap_ord`, `hgap_gn`, `hgap_w`, `hgap_Qy`.
- **`OSHasMassGap`:** appears at:
  - 701, 803 (`…with_wickPhase`)
  - 1156, 1256 (`…from_euclidean`)
  - 1443 (`reconstruct_jw2…`)
  - 4417 (docstring) and 4430 (the conclusion of `mcOffDiag_hasMassGap_of_mesh_limit`)
  - 4493 (`shortDistanceAF…`)
  - 4776, 4892 (`…unpacked_euclidean`)
  - 5222, 5363 (`…glaser_and_uv_inputs`)

  As a hypothesis it occurs in the jw1 constructors, jw2, `shortDistanceAF` and both Clay theorems. It is a conclusion only in `mcOffDiag_hasMassGap_of_mesh_limit`.

