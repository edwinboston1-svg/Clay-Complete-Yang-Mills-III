/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalAndSpinMatrixGroups4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

/-!
# Classical Symplectic, Spin, Chiral Weyl, Semispin, and Central-Quotient Gauge Groups in 4D

Serves `DOCS/III-CLAY-PHASE0-GATE0-AND-CLASSICAL-SP-SPIN-GROUPS-4D-PREREGISTRATION.md` (§3,
`CS1`–`CS7`) and
`DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md` (§2).

## Summary of Sections (`CS1`–`CS7`)

1. **Section 1 (`CS1` — Universal Central-Quotient Functor & Matrix Normal Dichotomy):**
   Proves `repKer_le_center_of_simple`, Hausdorff/second-countable/Borel quotient topology via
   finite local sheets, `probHaar_map_of_surjective`, clopen commutator center surjection
   `center_quotient_eq_map`, `centralQuotientIsCompactConnectedSimpleLieGroup`,
   `centralQuotientFaithfulGaugeCarrier`, and Banach commutator-product normal-subgroup simplicity
   `closedMatrixSubgroup_normal_dichotomy` for closed connected subgroups of `U(d)`.
2. **Section 2 (`CS2` — Semispin Groups `Ss(4k)`):**
   Constructs `SemiSpin4kGroup k = Spin(4k) ⧸ ker(S_+)` (`k ≥ 2`) with `2^{2k-1}`-dimensional
   faithful half-spinor carrier (`semiSpin4kIsCompactConnectedSimpleLieGroup`,
   `semiSpin4kFaithfulGaugeCarrier`).
3. **Section 3 (`CS3` — Jordan–Wigner Clifford Systems & Odd Spin Groups `Spin(2r+1)`):**
   Constructs `m`-qubit Clifford matrices (`cliffordGammaR`, `chiralityOpR`), reusable Clifford
   double-cover machinery, and `SpinOddGroup r ≤ U(2^r)` (`r ≥ 2`, series `B_r`) with double cover
   `spinOddToSO r : SpinOddGroup r →* SONGroup (2 * r + 1)`.
4. **Section 4 (`CS4` — Chiral Weyl Spin Groups `Spin(4k+2)` on `S_+`):**
   Realizes `Spin4k2Group k ≤ U(2^{2k})` (`k ≥ 2`, series `D_{2k+1}`) directly on the single
   irreducible faithful chiral Weyl spinor `S_+`, proving cyclic order-`4` center
   (`spin4k2_center_card`) and surjective double cover `spin4k2ToSO`.
5. **Section 5 (`CS5` — Symplectic & Projective Symplectic Groups `Sp(r)`, `PSp(r)`):**
   Proves `connectedSpace_spGroup`, `sp_normal_dichotomy`, and `spIsCompactConnectedSimpleLieGroup`
   for all `r ≥ 1`, and constructs `PSpGroup r` via `Sym²(ℂ^{2r})`.
6. **Section 6 (`CS6` — Projective Orthogonal `PSO(2m)` & Cyclic `SU(r+1) / ℤ_m` Quotients):**
   Constructs `PSOGroup N` (even `N ≥ 6`, `psoEvenIsCompactConnectedSimpleLieGroup`, `psoDodd...`,
   `psoDeven...`) via `Λ²(ℂ^N)` and `SUNQuotientGroup r m` (`2 ≤ m`, `m ∣ r + 1`) via exterior
   powers `Λ^m(ℂ^{r+1})` (`m < r + 1`) and the traceless adjoint representation (`m = r + 1`).
7. **Section 7 (`CS7` — Complete 13-Family Classical Synthesis & 4D Plaquette Bound):**
   Proves `classical13_universal_cover_and_faithful_complete` across all `13` classical constructors
   of `CompactSimpleGaugeFamily` and `spin4k2_plaquette_largeField_sharp_evenBox` on four-even 4D
   periodic tori.

## Attribution & Scope (`W = 0`, Law 51 Candor)

- **Classical attribution (`W = 0`):** Cartan–Killing root-system classification, Clifford–Dirac
  and chiral Weyl spinor representations, Cauchy–Binet compound matrices, and compact Haar measure
  uniqueness are classical (`W = 0`). Only the axiom-clean Lean 4 formalization bound to the 4D
  Wilson lattice gauge measure (`wilsonProb4D`, `probHaar`) is earned here.
- **What is NOT proved:** This module does not prove `(UNB)`, `hoffB`, `hv_floor` on the continuum
  schedule, `hrot`, `hUrsell4_lb`, or inhabit `GroundedYangMills4D` or `ClayCompleteYangMills4D`.
  The four-dimensional continuum Yang–Mills mass gap is not proved here.

## What this file does not prove

* No instance `SimplyConnectedSpace` is proved in this file, for any group. In
  `classical13_universal_cover_and_faithful_complete` the cover `G_sc` is "simply connected" in the
  sense of a label only: its datum has `pi1Order = 1`, and the structure
  `IsCompactConnectedSimpleLieGroup` ties a datum to its group through the order of the centre
  alone (the Layer-0 stake page, 3.4). What is proved about the cover is that the projection is a
  continuous surjective central homomorphism whose kernel has exactly `F.pi1Order` elements and
  that it carries Haar measure to Haar measure.
* The equalities `L_F.quotientDatum = F.toCentralQuotientDatum` and
  `L_sc.quotientDatum.root = F.rootType` are equalities of data chosen in the constructions. The
  fact about each group behind them is the order of its centre, which is proved for each family.
* `root.lieDim` is an entry of the table of root types. The rank of the tangent space of the
  matrix range (`simpleLieDim`) is not computed here for any of these groups.
* `spin4k2_plaquette_largeField_sharp_evenBox` is a bound on the probability of a large deficit of
  ONE plaquette, on boxes of even sides, at `1 ≤ β`, with a constant of no given value. It is not a
  cold box and it bounds no correlation.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalSpAndSpinGroups4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ExceptionalAndSpinMatrixGroups4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.EvenBoxPlaquetteChessboard4D
  Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D

export Aperanton.SimpleLieSharpRateAndE8Group4D (so2_not_compactConnectedSimpleLieGroup)

noncomputable section

/-!
## Section 1: Universal Central Quotient Functor & Matrix-Subgroup Normal Simplicity

When a subatomic matter field transforms under an irreducible continuous unitary representation
`R : ContUnitaryRep G d` of a compact connected simple gauge group `G`, some discrete central
elements `z ∈ Z(G)` may act trivially (`R.ρ z = 1`). Those elements form a closed normal subgroup
`repKer R ◁ G`. Because `G` is simple up to its finite center, `repKer R` cannot be all of `G`
(an irreducible representation of dimension `d ≥ 2` cannot map every group element to `1`), forcing
`repKer R ≤ Z(G)`.

Dividing `G` by `Z' = repKer R` produces the quotient gauge group `G ⧸ Z'`, on which `R` descends to
an *injective* (faithful) irreducible unitary representation. Topologically, because `Z'` is finite,
the projection `π : G → G ⧸ Z'` is a finite-sheeted covering map: small open neighborhoods in `G`
project homeomorphically onto open neighborhoods in `G ⧸ Z'`, ensuring that Mathlib's quotient
σ-algebra coincides with the Borel σ-algebra on `G ⧸ Z'`. Furthermore, connectedness of `G` prevents
any non-central element `a ∈ G` from commuting with `G` modulo finite `Z'`, because the commutator
map `b ↦ a * b * a⁻¹ * b⁻¹` is continuous, takes `1 ↦ 1`, and lands in the discrete set `Z'`.

In the second half of this section we establish the converse local-to-global principle
(`closedMatrixSubgroup_normal_dichotomy`): for *any* closed connected subgroup `H ≤ U(d)` whose
skew-Hermitian tangent Lie algebra `lieTangent H` has no proper non-zero ideals, *every* normal
subgroup `N ◁ H` (closed or not) is either all of `H` or contained in `Z(H)`. The proof constructs
an `M`-factor product of group commutators `exp(s A_k) n_k exp(-s A_k) n_k⁻¹ ∈ N` whose differential
at `s = 0` spans `lieTangent H`, and applies a Banach fixed-point contraction on the orthogonal
projection `projLie` to cover a full open Frobenius ball around `1 ∈ H`.
-/

/-- The representation kernel `ker(ρ : G →* U(d))` consisting of all group elements acting as the
identity matrix on the internal symmetry space `ℂ^d`. -/
def repKer {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) : Subgroup G :=
  (repToUnitaryHom R).ker

instance instNormalRepKer {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) : (repKer R).Normal :=
  MonoidHom.normal_ker (repToUnitaryHom R)

/-- An element `g ∈ G` belongs to `repKer R` if and only if its unitary matrix `R.ρ g` is `1`. -/
private lemma mem_repKer_iff {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    g ∈ repKer R ↔ R.ρ g = 1 := by
  unfold repKer
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  rfl

/-- Continuity of the unitary representation ensures that `repKer R` is a closed subset of `G`. -/
private lemma isClosed_repKer {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) : IsClosed (repKer R : Set G) := by
  have heq : (repKer R : Set G) = (repToUnitaryHom R) ⁻¹' {(1 : Matrix.unitaryGroup (Fin d) ℂ)} :=
    by
    ext g
    simp [repKer, MonoidHom.mem_ker]
  rw [heq]
  exact isClosed_singleton.preimage (continuous_repToUnitaryHom R)

/-- On an irreducible gauge carrier of dimension `d ≥ 2`, the representation kernel is proper
(`repKer C.rep ≠ ⊤`), since a trivial action would leave the `1`-dimensional line `ℂ · e_0`
invariant. -/
private lemma repKer_ne_top_of_carrier {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    repKer C.rep ≠ ⊤ := by
  intro htop
  have hall : ∀ g : G, C.rep.ρ g = 1 := fun g ↦ by
    rw [← mem_repKer_iff, htop]
    trivial
  have hd : 2 ≤ d := C.two_le_dim
  let e0 : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin d → ℂ := Pi.single ⟨1, by omega⟩ 1
  let W0 : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {e0}
  have hinv : IsGInvariantSubspace C.rep W0 := fun g v hv ↦ by
    rw [hall g, Matrix.one_mulVec]
    exact hv
  have hne_bot : W0 ≠ ⊥ := by
    intro hb
    have hm : e0 ∈ W0 := Submodule.subset_span (Set.mem_singleton e0)
    rw [hb, Submodule.mem_bot] at hm
    have h0 := congrFun hm ⟨0, by omega⟩
    simp [e0] at h0
  have hne_top : W0 ≠ ⊤ := by
    intro ht
    have hm : e1 ∈ W0 := by rw [ht]; trivial
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    have h1 := congrFun hc ⟨1, by omega⟩
    have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp
    simp [e0, e1, Pi.single_eq_same] at h1
  rcases C.subspace_irred.2 W0 hinv with hb | ht
  · exact hne_bot hb
  · exact hne_top ht

/-- Every irreducible unitary carrier `C` of a compact connected simple Lie group `G` has central,
finite representation kernel (`repKer C.rep ≤ Subgroup.center G`). -/
theorem repKer_le_center_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    repKer C.rep ≤ Subgroup.center G ∧ (repKer C.rep : Set G).Finite := by
  have hle : repKer C.rep ≤ Subgroup.center G := by
    rcases L.hClosedNormal_dichotomy (repKer C.rep) inferInstance (isClosed_repKer C.rep) with ht |
      hle
    · exact absurd ht (repKer_ne_top_of_carrier C)
    · exact hle
  have : Finite (Subgroup.center G) := L.hCenter_finite
  exact ⟨hle, (Set.toFinite (Subgroup.center G : Set G)).subset hle⟩

/-- Quotienting a topological group `G` by a closed normal subgroup `N` yields a Hausdorff space. -/
private theorem t2Space_quotient_of_isClosed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN_cl : IsClosed (N : Set G)) :
    T2Space (G ⧸ N) := by
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hnot : x⁻¹ * y ∉ (N : Set G) := fun hmem ↦ hne (QuotientGroup.eq.mpr hmem)
  have hopen_compl : IsOpen ((N : Set G)ᶜ) := hN_cl.isOpen_compl
  have hcont : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  have hmem_pre : (x, y) ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' ((N : Set G)ᶜ) := hnot
  obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ :=
    isOpen_prod_iff.mp (hopen_compl.preimage hcont) x y hmem_pre
  refine ⟨(QuotientGroup.mk : G → G ⧸ N) '' U, (QuotientGroup.mk : G → G ⧸ N) '' V,
    QuotientGroup.isOpenMap_coe U hU, QuotientGroup.isOpenMap_coe V hV,
    ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, huU, rfl⟩ ⟨v, hvV, huv⟩
  have hmemN : u⁻¹ * v ∈ N := QuotientGroup.eq.mp huv.symm
  exact hsub (Set.mk_mem_prod huU hvV) hmemN

/-- Quotienting a second-countable topological group `G` by a normal subgroup `N` preserves
second-countability because `QuotientGroup.mk` is an open surjection. -/
private theorem secondCountable_quotient
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    (N : Subgroup G) [N.Normal] :
    SecondCountableTopology (G ⧸ N) := by
  obtain ⟨b, hb_cnt, _, hb_bas⟩ := TopologicalSpace.exists_countable_basis G
  let π : G → G ⧸ N := QuotientGroup.mk
  have hπ_open : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hπ_cont : Continuous π := continuous_quotient_mk'
  let b' : Set (Set (G ⧸ N)) := (fun U ↦ π '' U) '' b
  have hb'_bas : TopologicalSpace.IsTopologicalBasis b' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hUb, rfl⟩
      exact hπ_open U (hb_bas.isOpen hUb)
    · intro q W hqW hW_open
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx_pre : x ∈ π ⁻¹' W := hqW
      obtain ⟨U, hUb, hxU, hU_sub⟩ :=
        (hb_bas.isOpen_iff.mp (hW_open.preimage hπ_cont)) x hx_pre
      exact ⟨π '' U, ⟨U, hUb, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hU_sub⟩
  exact hb'_bas.secondCountableTopology (hb_cnt.image _)

/-- Quotienting a compact Hausdorff Borel topological group `G` by a finite normal subgroup `N`
ensures `BorelSpace (G ⧸ N)` via a finite cover by local open homeomorphic sheets. -/
private theorem borelSpace_quotient_of_finite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (N : Subgroup G) [N.Normal] (hfin : (N : Set G).Finite) :
    BorelSpace (G ⧸ N) := by
  let π : G → G ⧸ N := QuotientGroup.mk
  have hπ_open : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hπ_cont : Continuous π := continuous_quotient_mk'
  have hcl_diff : IsClosed ((N : Set G) \ {(1 : G)}) := (hfin.sdiff).isClosed
  have hU0_open : IsOpen (((N : Set G) \ {(1 : G)})ᶜ) := hcl_diff.isOpen_compl
  have h1_U0 : (1 : G) ∈ (((N : Set G) \ {(1 : G)})ᶜ) := fun h ↦ h.2 rfl
  have hcont_mul : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  have h11_pre : ((1 : G),
    (1 : G)) ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (((N : Set G) \ {(1 : G)})ᶜ) := by
    change (1 : G)⁻¹ * 1 ∈ (((N : Set G) \ {(1 : G)})ᶜ)
    simp [h1_U0]
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hVV⟩ :=
    isOpen_prod_iff.mp (hU0_open.preimage hcont_mul) 1 1 h11_pre
  let V : Set G := V₁ ∩ V₂
  have hV_open : IsOpen V := hV₁.inter hV₂
  have h1V : (1 : G) ∈ V := ⟨h1V₁, h1V₂⟩
  let W : G → Set G := fun g ↦ (fun x ↦ g * x) '' V
  have hW_open : ∀ g : G, IsOpen (W g) := fun g ↦ by
    have heq : W g = (fun x : G ↦ g⁻¹ * x) ⁻¹' V := by
      ext y
      simp only [W, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hgx⟩ ↦ by rw [← hgx, inv_mul_cancel_left]; exact hx,
        fun hy ↦ ⟨g⁻¹ * y, hy, mul_inv_cancel_left g y⟩⟩
    rw [heq]
    exact hV_open.preimage (continuous_const.mul continuous_id)
  have hW_inj : ∀ g : G, Set.InjOn π (W g) := by
    rintro g _ ⟨x, hxV, rfl⟩ _ ⟨y, hyV, rfl⟩ hπeq
    have hmemN : (g * x)⁻¹ * (g * y) ∈ (N : Set G) := QuotientGroup.eq.mp hπeq
    have hsimp : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
    rw [hsimp] at hmemN
    have hnot_diff : x⁻¹ * y ∉ (N : Set G) \ {(1 : G)} :=
      hVV (Set.mk_mem_prod hxV.1 hyV.2)
    have hxy1 : x⁻¹ * y = 1 := by
      by_contra hne1
      exact hnot_diff ⟨hmemN, hne1⟩
    rw [inv_mul_eq_one.mp hxy1]
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, ⟨1, h1V, mul_one g⟩⟩)
  refine ⟨le_antisymm ?_ ?_⟩
  · intro A hA
    have hA_pre : @MeasurableSet G (borel G) (π ⁻¹' A) := by
      rw [← BorelSpace.measurable_eq (α := G)]
      exact hA
    have hsheet : ∀ g : G, @MeasurableSet (G ⧸ N) (borel (G ⧸ N)) ((π '' W g) ∩ A) := by
      intro g
      let Og : Set (G ⧸ N) := π '' W g
      have hOg_open : IsOpen Og := hπ_open (W g) (hW_open g)
      have hbij : Set.BijOn π (W g) Og := ⟨Set.mapsTo_image π (W g), hW_inj g,
        Set.surjOn_image π (W g)⟩
      let eg : W g ≃ Og := hbij.equiv π
      let sec : Og → G := fun y ↦ (eg.symm y).1
      have hsec_cont : Continuous sec := by
        rw [continuous_def]
        intro U hU
        have heq_pre : sec ⁻¹' U = Subtype.val ⁻¹' (π '' (W g ∩ U)) := by
          ext y
          simp only [sec, Set.mem_preimage, Set.mem_image]
          constructor
          · intro hyU
            refine ⟨(eg.symm y).1, ⟨(eg.symm y).2, hyU⟩, ?_⟩
            change (eg (eg.symm y)).1 = y.1
            rw [eg.apply_symm_apply]
          · rintro ⟨w, ⟨hwW, hwU⟩, hπw⟩
            have hy_eq : y = eg ⟨w, hwW⟩ := Subtype.ext hπw.symm
            rw [hy_eq, eg.symm_apply_apply]
            exact hwU
        rw [heq_pre]
        exact (hπ_open _ ((hW_open g).inter hU)).preimage continuous_subtype_val
      have hsec_meas : @Measurable Og G (borel Og) (borel G) sec := hsec_cont.borel_measurable
      have hpre_borel : @MeasurableSet Og (borel Og) (sec ⁻¹' (π ⁻¹' A)) := hsec_meas hA_pre
      rw [borel_comap] at hpre_borel
      have himg_eq : (Subtype.val '' (sec ⁻¹' (π ⁻¹' A)) : Set (G ⧸ N)) = Og ∩ A := by
        ext q
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨q', hq'Og⟩, hsecA, rfl⟩
          have hπ_sec : π (sec ⟨q', hq'Og⟩) = q' := by
            change (eg (eg.symm ⟨q', hq'Og⟩)).1 = q'
            rw [eg.apply_symm_apply]
          rw [hπ_sec] at hsecA
          exact ⟨hq'Og, hsecA⟩
        · rintro ⟨hqOg, hqA⟩
          refine ⟨⟨q, hqOg⟩, ?_, rfl⟩
          have hπ_sec : π (sec ⟨q, hqOg⟩) = q := by
            change (eg (eg.symm ⟨q, hqOg⟩)).1 = q
            rw [eg.apply_symm_apply]
          rw [hπ_sec]
          exact hqA
      rw [← himg_eq]
      exact @MeasurableSet.subtype_image (G ⧸ N) (borel (G ⧸ N)) Og _
        (MeasurableSpace.measurableSet_generateFrom hOg_open) hpre_borel
    have hA_union : A = ⋃ g ∈ t, ((π '' W g) ∩ A) := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
      constructor
      · intro hqA
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have hx_univ : x ∈ (⋃ g ∈ t, W g) := ht_cov (Set.mem_univ x)
        rcases Set.mem_iUnion₂.mp hx_univ with ⟨g, hgt, hxW⟩
        exact ⟨g, hgt, ⟨x, hxW, rfl⟩, hqA⟩
      · rintro ⟨_, _, _, hqA⟩
        exact hqA
    rw [hA_union]
    have hfin_u : ∀ s : Finset G, @MeasurableSet (G ⧸ N) (borel (G ⧸ N)) (⋃ g ∈ s,
      ((π '' W g) ∩ A)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
          exact @MeasurableSet.empty (G ⧸ N) (borel (G ⧸ N))
      | insert a s _ ih =>
          have hun : (⋃ g ∈ insert a s, ((π '' W g) ∩ A)) =
              ((π '' W a) ∩ A) ∪ (⋃ g ∈ s, ((π '' W g) ∩ A)) := by
            ext q
            simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
            constructor
            · rintro ⟨g, rfl | hgs, hq⟩
              · exact Or.inl hq
              · exact Or.inr ⟨g, hgs, hq⟩
            · rintro (hq | ⟨g, hgs, hq⟩)
              · exact ⟨a, Or.inl rfl, hq⟩
              · exact ⟨g, Or.inr hgs, hq⟩
          rw [hun]
          exact @MeasurableSet.union (G ⧸ N) (borel (G ⧸ N)) _ _ (hsheet a) ih
    exact hfin_u t
  · refine MeasurableSpace.generateFrom_le fun O hO ↦ ?_
    exact (hO.preimage hπ_cont).measurableSet

/-- Pushing normalized Haar measure `probHaar G₁` forward along any continuous surjective group
homomorphism `π : G₁ →* G₂` between compact Hausdorff second-countable Borel groups yields
`probHaar G₂` identically by Haar uniqueness. -/
theorem probHaar_map_of_surjective
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (π : G₁ →* G₂) (hcont : Continuous π) (hsurj : Function.Surjective π) :
    Measure.map π (probHaar G₁) = probHaar G₂ := by
  let μM : Measure G₂ := Measure.map π (probHaar G₁)
  have hm : Measurable π := hcont.measurable
  have hprob : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
    obtain ⟨ga, rfl⟩ := hsurj a
    dsimp only [μM]
    rw [Measure.map_map (measurable_const_mul (π ga)) hm]
    have hcomp : (fun x : G₂ ↦ π ga * x) ∘ π = π ∘ (fun g : G₁ ↦ ga * g) :=
      funext fun g ↦ (π.map_mul ga g).symm
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul ga), probHaar_mul_left G₁ ga]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob G₂ _ _ _ _ _ _ μM hleft hprob

/-- Clopen commutator center surjection and Lagrange center duality: for any central subgroup
`Z' ≤ Subgroup.center G` of a connected Hausdorff topological group `G` with finite center,
1. `Subgroup.center (G ⧸ Z')` is the image of `Subgroup.center G`,
2. `Nat.card (Subgroup.center (G ⧸ Z')) * Nat.card Z' = Nat.card (Subgroup.center G)`, and
3. the adjoint quotients `(G ⧸ Z') ⧸ Z(G ⧸ Z')` and `G ⧸ Z(G)` are canonically isomorphic. -/
theorem center_quotient_eq_map
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    (hZ_fin : (Subgroup.center G : Set G).Finite)
    (Z' : Subgroup G) (hZ' : Z' ≤ Subgroup.center G) :
    let : Z'.Normal := ⟨fun z hz g ↦ by
      rw [Subgroup.mem_center_iff.mp (hZ' hz) g, mul_inv_cancel_right]; exact hz⟩
    Subgroup.center (G ⧸ Z') = (Subgroup.center G).map (QuotientGroup.mk' Z') ∧
    Nat.card (Subgroup.center (G ⧸ Z')) * Nat.card Z' = Nat.card (Subgroup.center G) ∧
    Nonempty (((G ⧸ Z') ⧸ Subgroup.center (G ⧸ Z')) ≃* (G ⧸ Subgroup.center G)) := by
  let : Z'.Normal := ⟨fun z hz g ↦ by
    rw [Subgroup.mem_center_iff.mp (hZ' hz) g, mul_inv_cancel_right]; exact hz⟩
  have hZ'_fin : (Z' : Set G).Finite := hZ_fin.subset hZ'
  have hcent_eq : Subgroup.center (G ⧸ Z') = (Subgroup.center G).map (QuotientGroup.mk' Z') := by
    ext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Subgroup.mem_center_iff, Subgroup.mem_map]
    constructor
    · intro hq
      let f : G → G := fun b ↦ a * b * a⁻¹ * b⁻¹
      have hf_cont : Continuous f :=
        (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id.inv)
      have hf_in_Z' : ∀ b : G, f b ∈ (Z' : Set G) := fun b ↦ by
        have hcomm : (QuotientGroup.mk' Z' b) * (QuotientGroup.mk' Z' a) =
            (QuotientGroup.mk' Z' a) * (QuotientGroup.mk' Z' b) := hq (QuotientGroup.mk' Z' b)
        have hmk : QuotientGroup.mk' Z' (f b) = 1 := by
          change (QuotientGroup.mk' Z' (a * b * a⁻¹ * b⁻¹)) = 1
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hcomm]
          group
        exact (QuotientGroup.eq_one_iff (f b)).mp hmk
      have hcl_one : IsClosed (f ⁻¹' {(1 : G)}) := isClosed_singleton.preimage hf_cont
      have hop_one : IsOpen (f ⁻¹' {(1 : G)}) := by
        have hcompl_eq : (f ⁻¹' {(1 : G)})ᶜ = f ⁻¹' ((Z' : Set G) \ {(1 : G)}) := by
          ext b
          simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff]
          exact ⟨fun hne ↦ ⟨hf_in_Z' b, hne⟩, fun ⟨_, hne⟩ ↦ hne⟩
        rw [← isClosed_compl_iff, hcompl_eq]
        exact (hZ'_fin.sdiff.isClosed).preimage hf_cont
      have hclopen : IsClopen (f ⁻¹' {(1 : G)}) := ⟨hcl_one, hop_one⟩
      have h1_mem : (1 : G) ∈ f ⁻¹' {(1 : G)} := by
        change a * 1 * a⁻¹ * 1⁻¹ = 1
        group
      have huniv : f ⁻¹' {(1 : G)} = Set.univ :=
        hclopen.eq_univ ⟨1, h1_mem⟩
      refine ⟨a, Subgroup.mem_center_iff.mpr fun b ↦ ?_, rfl⟩
      have hb1 : a * b * a⁻¹ * b⁻¹ = 1 := by
        have hm : b ∈ f ⁻¹' {(1 : G)} := by rw [huniv]; trivial
        exact hm
      calc b * a = (a * b * a⁻¹ * b⁻¹)⁻¹ * a * b := by group
        _ = 1⁻¹ * a * b := by rw [hb1]
        _ = a * b := by group
    · rintro ⟨z, hz, heq⟩ r
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
      have heq' : QuotientGroup.mk' Z' z = QuotientGroup.mk' Z' a := heq
      change (QuotientGroup.mk' Z' g) * (QuotientGroup.mk' Z' a) =
        (QuotientGroup.mk' Z' a) * (QuotientGroup.mk' Z' g)
      rw [← heq', ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]
  have hlag : Nat.card (Subgroup.center (G ⧸ Z')) * Nat.card Z' = Nat.card (Subgroup.center G) := by
    let K : Subgroup (Subgroup.center G) := Z'.comap (Subgroup.center G).subtype
    let : K.Normal := ⟨fun x hx y ↦ by
      have hcomm : y.1 * x.1 = x.1 * y.1 := Subgroup.mem_center_iff.mp x.2 y.1
      have hyx : y * x * y⁻¹ = x := Subtype.ext (by
        change y.1 * x.1 * (y.1)⁻¹ = x.1
        rw [hcomm, mul_inv_cancel_right])
      rwa [hyx]⟩
    let φc : Subgroup.center G →* Subgroup.center (G ⧸ Z') :=
      { toFun := fun z ↦ ⟨QuotientGroup.mk' Z' z.1, by rw [hcent_eq]; exact ⟨z.1, z.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    have hφ_surj : Function.Surjective φc := by
      rintro ⟨q, hq⟩
      rw [hcent_eq] at hq
      rcases hq with ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    have hφ_ker : φc.ker = K := by
      ext z
      simp only [φc, K, MonoidHom.mem_ker, Subtype.ext_iff, MonoidHom.coe_mk, OneHom.coe_mk,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_comap, Subgroup.coe_subtype,
        OneMemClass.coe_one]
    have heq_quot : (Subgroup.center G ⧸ K) ≃* Subgroup.center (G ⧸ Z') :=
      (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φc hφ_surj)
    have heq_K : K ≃* Z' :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun z ↦ ⟨⟨z.1, hZ' z.2⟩, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let : Finite (Subgroup.center G) := hZ_fin.to_subtype
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    rw [Nat.card_congr heq_quot.toEquiv, Nat.card_congr heq_K.toEquiv] at hc
    exact hc.symm
  have hadj : Nonempty (((G ⧸ Z') ⧸ Subgroup.center (G ⧸ Z')) ≃* (G ⧸ Subgroup.center G)) := by
    let ψ : (G ⧸ Z') →* (G ⧸ Subgroup.center G) :=
      QuotientGroup.lift Z' (QuotientGroup.mk' (Subgroup.center G))
        (fun z hz ↦ (QuotientGroup.eq_one_iff z).mpr (hZ' hz))
    have hψ_surj : Function.Surjective ψ := fun r ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
      exact ⟨QuotientGroup.mk' Z' g, rfl⟩
    have hψ_ker : ψ.ker = Subgroup.center (G ⧸ Z') := by
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change (QuotientGroup.mk g : G ⧸ Subgroup.center G) = 1 ↔
        (QuotientGroup.mk g : G ⧸ Z') ∈ Subgroup.center (G ⧸ Z')
      rw [QuotientGroup.eq_one_iff, hcent_eq, Subgroup.mem_map]
      constructor
      · intro hg
        exact ⟨g, hg, rfl⟩
      · rintro ⟨z, hz, hzg⟩
        have hinv : z⁻¹ * g ∈ Z' := QuotientGroup.eq.mp hzg
        have hzc : z⁻¹ * g ∈ Subgroup.center G := hZ' hinv
        have hg_eq : g = z * (z⁻¹ * g) := by group
        rw [hg_eq]
        exact (Subgroup.center G).mul_mem hz hzc
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)⟩
  exact ⟨hcent_eq, hlag, hadj⟩

private lemma isSimpleGroup_of_equiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : IsSimpleGroup A) : IsSimpleGroup B where
  exists_pair_ne := by
    obtain ⟨x, y, hxy⟩ := hA.exists_pair_ne
    exact ⟨e x, e y, e.injective.ne hxy⟩
  eq_bot_or_eq_top_of_normal N hN := by
    let : (N.comap e.toMonoidHom).Normal := hN.comap e.toMonoidHom
    rcases hA.eq_bot_or_eq_top_of_normal (N.comap e.toMonoidHom) with hb | ht
    · left; rw [eq_bot_iff]; intro b hbN
      have hm : e.symm b ∈ N.comap e.toMonoidHom := by
        change e (e.symm b) ∈ N; rwa [e.apply_symm_apply]
      rw [hb, Subgroup.mem_bot] at hm
      rw [Subgroup.mem_bot, ← e.apply_symm_apply b, hm, map_one]
    · right; rw [eq_top_iff]; intro b _
      have hm : e.symm b ∈ N.comap e.toMonoidHom := by rw [ht]; trivial
      change e (e.symm b) ∈ N at hm
      rwa [e.apply_symm_apply] at hm

private lemma continuous_quotientMulEquivOfEq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N₁ N₂ : Subgroup G} [h₁ : N₁.Normal] [h₂ : N₂.Normal] (h : N₁ = N₂) :
    Continuous (QuotientGroup.quotientMulEquivOfEq h) ∧
    Continuous (QuotientGroup.quotientMulEquivOfEq h).symm := by
  subst h
  have hsub : h₁ = h₂ := Subsingleton.elim h₁ h₂
  subst hsub
  refine ⟨?_, ?_⟩ <;>
    (convert continuous_id; ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; rfl)

/-- Universal central-quotient constructor: given `(G, L : IsCompactConnectedSimpleLieGroup G)` and
an irreducible carrier `C : CompactNonAbelianGaugeCarrier G d` whose representation kernel satisfies
`Nat.card (repKer C.rep) * F.centerOrder = L.quotientDatum.centerOrder`, builds
`IsCompactConnectedSimpleLieGroup (G ⧸ repKer C.rep)` with quotient datum
`F.toCentralQuotientDatum`. -/
def centralQuotientIsCompactConnectedSimpleLieGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    [T2Space (G ⧸ repKer C.rep)] [SecondCountableTopology (G ⧸ repKer C.rep)]
    [BorelSpace (G ⧸ repKer C.rep)]
    (F : CompactSimpleGaugeFamily)
    (hcard_eq : Nat.card (repKer C.rep) * F.centerOrder = L.quotientDatum.centerOrder)
    (hcard_pos : 0 < Nat.card (repKer C.rep)) :
    IsCompactConnectedSimpleLieGroup (G ⧸ repKer C.rep) := by
  let _ : ConnectedSpace G := L.connected
  have hker := repKer_le_center_of_simple L C
  have hcq := center_quotient_eq_map L.hCenter_finite (repKer C.rep) hker.1
  have hcent_card : Nat.card (Subgroup.center (G ⧸ repKer C.rep)) = F.centerOrder := by
    have h1 : Nat.card (Subgroup.center (G ⧸ repKer C.rep)) * Nat.card (repKer C.rep) =
        F.centerOrder * Nat.card (repKer C.rep) := by
      rw [hcq.2.1, L.hCenter_card, mul_comm F.centerOrder, hcard_eq]
    exact Nat.eq_of_mul_eq_mul_right hcard_pos h1
  exact
  { connected :=
      { toPreconnectedSpace := ⟨by
          rw [← (QuotientGroup.mk_surjective :
            Function.Surjective (QuotientGroup.mk : G → G ⧸ repKer C.rep)).range_eq]
          exact (isConnected_range continuous_quotient_mk').isPreconnected⟩
        toNonempty := ⟨1⟩ }
    repDim := d
    hrepDim := C.two_le_dim
    carrier := quotientCarrier_of_le_ker C (repKer C.rep) (fun n hn ↦
      (mem_repKer_iff C.rep n).mp hn)
    quotientDatum := F.toCentralQuotientDatum
    hCenter_finite := by
      have hpos : 1 ≤ F.centerOrder :=
        (central_quotient_lagrange_duality F.toCentralQuotientDatum).2.1
      let : Finite (Subgroup.center (G ⧸ repKer C.rep)) :=
        Nat.finite_of_card_ne_zero (by omega)
      exact Set.toFinite _
    hCenter_card := hcent_card
    hClosedNormal_dichotomy := fun K hK hK_cl ↦ by
      let π := QuotientGroup.mk' (repKer C.rep)
      let N : Subgroup G := K.comap π
      have hN_norm : N.Normal := hK.comap π
      have hN_cl : IsClosed (N : Set G) := hK_cl.preimage continuous_quotient_mk'
      rcases L.hClosedNormal_dichotomy N hN_norm hN_cl with htop | hle
      · left
        rw [eq_top_iff]
        intro q _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hg : g ∈ N := by rw [htop]; trivial
        exact hg
      · right
        intro q hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hcq.1]
        exact ⟨g, hle hq, rfl⟩
    hAdjointSimple := by
      obtain ⟨eadj⟩ := hcq.2.2
      exact isSimpleGroup_of_equiv eadj.symm L.hAdjointSimple }

/-- Universal faithful carrier on `G ⧸ repKer C.rep`: because `repKer C.rep` is the exact kernel of
`C.rep`, the descended quotient representation is automatically injective. -/
def centralQuotientFaithfulGaugeCarrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    [T2Space (G ⧸ repKer C.rep)] [SecondCountableTopology (G ⧸ repKer C.rep)]
    [BorelSpace (G ⧸ repKer C.rep)]
    (F : CompactSimpleGaugeFamily)
    (hcard_eq : Nat.card (repKer C.rep) * F.centerOrder = L.quotientDatum.centerOrder)
    (hcard_pos : 0 < Nat.card (repKer C.rep)) :
    FaithfulGaugeCarrier (G ⧸ repKer C.rep) d :=
  FaithfulGaugeCarrier.ofSimpleLieGroup
    (centralQuotientIsCompactConnectedSimpleLieGroup L C F hcard_eq hcard_pos)
    (quotientContUnitaryRep_injective_of_eq_ker C.rep (repKer C.rep)
      (fun n hn ↦ (mem_repKer_iff C.rep n).mp hn)
      (fun g hg ↦ (mem_repKer_iff C.rep g).mpr hg))

/-- Transports `IsCompactConnectedSimpleLieGroup` along any topological group isomorphism `e : G₁ ≃*
  G₂`
whose forward and inverse maps are continuous. -/
def transportSimpleLieGroupOfMulEquiv
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (L₁ : IsCompactConnectedSimpleLieGroup G₁)
    (e : G₁ ≃* G₂) (hcont_fwd : Continuous e) (hcont_inv : Continuous e.symm) :
    IsCompactConnectedSimpleLieGroup G₂ where
  connected := by
    have : ConnectedSpace G₁ := L₁.connected
    exact e.surjective.connectedSpace hcont_fwd
  repDim := L₁.repDim
  hrepDim := L₁.hrepDim
  carrier :=
    { rep :=
        { ρ := fun q ↦ L₁.carrier.rep.ρ (e.symm q)
          ρ_one := by rw [map_one, L₁.carrier.rep.ρ_one]
          ρ_mul := fun a b ↦ by rw [map_mul, L₁.carrier.rep.ρ_mul]
          ρ_unitary := fun q ↦ L₁.carrier.rep.ρ_unitary (e.symm q)
          ρ_cont := fun i j ↦ (L₁.carrier.rep.ρ_cont i j).comp hcont_inv }
      two_le_dim := L₁.hrepDim
      subspace_irred := ⟨L₁.carrier.subspace_irred.1,
        fun W hW ↦ L₁.carrier.subspace_irred.2 W fun q v hv ↦ by simpa using hW (e q) v hv⟩ }
  quotientDatum := L₁.quotientDatum
  hCenter_finite := by
    have hcent_map : Subgroup.center G₂ = (Subgroup.center G₁).map e.toMonoidHom := by
      ext q; rw [Subgroup.mem_center_iff, Subgroup.mem_map]
      constructor
      · intro hq
        refine ⟨e.symm q, Subgroup.mem_center_iff.mpr fun r ↦ ?_, e.apply_symm_apply q⟩
        exact e.injective (by simpa [map_mul] using hq (e r))
      · rintro ⟨r, hr, rfl⟩ s
        simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hr (e.symm s))
    rw [hcent_map]
    have : Finite (Subgroup.center G₁) := L₁.hCenter_finite
    exact (Set.toFinite (Subgroup.center G₁ : Set G₁)).image e
  hCenter_card := by
    let ec : Subgroup.center G₁ ≃ Subgroup.center G₂ :=
      { toFun := fun z ↦ ⟨e z.1, Subgroup.mem_center_iff.mpr fun s ↦ by
          simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp z.2 (e.symm s))⟩
        invFun := fun w ↦ ⟨e.symm w.1, Subgroup.mem_center_iff.mpr fun r ↦
          e.injective (by simpa [map_mul] using Subgroup.mem_center_iff.mp w.2 (e r))⟩
        left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
    rw [← Nat.card_congr ec]
    exact L₁.hCenter_card
  hClosedNormal_dichotomy := fun K hK hK_cl ↦ by
    let K' := K.comap e.toMonoidHom
    have hK'_norm : K'.Normal := hK.comap e.toMonoidHom
    have hK'_cl : IsClosed (K' : Set G₁) := hK_cl.preimage hcont_fwd
    rcases L₁.hClosedNormal_dichotomy K' hK'_norm hK'_cl with ht | hle
    · left; rw [eq_top_iff]; intro q _
      have hm : e.symm q ∈ K' := by rw [ht]; trivial
      change e (e.symm q) ∈ K at hm; rwa [e.apply_symm_apply] at hm
    · right; intro q hq
      have hm : e.symm q ∈ Subgroup.center G₁ :=
        hle (by change e (e.symm q) ∈ K; rwa [e.apply_symm_apply])
      rw [Subgroup.mem_center_iff]
      intro s
      simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hm (e.symm s))
  hAdjointSimple := by
    have hcent_map : (Subgroup.center G₁).map e.toMonoidHom = Subgroup.center G₂ := by
      ext q; rw [Subgroup.mem_map, Subgroup.mem_center_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩ s
        simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hr (e.symm s))
      · intro hq
        refine ⟨e.symm q, Subgroup.mem_center_iff.mpr fun r ↦ ?_, e.apply_symm_apply q⟩
        exact e.injective (by simpa [map_mul] using hq (e r))
    have heq_adj := QuotientGroup.congr _ _ e hcent_map
    exact isSimpleGroup_of_equiv heq_adj L₁.hAdjointSimple

/-! ### 1b. General Banach Commutator-Product Normal-Subgroup Dichotomy for Matrix Subgroups -/

private lemma projLie_add {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    projLie H hClosed (A + B) = projLie H hClosed A + projLie H hClosed B := by
  refine frobOrth_unique (lieTangent H hClosed)
    (projLie_mem H hClosed (A + B)) (projLie_orth H hClosed (A + B))
    ((lieTangent H hClosed).add_mem (projLie_mem H hClosed A) (projLie_mem H hClosed B)) ?_
  intro X hX
  have heq : (A + B) - (projLie H hClosed A + projLie H hClosed B) =
      (A - projLie H hClosed A) + (B - projLie H hClosed B) := by ext i j; simp; ring
  rw [heq, frobInner_add_right, projLie_orth H hClosed A X hX,
    projLie_orth H hClosed B X hX, add_zero]

private lemma projLie_smul {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    projLie H hClosed (r • A) = r • projLie H hClosed A := by
  refine frobOrth_unique (lieTangent H hClosed)
    (projLie_mem H hClosed (r • A)) (projLie_orth H hClosed (r • A))
    ((lieTangent H hClosed).smul_mem r (projLie_mem H hClosed A)) ?_
  intro X hX
  have heq : r • A - r • projLie H hClosed A = r • (A - projLie H hClosed A) :=
    (smul_sub r A _).symm
  rw [heq, frobInner_smul_right, projLie_orth H hClosed A X hX, mul_zero]

private def projLieLin {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] lieTangent H hClosed where
  toFun Y := ⟨projLie H hClosed Y, projLie_mem H hClosed Y⟩
  map_add' A B := Subtype.ext (projLie_add H hClosed A B)
  map_smul' r A := Subtype.ext (projLie_smul H hClosed r A)

private lemma projLie_id_of_mem {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : P ∈ lieTangent H hClosed) :
    projLie H hClosed P = P := by
  have horth := projLie_orth H hClosed P (P - projLie H hClosed P)
    ((lieTangent H hClosed).sub_mem hP (projLie_mem H hClosed P))
  rw [frobInner_self_eq_frobNorm_sq] at horth
  exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))).symm

private lemma exists_projLie_injective_radius_general {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ u₁ u₂ : H,
      frobNorm (u₁.1.1 - 1) < δ₁ → frobNorm (u₂.1.1 - 1) < δ₁ →
      projLie H hClosed (u₁.1.1 - 1) = projLie H hClosed (u₂.1.1 - 1) →
      u₁ = u₂ := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ := exists_ball_subset_exp_lieTangent H hClosed
  refine ⟨min (δ₀ / 4) (1 / 40), lt_min (by positivity) (by norm_num),
    fun u₁ u₂ hu₁ hu₂ hproj ↦ ?_⟩
  let δ₁ := min (δ₀ / 4) (1 / 40)
  have hδ₁_lt_δ₀ : 2 * δ₁ < δ₀ := by
    have hle : δ₁ ≤ δ₀ / 4 := min_le_left _ _
    linarith
  have hδ₁_le : δ₁ ≤ 1 / 40 := min_le_right _ _
  let w : H := u₁ * u₂⁻¹
  have hw_diff : w.1.1 - 1 = (u₁.1.1 - u₂.1.1) * (u₂⁻¹).1 := by
    have hmul : u₂.1.1 * (u₂⁻¹).1.1 = 1 := by change (u₂ * u₂⁻¹).1.1 = 1; simp
    calc w.1.1 - 1 = u₁.1.1 * (u₂⁻¹).1.1 - u₂.1.1 * (u₂⁻¹).1.1 := by rw [hmul]; rfl
      _ = (u₁.1.1 - u₂.1.1) * (u₂⁻¹).1 := by rw [Matrix.sub_mul]
  have hw_norm : frobNorm (w.1.1 - 1) < 2 * δ₁ := by
    rw [hw_diff, frobNorm_unitary_mul_right _ (u₂⁻¹).1]
    have htri : u₁.1.1 - u₂.1.1 = (u₁.1.1 - 1) - (u₂.1.1 - 1) := by ext i j; simp
    rw [htri]
    linarith [frobNorm_sub_le (u₁.1.1 - 1) (u₂.1.1 - 1)]
  obtain ⟨P, hP_mem, hP_le, hw_exp⟩ := hsurj w.1 w.2 (hw_norm.trans hδ₁_lt_δ₀)
  have hP_tenth : frobNorm P ≤ 1 / 10 := by linarith
  have hexp_rem : frobNorm (NormedSpace.exp P - 1 - P) ≤ 2 * frobNorm P ^ 2 := by
    have hr := exp_sub_one_sub_self_bound P
    have hexp2 : Real.exp (frobNorm P) ≤ 2 := by
      have h1 : Real.exp (-(frobNorm P)) ≥ 1 - frobNorm P := by
        linarith [Real.add_one_le_exp (-(frobNorm P))]
      have hmul : Real.exp (frobNorm P) * (1 - frobNorm P) ≤ 1 := by
        calc Real.exp (frobNorm P) * (1 - frobNorm P)
            ≤ Real.exp (frobNorm P) * Real.exp (-(frobNorm P)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (frobNorm P)]
    calc frobNorm (NormedSpace.exp P - 1 - P)
        ≤ frobNorm P ^ 2 * Real.exp (frobNorm P) := hr
      _ ≤ frobNorm P ^ 2 * 2 := mul_le_mul_of_nonneg_left hexp2 (sq_nonneg _)
      _ = 2 * frobNorm P ^ 2 := by ring
  have hexp_sub1 : frobNorm (NormedSpace.exp P - 1) ≤ 2 * frobNorm P := by
    have hid : NormedSpace.exp P - 1 = P + (NormedSpace.exp P - 1 - P) := by ext i j; simp
    rw [hid]
    have htri := frobNorm_add_le P (NormedSpace.exp P - 1 - P)
    nlinarith [frobNorm_nonneg P]
  have hu_diff : u₁.1.1 - u₂.1.1 =
      P + ((NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := by
    have hw_val : w.1.1 = NormedSpace.exp P := congrArg Subtype.val hw_exp
    have hu₁_eq : u₁.1.1 = w.1.1 * u₂.1.1 := by
      change u₁.1.1 = (u₁ * u₂⁻¹ * u₂).1.1
      rw [inv_mul_cancel_right]
    rw [hu₁_eq, hw_val, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hproj0 : projLie H hClosed (u₁.1.1 - u₂.1.1) = 0 := by
    have heq : u₁.1.1 - u₂.1.1 = (u₁.1.1 - 1) - (u₂.1.1 - 1) := by ext i j; simp
    rw [heq, projLie_sub, hproj, sub_self]
  have hprojP : projLie H hClosed P = P := projLie_id_of_mem H hClosed hP_mem
  let R := (NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)
  have hP_eq_neg_proj : P = -projLie H hClosed R := by
    have hsub : projLie H hClosed (u₁.1.1 - u₂.1.1) - projLie H hClosed R =
        projLie H hClosed P := by
      rw [← projLie_sub, show (u₁.1.1 - u₂.1.1) - R = P by rw [hu_diff]; dsimp [R]; abel]
    rw [hproj0, zero_sub, hprojP] at hsub
    exact hsub.symm
  have hP_bound : frobNorm P ≤ (1 / 2 : ℝ) * frobNorm P := by
    have hn1 : frobNorm P = frobNorm (projLie H hClosed R) := by
      conv_lhs => rw [hP_eq_neg_proj, frobNorm_neg]
    have hn2 : frobNorm (projLie H hClosed R) ≤ frobNorm R := projLie_frobNorm_le H hClosed R
    have hn3 : frobNorm R ≤ frobNorm (NormedSpace.exp P - 1 - P) +
        frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := frobNorm_add_le _ _
    have hn4 : frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1)) ≤ (2 * frobNorm P) * δ₁ := by
      calc frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1))
          ≤ frobNorm (NormedSpace.exp P - 1) * frobNorm (u₂.1.1 - 1) := frobNorm_mul_le _ _
        _ ≤ (2 * frobNorm P) * δ₁ :=
            mul_le_mul hexp_sub1 hu₂.le (frobNorm_nonneg _) (by linarith [frobNorm_nonneg P])
    nlinarith [frobNorm_nonneg P]
  have hP0 : P = 0 := frobNorm_eq_zero.mp (by linarith [frobNorm_nonneg P])
  have hw1 : w = 1 := by
    apply Subtype.ext; apply Subtype.ext
    have hw_val : w.1.1 = NormedSpace.exp P := congrArg Subtype.val hw_exp
    rw [hw_val, hP0, NormedSpace.exp_zero]; rfl
  exact mul_inv_eq_one.mp hw1

private lemma single_factor_lip_bounds_general {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1) (hB : frobNorm B ≤ 1)
    {ρ s t : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 20) (hs : |s| ≤ ρ) (ht : |t| ≤ ρ) :
    frobNorm (NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) -
        NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B))) ≤ 4 * |s - t| ∧
      frobNorm (NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1) ≤ 4 * |s| ∧
      frobNorm ((NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1 - s • (A - B)) -
        (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B)) - 1 - t • (A - B))) ≤
        16 * ρ * |s - t| := by
  have hsA_tenth : frobNorm (s • A) ≤ 1 / 10 := by
    rw [frobNorm_smul]; nlinarith [abs_nonneg s, frobNorm_nonneg A]
  have htA_tenth : frobNorm (t • A) ≤ 1 / 10 := by
    rw [frobNorm_smul]; nlinarith [abs_nonneg t, frobNorm_nonneg A]
  have hsB_tenth : frobNorm (-(s • B)) ≤ 1 / 10 := by
    rw [frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg s, frobNorm_nonneg B]
  have htB_tenth : frobNorm (-(t • B)) ≤ 1 / 10 := by
    rw [frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg t, frobNorm_nonneg B]
  have h0_tenth : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 10 := by simp
  have hexp_le_two : ∀ {x : ℝ}, x ≤ 1 / 5 → Real.exp x ≤ 2 := fun {x} hx ↦ by
    have h1 : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
    have hmul : Real.exp x * (1 - x) ≤ 1 := by
      calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos x]
  have hdA : frobNorm (s • A - t • A) ≤ |s - t| := by
    rw [← sub_smul, frobNorm_smul]; nlinarith [abs_nonneg (s - t), frobNorm_nonneg A]
  have hdB : frobNorm (-(s • B) - -(t • B)) ≤ |s - t| := by
    have heq : -(s • B) - -(t • B) = -((s - t) • B) := by rw [sub_smul]; ext i j; simp; ring
    rw [heq, frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg (s - t), frobNorm_nonneg B]
  have hremA : frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) ≤
      4 * ρ * |s - t| := by
    have hr := exp_sub_exp_sub_linear_bound (s • A) (t • A)
    have hsum_n : frobNorm (s • A) + frobNorm (t • A) ≤ 2 * ρ := by
      rw [frobNorm_smul, frobNorm_smul]; nlinarith [abs_nonneg s, abs_nonneg t, frobNorm_nonneg A]
    have he2 : Real.exp (frobNorm (s • A) + frobNorm (t • A)) ≤ 2 := hexp_le_two (by linarith)
    calc frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A))
        ≤ (frobNorm (s • A) + frobNorm (t • A)) *
            Real.exp (frobNorm (s • A) + frobNorm (t • A)) * frobNorm (s • A - t • A) := hr
      _ ≤ (2 * ρ * 2) * |s - t| := by
          refine mul_le_mul ?_ hdA (frobNorm_nonneg _) (by positivity)
          exact mul_le_mul hsum_n he2 (Real.exp_pos _).le (by positivity)
      _ = 4 * ρ * |s - t| := by ring
  have hremB : frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) -
      (-(s • B) - -(t • B))) ≤ 4 * ρ * |s - t| := by
    have hr := exp_sub_exp_sub_linear_bound (-(s • B)) (-(t • B))
    have hsum_n : frobNorm (-(s • B)) + frobNorm (-(t • B)) ≤ 2 * ρ := by
      rw [frobNorm_neg, frobNorm_neg, frobNorm_smul, frobNorm_smul]
      nlinarith [abs_nonneg s, abs_nonneg t, frobNorm_nonneg B]
    have he2 : Real.exp (frobNorm (-(s • B)) + frobNorm (-(t • B))) ≤ 2 := hexp_le_two (by linarith)
    calc frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) -
          (-(s • B) - -(t • B)))
        ≤ (frobNorm (-(s • B)) + frobNorm (-(t • B))) *
            Real.exp (frobNorm (-(s • B)) + frobNorm (-(t • B))) *
            frobNorm (-(s • B) - -(t • B)) := hr
      _ ≤ (2 * ρ * 2) * |s - t| := by
          refine mul_le_mul ?_ hdB (frobNorm_nonneg _) (by positivity)
          exact mul_le_mul hsum_n he2 (Real.exp_pos _).le (by positivity)
      _ = 4 * ρ * |s - t| := by ring
  have hlipA : frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A)) ≤ (3 / 2 : ℝ) *
    |s - t| :=
    (exp_biLipschitz_tenth hsA_tenth htA_tenth).2.trans
      (mul_le_mul_of_nonneg_left hdA (by positivity))
  have hlipB : frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B))) ≤
      (3 / 2 : ℝ) * |s - t| :=
    (exp_biLipschitz_tenth hsB_tenth htB_tenth).2.trans
      (mul_le_mul_of_nonneg_left hdB (by positivity))
  have heA_s : frobNorm (NormedSpace.exp (s • A) - 1) ≤ (3 / 2 : ℝ) * |s| := by
    have h := (exp_biLipschitz_tenth hsA_tenth h0_tenth).2
    rw [NormedSpace.exp_zero, sub_zero, frobNorm_smul] at h
    nlinarith [abs_nonneg s, frobNorm_nonneg A]
  have heA_t : frobNorm (NormedSpace.exp (t • A) - 1) ≤ (3 / 2 : ℝ) * |t| := by
    have h := (exp_biLipschitz_tenth htA_tenth h0_tenth).2
    rw [NormedSpace.exp_zero, sub_zero, frobNorm_smul] at h
    nlinarith [abs_nonneg t, frobNorm_nonneg A]
  have heB_s : frobNorm (NormedSpace.exp (-(s • B)) - 1) ≤ (3 / 2 : ℝ) * |s| := by
    have h := (exp_biLipschitz_tenth hsB_tenth h0_tenth).2
    rw [NormedSpace.exp_zero, sub_zero, frobNorm_neg, frobNorm_smul] at h
    nlinarith [abs_nonneg s, frobNorm_nonneg B]
  let eAs := NormedSpace.exp (s • A) - 1
  let eAt := NormedSpace.exp (t • A) - 1
  let eBs := NormedSpace.exp (-(s • B)) - 1
  let eBt := NormedSpace.exp (-(t • B)) - 1
  have heA_diff : eAs - eAt = NormedSpace.exp (s • A) - NormedSpace.exp (t • A) := by
    dsimp [eAs, eAt]; ext i j; simp
  have heB_diff : eBs - eBt = NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) := by
    dsimp [eBs, eBt]; ext i j; simp
  have hprod_eq : ∀ (M N : Matrix (Fin d) (Fin d) ℂ),
      M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := fun M N ↦ by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hprod_cross : frobNorm (eAs * eBs - eAt * eBt) ≤ 6 * ρ * |s - t| := by
    have hgen : ∀ P Q R T : Matrix (Fin d) (Fin d) ℂ,
        P * R - Q * T = (P - Q) * R + Q * (R - T) := fun P Q R T ↦ by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hid : eAs * eBs - eAt * eBt = (eAs - eAt) * eBs + eAt * (eBs - eBt) :=
      hgen eAs eAt eBs eBt
    rw [hid]
    have hm1 := frobNorm_add_le ((eAs - eAt) * eBs) (eAt * (eBs - eBt))
    have hm2 : frobNorm ((eAs - eAt) * eBs) ≤ ((3 / 2 : ℝ) * |s - t|) * ((3 / 2 : ℝ) * ρ) :=
      (frobNorm_mul_le _ _).trans (mul_le_mul (by rwa [heA_diff]) (heB_s.trans (by linarith))
        (frobNorm_nonneg _) (by positivity))
    have hm3 : frobNorm (eAt * (eBs - eBt)) ≤ ((3 / 2 : ℝ) * ρ) * ((3 / 2 : ℝ) * |s - t|) :=
      (frobNorm_mul_le _ _).trans (mul_le_mul (heA_t.trans (by linarith)) (by rwa [heB_diff])
        (frobNorm_nonneg _) (by positivity))
    nlinarith [abs_nonneg (s - t)]
  refine ⟨?_, ?_, ?_⟩
  · have hid : NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) -
        NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B)) =
        (eAs - eAt) + (eBs - eBt) + (eAs * eBs - eAt * eBt) := by
      have h1 := hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))
      have h2 := hprod_eq (NormedSpace.exp (t • A)) (NormedSpace.exp (-(t • B)))
      ext i j
      have h1ij := congrFun (congrFun h1 i) j
      have h2ij := congrFun (congrFun h2 i) j
      dsimp only [eAs, eAt, eBs, eBt] at h1ij h2ij ⊢
      simp only [Matrix.sub_apply, Matrix.add_apply] at h1ij h2ij ⊢
      linear_combination h1ij - h2ij
    rw [hid]
    have ht1 := frobNorm_add_le ((eAs - eAt) + (eBs - eBt)) (eAs * eBs - eAt * eBt)
    have ht2 := frobNorm_add_le (eAs - eAt) (eBs - eBt)
    have hlipA' : frobNorm (eAs - eAt) ≤ (3 / 2 : ℝ) * |s - t| := by rwa [heA_diff]
    have hlipB' : frobNorm (eBs - eBt) ≤ (3 / 2 : ℝ) * |s - t| := by rwa [heB_diff]
    have hρ_st : 6 * ρ * |s - t| ≤ (3 / 10 : ℝ) * |s - t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (s - t))
    linarith [abs_nonneg (s - t)]
  · have hid : NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1 =
        eAs + eBs + eAs * eBs :=
      hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))
    rw [hid]
    have ht1 := frobNorm_add_le (eAs + eBs) (eAs * eBs)
    have ht2 := frobNorm_add_le eAs eBs
    have hm : frobNorm (eAs * eBs) ≤ ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ) :=
      (frobNorm_mul_le _ _).trans (mul_le_mul heA_s (heB_s.trans (by linarith))
        (frobNorm_nonneg _) (by linarith [abs_nonneg s]))
    have hρ_s : ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ) ≤ (9 / 80 : ℝ) * |s| := by
      have h1 : (3 / 2 : ℝ) * ρ ≤ 3 / 40 := by linarith
      calc ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ)
          ≤ ((3 / 2 : ℝ) * |s|) * (3 / 40) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (9 / 80 : ℝ) * |s| := by ring
    linarith [abs_nonneg s]
  · have hid : (NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1 - s • (A - B)) -
        (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B)) - 1 - t • (A - B)) =
        (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) +
          (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) - -(t • B))) +
          (eAs * eBs - eAt * eBt) := by
      have h1 := hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))
      have h2 := hprod_eq (NormedSpace.exp (t • A)) (NormedSpace.exp (-(t • B)))
      ext i j
      have h1ij := congrFun (congrFun h1 i) j
      have h2ij := congrFun (congrFun h2 i) j
      dsimp only [eAs, eAt, eBs, eBt] at h1ij h2ij ⊢
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul] at h1ij h2ij ⊢
      linear_combination h1ij - h2ij
    rw [hid]
    have ht1 := frobNorm_add_le
      ((NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) +
        (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) - -(t • B))))
      (eAs * eBs - eAt * eBt)
    have ht2 := frobNorm_add_le
      (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A))
      (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) - -(t • B)))
    have hnn : 0 ≤ ρ * |s - t| := mul_nonneg hρ0 (abs_nonneg (s - t))
    linarith

private lemma exists_lin_map_l1_le_frobNorm_general {d M : ℕ}
    (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin M → ℝ)) :
    ∃ C_L : ℝ, 1 ≤ C_L ∧
      ∀ A : Matrix (Fin d) (Fin d) ℂ, (∑ k : Fin M, |L A k|) ≤ C_L * frobNorm A := by
  let Ere : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ :=
    fun p q ↦ Matrix.of fun i j ↦ if i = p ∧ j = q then 1 else 0
  let Eim : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ :=
    fun p q ↦ Matrix.of fun i j ↦ if i = p ∧ j = q then Complex.I else 0
  have hexpand : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A = ∑ p : Fin d, ∑ q : Fin d, ((A p q).re • Ere p q + (A p q).im • Eim p q) := fun A ↦ by
    ext i j
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Ere, Eim, Matrix.of_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Complex.re_add_im]
      · intro q _ hqj; simp [hqj.symm]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro p _ hpi; exact Finset.sum_eq_zero fun q _ ↦ by simp [hpi.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  refine ⟨1 + ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin M, (|L (Ere p q) k| + |L (Eim p q) k|),
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)), fun A ↦ ?_⟩
  have hLA : L A = ∑ p : Fin d, ∑ q : Fin d, ((A p q).re • L (Ere p q) + (A p q).im •
    L (Eim p q)) := by
    conv_lhs => rw [hexpand A]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_add, map_smul, map_smul]
  have hre_le : ∀ p q : Fin d, |(A p q).re| ≤ frobNorm A := fun p q ↦
    (Complex.abs_re_le_norm (A p q)).trans (matrix_entry_norm_le_frobNorm A p q)
  have him_le : ∀ p q : Fin d, |(A p q).im| ≤ frobNorm A := fun p q ↦
    (Complex.abs_im_le_norm (A p q)).trans (matrix_entry_norm_le_frobNorm A p q)
  rw [hLA]
  calc (∑ k : Fin M, |(∑ p : Fin d, ∑ q : Fin d,
        ((A p q).re • L (Ere p q) + (A p q).im • L (Eim p q))) k|)
      ≤ ∑ k : Fin M, ∑ p : Fin d, ∑ q : Fin d,
          (|(A p q).re| * |L (Ere p q) k| + |(A p q).im| * |L (Eim p q) k|) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        simpa [abs_mul] using abs_add_le ((A p q).re * L (Ere p q) k) ((A p q).im * L (Eim p q) k)
    _ ≤ ∑ k : Fin M, ∑ p : Fin d, ∑ q : Fin d,
          frobNorm A * (|L (Ere p q) k| + |L (Eim p q) k|) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
          ?_
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hre_le p q) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (him_le p q) (abs_nonneg _))
    _ = (∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin M, (|L (Ere p q) k| + |L (Eim p q) k|)) * frobNorm A :=
        by
        rw [Finset.sum_comm]
        have hswap : (∑ p : Fin d, ∑ k : Fin M, ∑ q : Fin d,
            frobNorm A * (|L (Ere p q) k| + |L (Eim p q) k|)) =
            ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin M,
              frobNorm A * (|L (Ere p q) k| + |L (Eim p q) k|) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        rw [hswap]
        simp_rw [← Finset.mul_sum]
        ring
    _ ≤ (1 + ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin M, (|L (Ere p q) k| + |L (Eim p q) k|)) *
        frobNorm A :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (frobNorm_nonneg A)

/-- Step 1 of `closedMatrixSubgroup_normal_dichotomy`: a non-central `g₀ ∈ H` moves some
`X₀ ∈ lieTangent H` under conjugation. -/
private lemma exists_lieTangent_moved_of_not_mem_center {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [ConnectedSpace H]
    (g₀ : H) (hg₀_notZ : g₀ ∉ Subgroup.center H) :
    ∃ X₀ ∈ lieTangent H hClosed, X₀ - g₀.1.1 * X₀ * g₀.1.1ᴴ ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hg₀_notZ
  let C₀ : Subgroup H :=
    { carrier := {h | h * g₀ = g₀ * h}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) * g₀ = g₀ * (a * b)
        rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ * g₀ = g₀ * a⁻¹
        calc a⁻¹ * g₀ = a⁻¹ * (g₀ * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * g₀) * a⁻¹ := by rw [← ha]
          _ = g₀ * a⁻¹ := by group }
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ := exists_ball_subset_exp_lieTangent H hClosed
  have hnhds : (C₀ : Set H) ∈ 𝓝 (1 : H) := by
    let B : Set H := {h : H | frobNorm (h.1.1 - 1) < δ₀}
    have hB_open : IsOpen B :=
      isOpen_lt (continuous_frobNorm.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    have h1B : (1 : H) ∈ B := by
      change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) < δ₀
      simpa using hδ₀_pos
    refine Filter.mem_of_superset (hB_open.mem_nhds h1B) fun h hh ↦ ?_
    obtain ⟨P, hP, _, heq⟩ := hsurj h.1 h.2 hh
    have hconjP : g₀.1.1 * P * g₀.1.1ᴴ = P := (sub_eq_zero.mp (hall P hP)).symm
    have hexp_conj : g₀.1.1 * NormedSpace.exp P * g₀.1.1ᴴ = NormedSpace.exp P := by
      have hu : (unitOfUnitary g₀.1 : Matrix (Fin d) (Fin d) ℂ) * P *
          ((unitOfUnitary g₀.1)⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) = P := hconjP
      have he := Matrix.exp_units_conj (unitOfUnitary g₀.1) P
      rw [hu] at he
      exact he.symm
    change h * g₀ = g₀ * h
    apply Subtype.ext; apply Subtype.ext
    have hh_val : h.1.1 = NormedSpace.exp P := congrArg Subtype.val heq
    change h.1.1 * g₀.1.1 = g₀.1.1 * h.1.1
    rw [hh_val]
    have hg₀_unit : g₀.1.1ᴴ * g₀.1.1 = 1 := unitary_conjTranspose_mul_self g₀.1
    calc NormedSpace.exp P * g₀.1.1
        = (g₀.1.1 * NormedSpace.exp P * g₀.1.1ᴴ) * g₀.1.1 := by rw [hexp_conj]
      _ = g₀.1.1 * NormedSpace.exp P * (g₀.1.1ᴴ * g₀.1.1) := by simp only [Matrix.mul_assoc]
      _ = g₀.1.1 * NormedSpace.exp P := by rw [hg₀_unit, Matrix.mul_one]
  have hcl_top := subgroup_closure_eq_top_of_mem_nhds_one hnhds
  rw [Subgroup.closure_eq] at hcl_top
  rw [Subgroup.mem_center_iff]
  intro h
  have hhC : h ∈ C₀ := by rw [hcl_top]; trivial
  exact hhC

/-- Step 2 of `closedMatrixSubgroup_normal_dichotomy`: the span of the conjugation differences
`X - n X nᴴ` (`n ∈ N`, `X ∈ 𝔤`) is a non-zero ideal of the simple `𝔤`, hence equals `𝔤`. -/
private lemma span_conj_diff_eq_lieTangent {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (hSimple : ∀ (I : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      I ≤ lieTangent H hClosed →
      (∀ X ∈ lieTangent H hClosed, ∀ Y ∈ I, X * Y - Y * X ∈ I) →
      I = ⊥ ∨ I = lieTangent H hClosed)
    (N : Subgroup H) (hN : N.Normal) {g₀ : H} (hg₀_mem : g₀ ∈ N)
    {X₀ : Matrix (Fin d) (Fin d) ℂ} (hX₀_mem : X₀ ∈ lieTangent H hClosed)
    (hX₀_ne : X₀ - g₀.1.1 * X₀ * g₀.1.1ᴴ ≠ 0) :
    Submodule.span ℝ {W : Matrix (Fin d) (Fin d) ℂ |
      ∃ n : H, n ∈ N ∧ ∃ X ∈ lieTangent H hClosed, W = X - n.1.1 * X * n.1.1ᴴ} =
      lieTangent H hClosed := by
  let 𝔤 := lieTangent H hClosed
  let S_gen : Set (Matrix (Fin d) (Fin d) ℂ) :=
    {W | ∃ n : H, n ∈ N ∧ ∃ X ∈ 𝔤, W = X - n.1.1 * X * n.1.1ᴴ}
  let I_N : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) := Submodule.span ℝ S_gen
  have hS_le : S_gen ⊆ (𝔤 : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    rintro _ ⟨n, _, X, hX, rfl⟩
    exact 𝔤.sub_mem hX (lieTangent_ad_mem n.2 hX)
  have hIN_le : I_N ≤ 𝔤 := Submodule.span_le.mpr hS_le
  have hIN_cl : IsClosed (I_N : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    I_N.closed_of_finiteDimensional
  have hIN_ideal : ∀ Y ∈ 𝔤, ∀ W ∈ I_N, Y * W - W * Y ∈ I_N := by
    intro Y hY W hW
    refine Submodule.span_induction (p := fun A _ ↦ Y * A - A * Y ∈ I_N)
      ?_ (by simp)
      (fun A B _ _ hA hB ↦ by
        have heq : Y * (A + B) - (A + B) * Y = (Y * A - A * Y) + (Y * B - B * Y) := by
          rw [Matrix.mul_add, Matrix.add_mul]; abel
        rw [heq]; exact I_N.add_mem hA hB)
      (fun r A _ hA ↦ by
        have heq : Y * (r • A) - (r • A) * Y = r • (Y * A - A * Y) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
        rw [heq]; exact I_N.smul_mem r hA) hW
    rintro _ ⟨n, hn, X, hX, rfl⟩
    let W₀ := X - n.1.1 * X * n.1.1ᴴ
    have hseq_mem : ∀ k : ℕ,
        (1 / (k + 1 : ℝ) : ℝ)⁻¹ •
          ((NormedSpace.exp ((1 / (k + 1 : ℝ)) • Y) * W₀) *
            NormedSpace.exp (-((1 / (k + 1 : ℝ)) • Y)) - W₀) ∈ I_N := by
      intro k
      let s : ℝ := 1 / (k + 1 : ℝ)
      let uk : H := ⟨expUnitary (s • Y) (skew_real_smul s hY.1), hY.2 s⟩
      let nk' : H := uk * n * uk⁻¹
      have hnk' : nk' ∈ N := hN.conj_mem n hn uk
      have huk_val : uk.1.1 = NormedSpace.exp (s • Y) := rfl
      have huk_H : uk.1.1ᴴ = NormedSpace.exp (-(s • Y)) := by
        have hl : uk.1.1ᴴ * uk.1.1 = 1 := unitary_conjTranspose_mul_self uk.1
        have hexp : NormedSpace.exp (s • Y) * NormedSpace.exp (-(s • Y)) = 1 := by
          have hc : Commute (s • Y) (-(s • Y)) := by
            change (s • Y) * -(s • Y) = -(s • Y) * (s • Y); simp
          rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
        calc uk.1.1ᴴ = uk.1.1ᴴ * (NormedSpace.exp (s • Y) * NormedSpace.exp (-(s • Y))) := by
              rw [hexp, Matrix.mul_one]
          _ = (uk.1.1ᴴ * uk.1.1) * NormedSpace.exp (-(s • Y)) := by
              rw [← huk_val, ← Matrix.mul_assoc]
          _ = NormedSpace.exp (-(s • Y)) := by rw [hl, Matrix.one_mul]
      have hmul_eq : nk'.1.1 * uk.1.1 = uk.1.1 * n.1.1 := by
        have hm : nk' * uk = uk * n := by dsimp [nk']; group
        exact congrArg (fun g : H ↦ g.1.1) hm
      have hmul_H : uk.1.1ᴴ * nk'.1.1ᴴ = n.1.1ᴴ * uk.1.1ᴴ := by
        have h := congrArg Matrix.conjTranspose hmul_eq
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
      have hconj_W₀ : (NormedSpace.exp (s • Y) * W₀) * NormedSpace.exp (-(s • Y)) =
          (uk.1.1 * X * uk.1.1ᴴ) - nk'.1.1 * (uk.1.1 * X * uk.1.1ᴴ) * nk'.1.1ᴴ := by
        rw [← huk_val, ← huk_H]
        dsimp only [W₀]
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        calc uk.1.1 * (n.1.1 * X * n.1.1ᴴ) * uk.1.1ᴴ
            = (uk.1.1 * n.1.1) * X * (n.1.1ᴴ * uk.1.1ᴴ) := by simp only [Matrix.mul_assoc]
          _ = (nk'.1.1 * uk.1.1) * X * (uk.1.1ᴴ * nk'.1.1ᴴ) := by rw [← hmul_eq, ← hmul_H]
          _ = nk'.1.1 * (uk.1.1 * X * uk.1.1ᴴ) * nk'.1.1ᴴ := by simp only [Matrix.mul_assoc]
      rw [hconj_W₀]
      have huX_mem : uk.1.1 * X * uk.1.1ᴴ ∈ 𝔤 := lieTangent_ad_mem uk.2 hX
      exact I_N.smul_mem _ (I_N.sub_mem
        (Submodule.subset_span ⟨nk', hnk', uk.1.1 * X * uk.1.1ᴴ, huX_mem, rfl⟩)
        (Submodule.subset_span ⟨n, hn, X, hX, rfl⟩))
    let K_bd : ℝ := frobNorm Y ^ 2 * frobNorm W₀ +
      frobNorm Y ^ 2 * Real.exp (frobNorm Y) * frobNorm W₀ *
        (1 + frobNorm Y * (1 + frobNorm Y * Real.exp (frobNorm Y))) +
      (1 + frobNorm Y) * frobNorm W₀ * (frobNorm Y ^ 2 * Real.exp (frobNorm Y))
    have hK_nn : 0 ≤ K_bd := by
      have := frobNorm_nonneg Y; have := frobNorm_nonneg W₀; positivity
    have htend_norm : Tendsto (fun k : ℕ ↦
        frobNorm ((1 / (k + 1 : ℝ) : ℝ)⁻¹ •
          ((NormedSpace.exp ((1 / (k + 1 : ℝ)) • Y) * W₀) *
            NormedSpace.exp (-((1 / (k + 1 : ℝ)) • Y)) - W₀) - (Y * W₀ - W₀ * Y)))
        atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ,
          frobNorm ((1 / (k + 1 : ℝ) : ℝ)⁻¹ •
            ((NormedSpace.exp ((1 / (k + 1 : ℝ)) • Y) * W₀) *
              NormedSpace.exp (-((1 / (k + 1 : ℝ)) • Y)) - W₀) - (Y * W₀ - W₀ * Y)) ≤
          (1 / (k + 1 : ℝ)) * K_bd := by
        intro k
        let s : ℝ := 1 / (k + 1 : ℝ)
        have hs_pos : 0 < s := by dsimp [s]; positivity
        have hs_le1 : s ≤ 1 := by
          dsimp [s]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        have hid : s⁻¹ • ((NormedSpace.exp (s • Y) * W₀) * NormedSpace.exp (-(s • Y)) - W₀) -
            (Y * W₀ - W₀ * Y) =
            s⁻¹ • ((NormedSpace.exp (s • Y) * W₀) * NormedSpace.exp (-(s • Y)) - W₀ -
              s • (Y * W₀ - W₀ * Y)) := by
          have hgen : ∀ (c : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ), c ≠ 0 →
              c⁻¹ • P - Q = c⁻¹ • (P - c • Q) := fun c P Q hc ↦ by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact hgen s _ _ hs_pos.ne'
        change frobNorm (s⁻¹ • ((NormedSpace.exp (s • Y) * W₀) * NormedSpace.exp (-(s •
          Y)) - W₀) -
            (Y * W₀ - W₀ * Y)) ≤ s * K_bd
        rw [hid, frobNorm_smul, abs_of_pos (inv_pos.mpr hs_pos)]
        have had := ad_exp_sub_commutator_bound Y W₀ hs_pos.le hs_le1
        calc s⁻¹ * frobNorm ((NormedSpace.exp (s • Y) * W₀) * NormedSpace.exp (-(s • Y)) - W₀ -
              s • (Y * W₀ - W₀ * Y))
            ≤ s⁻¹ * (s ^ 2 * K_bd) := mul_le_mul_of_nonneg_left had (inv_nonneg.mpr hs_pos.le)
          _ = s * K_bd := by field_simp [hs_pos.ne']
      have hzero : Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ)) * K_bd) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K_bd
      exact squeeze_zero (fun _ ↦ frobNorm_nonneg _) hbound hzero
    exact hIN_cl.mem_of_tendsto (tendsto_matrix_of_tendsto_frobNorm htend_norm)
      (Filter.Eventually.of_forall hseq_mem)
  have hIN_ne_bot : I_N ≠ ⊥ := by
    intro hb
    have hm : X₀ - g₀.1.1 * X₀ * g₀.1.1ᴴ ∈ I_N :=
      Submodule.subset_span ⟨g₀, hg₀_mem, X₀, hX₀_mem, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    exact hX₀_ne hm
  exact (hSimple I_N hIN_le hIN_ideal).resolve_left hIN_ne_bot

/-- Step 5 of `closedMatrixSubgroup_normal_dichotomy`: a Banach fixed-point argument on
`projLie` shows that a normal subgroup containing a commutator chart around `1` is a
neighbourhood of `1 ∈ H`. -/
private lemma nhds_one_mem_of_commutator_chart {d M : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (N : Subgroup H) (prodG : (Fin M → ℝ) → H)
    (remM : (Fin M → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (L_inv : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin M → ℝ)) {C_L : ℝ} (hCL_ge1 : 1 ≤ C_L)
    (hCL_bound : ∀ A : Matrix (Fin d) (Fin d) ℂ, (∑ k : Fin M, |L_inv A k|) ≤ C_L * frobNorm A)
    (hprod_mem : ∀ c, prodG c ∈ N) (hrem_zero : remM 0 = 0)
    (hprod_lip : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 → ∀ (c c' : Fin M → ℝ),
      (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
      frobNorm ((prodG c').1.1 - 1) ≤ 4 * (M : ℝ) * ρ ∧
      frobNorm (remM c - remM c') ≤
        (32 * (M : ℝ) + 16 * (M : ℝ) ^ 2) * ρ * ∑ k : Fin M, |c k - c' k|)
    (hdecomp : ∀ P ∈ lieTangent H hClosed, (prodG (L_inv P)).1.1 - 1 - remM (L_inv P) = P) :
    (N : Set H) ∈ 𝓝 (1 : H) := by
  let 𝔤 := lieTangent H hClosed
  obtain ⟨δ₁, hδ₁_pos, hinj_proj⟩ := exists_projLie_injective_radius_general H hClosed
  have hCL_pos : 0 < C_L := by linarith
  let K_lip : ℝ := 32 * (M : ℝ) + 16 * (M : ℝ) ^ 2 + 1
  have hKlip_pos : 0 < K_lip := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; dsimp [K_lip]; positivity
  let D_rad : ℝ := 4 * (M : ℝ) + 1
  have hDrad_pos : 0 < D_rad := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; dsimp [D_rad]; positivity
  let ρ : ℝ := min (1 / 20) (min (1 / (2 * K_lip * C_L)) (δ₁ / D_rad))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ_le20 : ρ ≤ 1 / 20 := min_le_left _ _
  have hρ_CL : K_lip * ρ * C_L ≤ 1 / 2 := by
    have hle : ρ ≤ 1 / (2 * K_lip * C_L) := (min_le_right _ _).trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hKlip_pos.le) hCL_pos.le
    have hval : K_lip * (1 / (2 * K_lip * C_L)) * C_L = 1 / 2 := by
      field_simp [hKlip_pos.ne', hCL_pos.ne']
    rwa [hval] at hm
  have hρ_δ₁ : 4 * (M : ℝ) * ρ < δ₁ := by
    have hle : ρ ≤ δ₁ / D_rad := (min_le_right _ _).trans (min_le_right _ _)
    have hm : D_rad * ρ ≤ δ₁ := by
      have h1 := mul_le_mul_of_nonneg_left hle hDrad_pos.le
      rwa [mul_div_cancel₀ δ₁ hDrad_pos.ne'] at h1
    have hlt : 4 * (M : ℝ) * ρ < D_rad * ρ := by dsimp [D_rad]; linarith
    exact hlt.trans_le hm
  let r_target : ℝ := min (ρ / (2 * C_L)) δ₁
  have hr_pos : 0 < r_target := lt_min (div_pos hρ_pos (by positivity)) hδ₁_pos
  have hball_in_N : ∀ h : H, frobNorm (h.1.1 - 1) < r_target → h ∈ N := by
    intro h hh_lt
    let Z := projLie H hClosed (h.1.1 - 1)
    have hZ_mem : Z ∈ 𝔤 := projLie_mem H hClosed _
    have hZ_norm : frobNorm Z ≤ ρ / (2 * C_L) :=
      (projLie_frobNorm_le H hClosed _).trans (hh_lt.le.trans (min_le_left _ _))
    let F_rem : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
      fun P ↦ projLie H hClosed (remM (L_inv P))
    have hFrem_zero : F_rem 0 = 0 := by
      dsimp only [F_rem]; rw [map_zero, hrem_zero, projLie_zero]
    have hFrem_lip : ∀ P₁ P₂ : Matrix (Fin d) (Fin d) ℂ,
        frobNorm P₁ ≤ ρ / C_L → frobNorm P₂ ≤ ρ / C_L →
        frobNorm (F_rem P₁ - F_rem P₂) ≤ (1 / 2 : ℝ) * frobNorm (P₁ - P₂) := by
      intro P₁ P₂ hP₁ hP₂
      have hc₁ : ∀ k, |L_inv P₁ k| ≤ ρ := fun k ↦ by
        have h1 : |L_inv P₁ k| ≤ ∑ j : Fin M, |L_inv P₁ j| :=
          Finset.single_le_sum (f := fun j : Fin M ↦ |L_inv P₁ j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
        have h2 : C_L * frobNorm P₁ ≤ ρ := by
          calc C_L * frobNorm P₁ ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP₁ hCL_pos.le
            _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
        exact h1.trans ((hCL_bound P₁).trans h2)
      have hc₂ : ∀ k, |L_inv P₂ k| ≤ ρ := fun k ↦ by
        have h1 : |L_inv P₂ k| ≤ ∑ j : Fin M, |L_inv P₂ j| :=
          Finset.single_le_sum (f := fun j : Fin M ↦ |L_inv P₂ j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
        have h2 : C_L * frobNorm P₂ ≤ ρ := by
          calc C_L * frobNorm P₂ ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP₂ hCL_pos.le
            _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
        exact h1.trans ((hCL_bound P₂).trans h2)
      have hrem_lip := (hprod_lip hρ_pos.le hρ_le20 (L_inv P₁) (L_inv P₂) hc₁ hc₂).2
      have hsub_Linv : (∑ k : Fin M, |L_inv P₁ k - L_inv P₂ k|) ≤ C_L * frobNorm (P₁ - P₂) := by
        have heq : ∀ k, L_inv P₁ k - L_inv P₂ k = L_inv (P₁ - P₂) k := fun k ↦ by
          rw [map_sub]; rfl
        simp_rw [heq]; exact hCL_bound (P₁ - P₂)
      have hcoef : 32 * (M : ℝ) + 16 * (M : ℝ) ^ 2 ≤ K_lip := by dsimp [K_lip]; linarith
      dsimp only [F_rem]
      rw [← projLie_sub]
      calc frobNorm (projLie H hClosed (remM (L_inv P₁) - remM (L_inv P₂)))
          ≤ frobNorm (remM (L_inv P₁) - remM (L_inv P₂)) :=
            projLie_frobNorm_le H hClosed _
        _ ≤ (32 * (M : ℝ) + 16 * (M : ℝ) ^ 2) * ρ *
              ∑ k : Fin M, |L_inv P₁ k - L_inv P₂ k| := hrem_lip
        _ ≤ K_lip * ρ * (C_L * frobNorm (P₁ - P₂)) := by
            refine mul_le_mul ?_ hsub_Linv (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by
              positivity)
            exact mul_le_mul_of_nonneg_right hcoef hρ_pos.le
        _ = (K_lip * ρ * C_L) * frobNorm (P₁ - P₂) := by ring
        _ ≤ (1 / 2 : ℝ) * frobNorm (P₁ - P₂) :=
            mul_le_mul_of_nonneg_right hρ_CL (frobNorm_nonneg _)
    let iter : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦ Nat.rec 0 (fun _ Pn ↦ Z - F_rem Pn) n
    have hiter0 : iter 0 = 0 := rfl
    have hiter_succ : ∀ n, iter (n + 1) = Z - F_rem (iter n) := fun _ ↦ rfl
    have hiter_mem : ∀ n, iter n ∈ 𝔤 := fun n ↦ by
      induction n with
      | zero => exact 𝔤.zero_mem
      | succ m _ => rw [hiter_succ]; exact 𝔤.sub_mem hZ_mem (projLie_mem H hClosed _)
    have hiter_ball : ∀ n, frobNorm (iter n) ≤ ρ / C_L := fun n ↦ by
      induction n with
      | zero => rw [hiter0, frobNorm_zero]; positivity
      | succ m ih =>
          rw [hiter_succ]
          have hlip := hFrem_lip (iter m) 0 ih (by rw [frobNorm_zero]; positivity)
          rw [hFrem_zero, sub_zero, sub_zero] at hlip
          have htri := frobNorm_sub_le Z (F_rem (iter m))
          have hhalf : ρ / (2 * C_L) = (1 / 2 : ℝ) * (ρ / C_L) := by ring
          linarith
    have hiter_step : ∀ n, frobNorm (iter (n + 1) - iter n) ≤ frobNorm Z * (1 / 2 : ℝ) ^ n :=
      fun n ↦ by
      induction n with
      | zero => rw [hiter_succ, hiter0, hFrem_zero, sub_zero, sub_zero, pow_zero, mul_one]
      | succ m ih =>
          have hdiff : iter (m + 2) - iter (m + 1) = F_rem (iter m) - F_rem (iter (m + 1)) := by
            rw [hiter_succ (m + 1), hiter_succ m]; ext i j; simp
          rw [hdiff]
          have hlip := hFrem_lip (iter m) (iter (m + 1)) (hiter_ball m) (hiter_ball (m + 1))
          rw [frobNorm_sub_rev (iter m) (iter (m + 1))] at hlip
          calc frobNorm (F_rem (iter m) - F_rem (iter (m + 1)))
              ≤ (1 / 2 : ℝ) * frobNorm (iter (m + 1) - iter m) := hlip
            _ ≤ (1 / 2 : ℝ) * (frobNorm Z * (1 / 2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
            _ = frobNorm Z * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    obtain ⟨P_star, hP_conv, hP_bound⟩ := cauchy_matrix_converges (frobNorm_nonneg Z) hiter_step
    rw [hiter0, sub_zero] at hP_bound
    have hP_mem : P_star ∈ 𝔤 :=
      (isClosed_lieTangent H hClosed).mem_of_tendsto hP_conv (Filter.Eventually.of_forall
        hiter_mem)
    have hP_ball : frobNorm P_star ≤ ρ / C_L := by
      have hhalf : 2 * (ρ / (2 * C_L)) = ρ / C_L := by field_simp [hCL_pos.ne']
      linarith
    have hFrem_tend : Tendsto (fun n ↦ F_rem (iter n)) atTop (𝓝 (F_rem P_star)) := by
      have hnorm0 : Tendsto (fun n ↦ frobNorm (iter n - P_star)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n ↦ iter n - P_star) atTop (𝓝 0) := by
          simpa using hP_conv.sub_const P_star
        have h0 : Tendsto (frobNorm ∘ fun n ↦ iter n - P_star) atTop (𝓝 (frobNorm 0)) :=
          (continuous_frobNorm.tendsto 0).comp hsub
        rw [frobNorm_zero] at h0
        exact h0.congr fun _ ↦ rfl
      have hhalf0 : Tendsto (fun n ↦ (1 / 2 : ℝ) * frobNorm (iter n - P_star)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hnorm0
      have hFnorm0 : Tendsto (fun n ↦ frobNorm (F_rem (iter n) - F_rem P_star)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ frobNorm_nonneg _)
          (fun n ↦ hFrem_lip (iter n) P_star (hiter_ball n) hP_ball) hhalf0
      exact tendsto_matrix_of_tendsto_frobNorm hFnorm0
    have hfixed : P_star = Z - F_rem P_star :=
      tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hP_conv)
        ((tendsto_const_nhds (x := Z)).sub hFrem_tend)
    let u_star : H := prodG (L_inv P_star)
    have hu_mem_N : u_star ∈ N := hprod_mem (L_inv P_star)
    have hc_star : ∀ k, |L_inv P_star k| ≤ ρ := fun k ↦ by
      have h1 : |L_inv P_star k| ≤ ∑ j : Fin M, |L_inv P_star j| :=
        Finset.single_le_sum (f := fun j : Fin M ↦ |L_inv P_star j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      have h2 : C_L * frobNorm P_star ≤ ρ := by
        calc C_L * frobNorm P_star ≤ C_L * (ρ / C_L) :=
               mul_le_mul_of_nonneg_left hP_ball hCL_pos.le
          _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
      exact h1.trans ((hCL_bound P_star).trans h2)
    have hu_norm : frobNorm (u_star.1.1 - 1) < δ₁ :=
      ((hprod_lip hρ_pos.le hρ_le20 (L_inv P_star) (L_inv P_star) hc_star
        hc_star).1).trans_lt hρ_δ₁
    have hproj_eq : projLie H hClosed (u_star.1.1 - 1) = Z := by
      have hid : (u_star.1.1 - 1) - remM (L_inv P_star) = P_star := hdecomp P_star hP_mem
      have hsub := projLie_sub H hClosed (u_star.1.1 - 1) (remM (L_inv P_star))
      rw [hid, projLie_id_of_mem H hClosed hP_mem] at hsub
      change P_star = projLie H hClosed (u_star.1.1 - 1) - F_rem P_star at hsub
      exact (sub_left_inj.mp (hfixed.symm.trans hsub)).symm
    have h_eq : h = u_star :=
      hinj_proj h u_star (hh_lt.trans_le (min_le_right _ _)) hu_norm hproj_eq.symm
    exact h_eq ▸ hu_mem_N
  let B_open : Set H := {h : H | frobNorm (h.1.1 - 1) < r_target}
  have hopen : IsOpen B_open :=
    isOpen_lt (continuous_frobNorm.comp
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
      continuous_const
  have h1B : (1 : H) ∈ B_open := by
    change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) < r_target
    simpa using hr_pos
  exact Filter.mem_of_superset (hopen.mem_nhds h1B) hball_in_N

private lemma exists_commutator_prod_lip {d M : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) (N : Subgroup H)
    (A B : Fin M → Matrix (Fin d) (Fin d) ℂ) (commFactor : Fin M → ℝ → H)
    (hA_norm : ∀ k, frobNorm (A k) ≤ 1) (hB_norm : ∀ k, frobNorm (B k) ≤ 1)
    (hcomm_mem : ∀ (k : Fin M) (s : ℝ), commFactor k s ∈ N)
    (hcomm_mat : ∀ (k : Fin M) (s : ℝ),
      (commFactor k s).1.1 = NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • B k))) :
    ∃ (prodG : (Fin M → ℝ) → H) (remM : (Fin M → ℝ) → Matrix (Fin d) (Fin d) ℂ),
      (∀ c, prodG c ∈ N) ∧ remM 0 = 0 ∧
      (∀ c : Fin M → ℝ, (prodG c).1.1 - 1 - remM c = ∑ k : Fin M, c k • (A k - B k)) ∧
      (∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 → ∀ (c c' : Fin M → ℝ),
        (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
        frobNorm ((prodG c').1.1 - 1) ≤ 4 * (M : ℝ) * ρ ∧
        frobNorm (remM c - remM c') ≤
          (32 * (M : ℝ) + 16 * (M : ℝ) ^ 2) * ρ * ∑ k : Fin M, |c k - c' k|) := by
  let prodGroup : ℕ → (Fin M → ℝ) → H := fun j c ↦
    Nat.rec 1 (fun m acc ↦ if hm : m < M then acc * commFactor ⟨m, hm⟩ (c ⟨m, hm⟩) else acc) j
  let linSum : ℕ → (Fin M → ℝ) → Matrix (Fin d) (Fin d) ℂ := fun j c ↦
    Nat.rec 0 (fun m acc ↦ if hm : m < M then acc + c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m,
      hm⟩) else acc) j
  let remMat : ℕ → (Fin M → ℝ) → Matrix (Fin d) (Fin d) ℂ := fun j c ↦
    (prodGroup j c).1.1 - 1 - linSum j c
  have hprod_mem : ∀ j c, prodGroup j c ∈ N := fun j c ↦ by
    induction j with
    | zero => exact N.one_mem
    | succ m ih =>
        dsimp only [prodGroup]; split_ifs with hm
        · exact N.mul_mem ih (hcomm_mem _ _)
        · exact ih
  have hlin_M : ∀ c : Fin M → ℝ, linSum M c = ∑ k : Fin M, c k • (A k - B k) := fun c ↦ by
    have hrange : ∀ j : ℕ, j ≤ M →
        linSum j c = ∑ m ∈ Finset.range j,
          (if hm : m < M then c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else 0) := by
      intro j hj; induction j with
      | zero => simp [linSum]
      | succ m ih =>
          have hm : m < M := Nat.lt_of_succ_le hj
          change (if hm' : m < M then linSum m c + c ⟨m, hm'⟩ • (A ⟨m, hm'⟩ - B ⟨m,
            hm'⟩) else linSum m c) = _
          rw [dite_eq_left hm, Finset.sum_range_succ, dite_eq_left hm, ih hm.le]
    rw [hrange M le_rfl]
    refine Finset.sum_bij (fun m hm ↦ (⟨m, Finset.mem_range.mp hm⟩ : Fin M))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ h ↦ congrArg Fin.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, Fin.eta k k.2⟩)
      (fun m hm ↦ by rw [dite_eq_left (Finset.mem_range.mp hm)])
  have hrem_zero_vec : ∀ j : ℕ, prodGroup j 0 = 1 ∧ linSum j 0 = 0 ∧ remMat j 0 = 0 := fun j ↦ by
    induction j with
    | zero => exact ⟨rfl, rfl, by simp [remMat, prodGroup, linSum]⟩
    | succ m ih =>
        rcases ih with ⟨hp0, hl0, _⟩
        have hp1 : prodGroup (m + 1) 0 = 1 := by
          change (if hm : m < M then prodGroup m 0 * commFactor ⟨m, hm⟩ 0 else prodGroup m 0) = 1
          split_ifs with hm
          · rw [hp0, one_mul]; apply Subtype.ext; apply Subtype.ext; rw [hcomm_mat]; simp
          · exact hp0
        have hl1 : linSum (m + 1) 0 = 0 := by
          change (if hm : m < M then linSum m 0 + (0 : ℝ) • _ else linSum m 0) = 0
          split_ifs with hm <;> simp [hl0]
        exact ⟨hp1, hl1, by simp [remMat, hp1, hl1]⟩
  have hprod_lip : ∀ (j : ℕ), j ≤ M → ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 →
      ∀ (c c' : Fin M → ℝ), (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
        frobNorm ((prodGroup j c).1.1 - (prodGroup j c').1.1) ≤ 4 * ∑ k : Fin M, |c k - c' k| ∧
        frobNorm ((prodGroup j c').1.1 - 1) ≤ 4 * (j : ℝ) * ρ ∧
        frobNorm (remMat j c - remMat j c') ≤
          (32 * (j : ℝ) + 16 * (j : ℝ) ^ 2) * ρ * ∑ k : Fin M, |c k - c' k| := by
    intro j hj ρ hρ0 hρ20 c c' hc hc'
    let S := ∑ k : Fin M, |c k - c' k|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    induction j with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · dsimp [prodGroup]; rw [sub_self, frobNorm_zero]; linarith
        · dsimp [prodGroup]; rw [sub_self, frobNorm_zero]; push_cast; norm_num
        · dsimp [remMat, prodGroup, linSum]; rw [sub_self, frobNorm_zero]; push_cast; norm_num
    | succ m ih =>
        have hm : m < M := Nat.lt_of_succ_le hj
        rcases ih hm.le with ⟨ih_diff, ih_one, ih_rem⟩
        let km : Fin M := ⟨m, hm⟩
        have hkm_le_S : |c km - c' km| ≤ S :=
          Finset.single_le_sum (f := fun k : Fin M ↦ |c k - c' k|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ km)
        obtain ⟨hf_lip, hf_one_c,
          hf_rem⟩ := single_factor_lip_bounds_general (hA_norm km) (hB_norm km)
          hρ0 hρ20 (hc km) (hc' km)
        obtain ⟨_, hf_one_c', _⟩ := single_factor_lip_bounds_general (hA_norm km) (hB_norm km)
          hρ0 hρ20 (hc' km) (hc' km)
        rw [← hcomm_mat km (c km), ← hcomm_mat km (c' km)] at hf_lip hf_rem
        rw [← hcomm_mat km (c km)] at hf_one_c
        rw [← hcomm_mat km (c' km)] at hf_one_c'
        have hpartial : ∀ r : ℕ, r ≤ M →
            frobNorm ((prodGroup r c).1.1 - (prodGroup r c').1.1) ≤
              4 * ∑ i ∈ Finset.range r, (if hi : i < M then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0) := by
          intro r hr; induction r with
          | zero => simp [prodGroup]
          | succ q ihq =>
              have hq : q < M := Nat.lt_of_succ_le hr
              let kq : Fin M := ⟨q, hq⟩
              obtain ⟨hq_lip, _, _⟩ := single_factor_lip_bounds_general (hA_norm kq) (hB_norm kq)
                hρ0 hρ20 (hc kq) (hc' kq)
              rw [← hcomm_mat kq (c kq), ← hcomm_mat kq (c' kq)] at hq_lip
              have hp_c : prodGroup (q + 1) c = prodGroup q c * commFactor kq (c kq) :=
                dite_eq_left hq
              have hp_c' : prodGroup (q + 1) c' = prodGroup q c' * commFactor kq (c' kq) :=
                dite_eq_left hq
              rw [hp_c, hp_c', Finset.sum_range_succ, dite_eq_left hq]
              change frobNorm ((prodGroup q c).1.1 * (commFactor kq (c kq)).1.1 -
                  (prodGroup q c').1.1 * (commFactor kq (c' kq)).1.1) ≤ _
              have hid : (prodGroup q c).1.1 * (commFactor kq (c kq)).1.1 -
                  (prodGroup q c').1.1 * (commFactor kq (c' kq)).1.1 =
                  ((prodGroup q c).1.1 - (prodGroup q c').1.1) * (commFactor kq (c kq)).1.1 +
                    (prodGroup q c').1.1 *
                      ((commFactor kq (c kq)).1.1 - (commFactor kq (c' kq)).1.1) := by
                rw [Matrix.sub_mul, Matrix.mul_sub]; abel
              rw [hid]
              have ht := frobNorm_add_le
                (((prodGroup q c).1.1 - (prodGroup q c').1.1) * (commFactor kq (c kq)).1.1)
                ((prodGroup q c').1.1 *
                  ((commFactor kq (c kq)).1.1 - (commFactor kq (c' kq)).1.1))
              rw [frobNorm_unitary_mul_right _ (commFactor kq (c kq)).1,
                frobNorm_unitary_mul_left (prodGroup q c').1] at ht
              linarith [ihq hq.le]
        have hrange_le_S : ∀ r : ℕ, r ≤ M →
            (∑ i ∈ Finset.range r, (if hi : i < M then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0)) ≤ S := by
          intro r hr
          have hsub : (Finset.range r).attach.image
              (fun x : {i // i ∈ Finset.range r} ↦
                (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin M)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have h1 : (∑ i ∈ Finset.range r, (if hi : i < M then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0)) =
              ∑ k ∈ (Finset.range r).attach.image
                (fun x : {i // i ∈ Finset.range r} ↦
                  (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin M)), |c k - c' k| :=
                    by
            rw [Finset.sum_image]
            · rw [← Finset.sum_attach (Finset.range r)]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [dite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp x.2) hr)]
            · intro x _ y _ hxy; exact Subtype.ext (congrArg Fin.val hxy)
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
        have hp_c : prodGroup (m + 1) c = prodGroup m c * commFactor km (c km) := dite_eq_left hm
        have hp_c' : prodGroup (m + 1) c' = prodGroup m c' * commFactor km (c' km) :=
          dite_eq_left hm
        have hl_c : linSum (m + 1) c = linSum m c + c km • (A km - B km) := dite_eq_left hm
        have hl_c' : linSum (m + 1) c' = linSum m c' + c' km • (A km - B km) := dite_eq_left hm
        refine ⟨?_, ?_, ?_⟩
        · exact (hpartial (m + 1) hj).trans
            (mul_le_mul_of_nonneg_left (hrange_le_S (m + 1) hj) (by norm_num))
        · rw [hp_c']
          change frobNorm ((prodGroup m c').1.1 * (commFactor km (c' km)).1.1 - 1) ≤ _
          have hid : (prodGroup m c').1.1 * (commFactor km (c' km)).1.1 - 1 =
              ((prodGroup m c').1.1 - 1) * (commFactor km (c' km)).1.1 +
                ((commFactor km (c' km)).1.1 - 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
          rw [hid]
          have ht := frobNorm_add_le
            (((prodGroup m c').1.1 - 1) * (commFactor km (c' km)).1.1)
            ((commFactor km (c' km)).1.1 - 1)
          rw [frobNorm_unitary_mul_right _ (commFactor km (c' km)).1] at ht
          have hc'_le : 4 * |c' km| ≤ 4 * ρ := by linarith [hc' km]
          push_cast; linarith
        · dsimp only [remMat] at ih_rem ⊢
          rw [hp_c, hp_c', hl_c, hl_c']
          let Pc := (prodGroup m c).1.1
          let Pc' := (prodGroup m c').1.1
          let Mc := (commFactor km (c km)).1.1
          let Mc' := (commFactor km (c' km)).1.1
          let Lc := linSum m c
          let Lc' := linSum m c'
          let Rc := Mc - 1 - c km • (A km - B km)
          let Rc' := Mc' - 1 - c' km • (A km - B km)
          have hid : (Pc * Mc - 1 - (Lc + c km • (A km - B km))) -
              (Pc' * Mc' - 1 - (Lc' + c' km • (A km - B km))) =
              ((Pc - 1 - Lc) - (Pc' - 1 - Lc')) + (Rc - Rc') +
                ((Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc')) := by
            have hprod_one : ∀ U V : Matrix (Fin d) (Fin d) ℂ,
                U * V - 1 = (U - 1) + (V - 1) + (U - 1) * (V - 1) := fun U V ↦ by
              rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.one_mul]; abel
            have hPM1 := hprod_one Pc Mc
            have hPM2 := hprod_one Pc' Mc'
            have hcross : (Pc - 1) * (Mc - 1) - (Pc' - 1) * (Mc' - 1) =
                (Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc') := by
              have hp_sub : Pc - Pc' = (Pc - 1) - (Pc' - 1) :=
                (sub_sub_sub_cancel_right Pc Pc' 1).symm
              have hm_sub : Mc - Mc' = (Mc - 1) - (Mc' - 1) :=
                (sub_sub_sub_cancel_right Mc Mc' 1).symm
              rw [hp_sub, hm_sub, Matrix.sub_mul (Pc - 1) (Pc' - 1) (Mc - 1),
                Matrix.mul_sub (Pc' - 1) (Mc - 1) (Mc' - 1)]; abel
            dsimp only [Rc, Rc']
            rw [hPM1, hPM2, ← hcross]; abel
          change frobNorm ((Pc * Mc - 1 - (Lc + c km • (A km - B km))) -
              (Pc' * Mc' - 1 - (Lc' + c' km • (A km - B km)))) ≤ _
          rw [hid]
          have ht1 := frobNorm_add_le (((Pc - 1 - Lc) - (Pc' - 1 - Lc')) + (Rc - Rc'))
            ((Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc'))
          have ht2 := frobNorm_add_le ((Pc - 1 - Lc) - (Pc' - 1 - Lc')) (Rc - Rc')
          have ht3 := frobNorm_add_le ((Pc - Pc') * (Mc - 1)) ((Pc' - 1) * (Mc - Mc'))
          have hm1 : frobNorm ((Pc - Pc') * (Mc - 1)) ≤ (4 * S) * (4 * ρ) :=
            (frobNorm_mul_le _ _).trans
              (mul_le_mul ih_diff (hf_one_c.trans (by linarith [hc km]))
                (frobNorm_nonneg _) (by positivity))
          have hm2 : frobNorm ((Pc' - 1) * (Mc - Mc')) ≤ (4 * (m : ℝ) * ρ) * (4 * S) :=
            (frobNorm_mul_le _ _).trans
              (mul_le_mul ih_one (hf_lip.trans (by linarith))
                (frobNorm_nonneg _) (by positivity))
          have hf_rem_S : frobNorm (Rc - Rc') ≤ 16 * ρ * S :=
            hf_rem.trans (mul_le_mul_of_nonneg_left hkm_le_S (by positivity))
          have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hρS_nn : 0 ≤ ρ * S := mul_nonneg hρ0 hS_nn
          push_cast; nlinarith
  refine ⟨prodGroup M, remMat M, fun c ↦ hprod_mem M c, (hrem_zero_vec M).2.2,
    fun c ↦ by dsimp [remMat]; rw [hlin_M c]; abel,
    fun hρ0 hρ20 c c' hc hc' ↦ ⟨(hprod_lip M le_rfl hρ0 hρ20 c c' hc hc').2.1,
      (hprod_lip M le_rfl hρ0 hρ20 c c' hc hc').2.2⟩⟩

/-- **General Banach Commutator-Product Normal-Subgroup Simplicity
  (`closedMatrixSubgroup_normal_dichotomy`):**
    For *any* closed connected subgroup `H ≤ U(d)` whose tangent Lie algebra `𝔤 = lieTangent H`
    has no proper non-zero ideals (`∀ I ≤ 𝔤, [𝔤, I] ⊆ I → I = ⊥ ∨ I = 𝔤`), *every* normal subgroup
    `N ◁ H` (closed or not) satisfies `N = ⊤ ∨ N ≤ Subgroup.center H`. -/
theorem closedMatrixSubgroup_normal_dichotomy {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    [ConnectedSpace H]
    (hSimple : ∀ (I : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      I ≤ lieTangent H hClosed →
      (∀ X ∈ lieTangent H hClosed, ∀ Y ∈ I, X * Y - Y * X ∈ I) →
      I = ⊥ ∨ I = lieTangent H hClosed)
    (N : Subgroup H) (hN : N.Normal) :
    N = ⊤ ∨ N ≤ Subgroup.center H := by
  by_cases hle : N ≤ Subgroup.center H
  · exact Or.inr hle
  · left
    let 𝔤 := lieTangent H hClosed
    have hex_g₀ : ∃ g₀ ∈ N, g₀ ∉ Subgroup.center H := by
      by_contra hall; push Not at hall; exact hle hall
    obtain ⟨g₀, hg₀_mem, hg₀_notZ⟩ := hex_g₀
    -- Step 1: `g₀` cannot centralize all of `𝔤` (otherwise it centralizes an open neighborhood of
    -- `1 ∈ H`).
    have hex_X₀ : ∃ X₀ ∈ 𝔤, X₀ - g₀.1.1 * X₀ * g₀.1.1ᴴ ≠ 0 :=
      exists_lieTangent_moved_of_not_mem_center H hClosed g₀ hg₀_notZ
    obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := hex_X₀
    -- Step 2: Span of `{X - n X nᴴ | n ∈ N, X ∈ 𝔤}` is a non-zero ideal of `𝔤`, hence equals `𝔤`.
    let S_gen : Set (Matrix (Fin d) (Fin d) ℂ) :=
      {W | ∃ n : H, n ∈ N ∧ ∃ X ∈ 𝔤, W = X - n.1.1 * X * n.1.1ᴴ}
    let I_N : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) := Submodule.span ℝ S_gen
    have hS_le : S_gen ⊆ (𝔤 : Set (Matrix (Fin d) (Fin d) ℂ)) := by
      rintro _ ⟨n, _, X, hX, rfl⟩
      exact 𝔤.sub_mem hX (lieTangent_ad_mem n.2 hX)
    have hIN_le : I_N ≤ 𝔤 := Submodule.span_le.mpr hS_le
    have hIN_eq : I_N = 𝔤 :=
      span_conj_diff_eq_lieTangent H hClosed hSimple N hN hg₀_mem hX₀_mem hX₀_ne
    -- Step 3: Extract a finite ℝ-basis `b_N : Fin M → 𝔤` inside `S_gen`.
    let S_sub : Set 𝔤 := {w : 𝔤 | w.1 ∈ S_gen}
    have hspan_sub : Submodule.span ℝ S_sub = ⊤ := by
      rw [eq_top_iff]
      intro ⟨W, hW⟩ _
      have hW_IN : W ∈ I_N := by rw [hIN_eq]; exact hW
      refine Submodule.span_induction (p := fun A hA ↦ (⟨A,
        hIN_le hA⟩ : 𝔤) ∈ Submodule.span ℝ S_sub)
        (fun A hA ↦ Submodule.subset_span hA)
        (Submodule.zero_mem _)
        (fun A B _ _ hA hB ↦ Submodule.add_mem _ hA hB)
        (fun r A _ hA ↦ Submodule.smul_mem _ r hA) hW_IN
    obtain ⟨b_set, hb_sub, hspan_b, hli_b⟩ := exists_linearIndependent ℝ S_sub
    have : Finite b_set := hli_b.finite
    obtain ⟨M, ⟨e_sym⟩⟩ := Finite.exists_equiv_fin b_set
    let e_idx : Fin M ≃ b_set := e_sym.symm
    let b_raw : Module.Basis b_set ℝ 𝔤 :=
      Module.Basis.mk hli_b (by rw [Subtype.range_coe, hspan_b, hspan_sub])
    let b_N : Module.Basis (Fin M) ℝ 𝔤 := b_raw.reindex e_idx.symm
    have hb_N_mem : ∀ k : Fin M, (b_N k).1 ∈ S_gen := fun k ↦ by
      have heq : b_N k = (e_idx k : 𝔤) := by simp [b_N, b_raw]
      rw [heq]
      exact hb_sub (e_idx k).2
    choose nk hnk_spec using hb_N_mem
    have hnk_mem : ∀ k : Fin M, nk k ∈ N := fun k ↦ (hnk_spec k).1
    choose Xk hXk_mem hXk_eq using fun k ↦ (hnk_spec k).2
    -- Step 4: Normalize `A_k = lam0 • X_k`, `B_k = nk * A_k * nkᴴ` and construct the `M`-factor
    -- product.
    let R_sum : ℝ := 1 + ∑ j : Fin M, frobNorm (Xk j)
    have hR_pos : 0 < R_sum :=
      lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)
    let lam0 : ℝ := 1 / R_sum
    have hlam0_pos : 0 < lam0 := div_pos zero_lt_one hR_pos
    have hR_lam0 : R_sum * lam0 = 1 := mul_one_div_cancel hR_pos.ne'
    let A : Fin M → Matrix (Fin d) (Fin d) ℂ := fun k ↦ lam0 • Xk k
    let B : Fin M → Matrix (Fin d) (Fin d) ℂ := fun k ↦ (nk k).1.1 * A k * (nk k).1.1ᴴ
    have hA_mem : ∀ k : Fin M, A k ∈ 𝔤 := fun k ↦ 𝔤.smul_mem lam0 (hXk_mem k)
    have hA_norm : ∀ k : Fin M, frobNorm (A k) ≤ 1 := fun k ↦ by
      dsimp [A]; rw [frobNorm_smul, abs_of_pos hlam0_pos]
      have hle_R : frobNorm (Xk k) ≤ R_sum :=
        (Finset.single_le_sum (f := fun j : Fin M ↦ frobNorm (Xk j))
          (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left
            zero_le_one)
      calc lam0 * frobNorm (Xk k) ≤ lam0 * R_sum := mul_le_mul_of_nonneg_left hle_R hlam0_pos.le
        _ = 1 := by rw [mul_comm, hR_lam0]
    have hB_norm : ∀ k : Fin M, frobNorm (B k) ≤ 1 := fun k ↦ by
      dsimp [B]
      have hinv : (nk k).1.1ᴴ = ((nk k)⁻¹).1.1 := rfl
      rw [hinv, frobNorm_unitary_mul_right _ ((nk k)⁻¹).1, frobNorm_unitary_mul_left (nk k).1]
      exact hA_norm k
    have hAB_sub : ∀ k : Fin M, A k - B k = lam0 • (b_N k).1 := fun k ↦ by
      dsimp [A, B]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← hXk_eq k]
    let expA : Fin M → ℝ → H := fun k s ↦
      ⟨expUnitary (s • A k) (skew_real_smul s (hA_mem k).1), (hA_mem k).2 s⟩
    let commFactor : Fin M → ℝ → H := fun k s ↦
      expA k s * nk k * (expA k s)⁻¹ * (nk k)⁻¹
    have hcomm_mem : ∀ (k : Fin M) (s : ℝ), commFactor k s ∈ N := fun k s ↦
      N.mul_mem (hN.conj_mem (nk k) (hnk_mem k) (expA k s)) (N.inv_mem (hnk_mem k))
    have hcomm_mat : ∀ (k : Fin M) (s : ℝ),
        (commFactor k s).1.1 = NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • B k)) := by
      intro k s
      have hexp_inv : ((expA k s)⁻¹).1.1 = NormedSpace.exp (-(s • A k)) := by
        have hmul : (expA k s).1.1 * NormedSpace.exp (-(s • A k)) = 1 := by
          change NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • A k)) = 1
          have hc : Commute (s • A k) (-(s • A k)) := by
            change (s • A k) * -(s • A k) = -(s • A k) * (s • A k); simp
          rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
        have hl : ((expA k s)⁻¹).1.1 * (expA k s).1.1 = 1 := by
          change ((expA k s)⁻¹ * expA k s).1.1 = 1; simp
        calc ((expA k s)⁻¹).1.1
            = ((expA k s)⁻¹).1.1 * ((expA k s).1.1 * NormedSpace.exp (-(s • A k))) := by
              rw [hmul, Matrix.mul_one]
          _ = (((expA k s)⁻¹).1.1 * (expA k s).1.1) * NormedSpace.exp (-(s • A k)) := by
              rw [← Matrix.mul_assoc]
          _ = NormedSpace.exp (-(s • A k)) := by rw [hl, Matrix.one_mul]
      have hconj : (nk k).1.1 * NormedSpace.exp (-(s • A k)) * ((nk k)⁻¹).1.1 =
          NormedSpace.exp (-(s • B k)) := by
        have hsmul : -(s • B k) =
            (unitOfUnitary (nk k).1 : Matrix (Fin d) (Fin d) ℂ) * (-(s • A k)) *
              ((unitOfUnitary (nk k).1)⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) := by
          change -(s • B k) = (nk k).1.1 * (-(s • A k)) * (nk k).1.1ᴴ
          simp only [B, A, Matrix.mul_neg, Matrix.neg_mul, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, smul_smul]
        rw [hsmul, Matrix.exp_units_conj]
        rfl
      change (expA k s).1.1 * (nk k).1.1 * ((expA k s)⁻¹).1.1 * ((nk k)⁻¹).1.1 = _
      rw [hexp_inv, Matrix.mul_assoc (expA k s).1.1, Matrix.mul_assoc (expA k s).1.1, hconj]
      rfl
    let L_inv : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin M → ℝ) :=
      R_sum • (b_N.equivFun.toLinearMap ∘ₗ projLieLin H hClosed)
    have hL_id : ∀ {P : Matrix (Fin d) (Fin d) ℂ}, P ∈ 𝔤 →
        ∑ k : Fin M, L_inv P k • (A k - B k) = P := fun {P} hP ↦ by
      have hproj_eq : projLieLin H hClosed P = ⟨P, hP⟩ :=
        Subtype.ext (projLie_id_of_mem H hClosed hP)
      have hterm : ∀ k : Fin M, L_inv P k • (A k - B k) =
          (b_N.repr ⟨P, hP⟩ k) • (b_N k).1 := fun k ↦ by
        rw [hAB_sub k]
        have hLk : L_inv P k = R_sum * b_N.repr ⟨P, hP⟩ k := by
          dsimp [L_inv]
          rw [hproj_eq]
        rw [hLk, smul_smul, mul_right_comm R_sum _ lam0, hR_lam0, one_mul]
      simp_rw [hterm]
      have hsum_sub := congrArg 𝔤.subtype (b_N.sum_repr ⟨P, hP⟩)
      rw [map_sum] at hsum_sub
      simp only [LinearMap.map_smul, Submodule.coe_subtype] at hsum_sub
      exact hsum_sub
    obtain ⟨C_L, hCL_ge1, hCL_bound⟩ := exists_lin_map_l1_le_frobNorm_general L_inv
    obtain ⟨prodG, remM, hprod_mem, hrem_zero, hdecomp_sum, hprod_lip⟩ :=
      exists_commutator_prod_lip H N A B commFactor hA_norm hB_norm hcomm_mem hcomm_mat
    -- Step 5: Banach contraction around `1 ∈ H`.
    have hnhds : (N : Set H) ∈ 𝓝 (1 : H) :=
      nhds_one_mem_of_commutator_chart H hClosed N prodG remM L_inv hCL_ge1
        hCL_bound hprod_mem hrem_zero hprod_lip
        (fun P hP ↦ by rw [hdecomp_sum (L_inv P), hL_id hP])
    have hcl_top := subgroup_closure_eq_top_of_mem_nhds_one hnhds
    rwa [Subgroup.closure_eq] at hcl_top

/-- Corollary: for any non-commutative closed connected matrix subgroup `H ≤ U(d)` whose tangent Lie
algebra has no proper non-zero ideals, the adjoint quotient `H ⧸ Subgroup.center H` is simple. -/
theorem closedMatrixSubgroup_adjoint_isSimpleGroup {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    [ConnectedSpace H]
    (hNonComm : ¬ ∀ a b : H, a * b = b * a)
    (hSimple : ∀ (I : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      I ≤ lieTangent H hClosed →
      (∀ X ∈ lieTangent H hClosed, ∀ Y ∈ I, X * Y - Y * X ∈ I) →
      I = ⊥ ∨ I = lieTangent H hClosed) :
    IsSimpleGroup (H ⧸ Subgroup.center H) := by
  have hnt : Nontrivial (H ⧸ Subgroup.center H) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hNonComm
    intro a b
    have ha1 : QuotientGroup.mk (s := Subgroup.center H) a = 1 := Subsingleton.elim _ _
    have haZ : a ∈ Subgroup.center H := (QuotientGroup.eq_one_iff a).mp ha1
    exact (Subgroup.mem_center_iff.mp haZ b).symm
  refine ⟨fun K hK ↦ ?_⟩
  let Npre : Subgroup H := K.comap (QuotientGroup.mk' (Subgroup.center H))
  have hNpre : Npre.Normal := normal_comap_hom _ K hK
  rcases closedMatrixSubgroup_normal_dichotomy H hClosed hSimple Npre hNpre with htop | hle
  · right; rw [eq_top_iff]; intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Npre := by rw [htop]; trivial
    exact hg
  · left; rw [eq_bot_iff]; intro q hq; rw [Subgroup.mem_bot]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).mpr (hle hq)

/-!
## Section 2: Concrete Semispin Groups `Ss(4k) = Spin(4k) ⧸ ker(S_+)` (`k ≥ 2`)

In dimensions divisible by four (`4k ≥ 8`, Cartan root system `D_{2k}`), the simply connected spin
group `Spin(4k)` has a non-cyclic Klein-four center `Z(Spin(4k)) = {1, -I, +Γ, -Γ} ≅ ℤ_2 × ℤ_2`.
There are *three* distinct order-`2` central subgroups:
- Quotienting by `{1, -I}` produces the vector rotation group `SO(4k)` (preserving vectors in
  `ℝ^{4k}`
  while projecting out half-integer spinors).
- Quotienting by `{1, +Γ}` (the kernel of the positive-chirality Weyl half-spinor `S_+`) or by
  `{1, -Γ}` (the kernel of `S_-`, related to `S_+` by an outer reflection in `O(4k)`) produces the
  *semispin* group `Ss(4k)`, which is *not* isomorphic to `SO(4k)` for any `k ≥ 3` (at `k = 2`,
  `Spin(8)` triality permutes `SO(8)`, `Ss_+(8)`, and `Ss_-(8)`). In a `Ss(4k)` gauge theory,
  positive-chirality Weyl spinors `S_+` of dimension `2^{2k-1}` transform faithfully and
  irreducibly,
  whereas vector fields and negative-chirality spinors transform only up to signs or do not descend.
-/

/-- Exact kernel cardinality `Nat.card (repKer (spin4kHalfSpinPlus k _)) = 2` for all `k ≥ 2`:
among the four central elements `{1, -I, +Γ, -Γ}` of `Spin4kGroup k`, the positive-chirality block
`S_+` (`Γ = +1`) sends `{1, +Γ} ↦ +I` and `{-I, -Γ} ↦ -I`. -/
private lemma spin4kHalfSpinPlus_ker_card (k : ℕ) (hk : 2 ≤ k) :
    Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) = 2 := by
  have hk1 : 1 ≤ k := by omega
  have hle_cent : repKer (spin4kHalfSpinPlusCarrier k hk).rep ≤ Subgroup.center (Spin4kGroup k) :=
    (repKer_le_center_of_simple (spin4kIsCompactConnectedSimpleLieGroup k hk)
      (spin4kHalfSpinPlusCarrier k hk)).1
  have hcard_Z : Nat.card (Subgroup.center (Spin4kGroup k)) = 4 := spin4k_center_card k hk
  have : Finite (Subgroup.center (Spin4kGroup k)) := Nat.finite_of_card_ne_zero (by omega)
  have hdvd : Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) ∣ 4 := by
    rw [← hcard_Z]
    exact Subgroup.card_dvd_of_le hle_cent
  obtain ⟨z1, z2, _, hz1_val, hz2_val, _, hz1c, _, _, hz2ne, _, _, _, _⟩ :=
    spin4k_klein_four_center k hk
  have hz2_ker : z2 ∈ repKer (spin4kHalfSpinPlusCarrier k hk).rep := by
    rw [mem_repKer_iff]
    change (spin4kHalfSpinPlus k hk1).ρ z2 = 1
    ext i j
    simp only [spin4kHalfSpinPlus, Matrix.of_apply, hz2_val, chiralityOp, chiralityBits,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [((evenBitsEquiv k hk1).symm i).2]
    · have hne : ((evenBitsEquiv k hk1).symm i).1 ≠ ((evenBitsEquiv k hk1).symm j).1 :=
        fun h ↦ hij ((evenBitsEquiv k hk1).symm.injective (Subtype.ext h))
      simp [hij, hne]
  have hz1_not_ker : z1 ∉ repKer (spin4kHalfSpinPlusCarrier k hk).rep := by
    rw [mem_repKer_iff]
    intro h1
    have h00 := congrFun (congrFun h1 ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
    change z1.1.1 _ _ = (1 : Matrix _ _ ℂ) _ _ at h00
    rw [hz1_val] at h00
    simp at h00
    norm_num at h00
  have hgt1 : 1 < Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) := by
    let : Finite (repKer (spin4kHalfSpinPlusCarrier k hk).rep) :=
      ((repKer_le_center_of_simple (spin4kIsCompactConnectedSimpleLieGroup k hk)
        (spin4kHalfSpinPlusCarrier k hk)).2).to_subtype
    let : Nontrivial (repKer (spin4kHalfSpinPlusCarrier k hk).rep) :=
      ⟨⟨1, ⟨z2, hz2_ker⟩, fun h ↦ hz2ne (congrArg Subtype.val h).symm⟩⟩
    exact Finite.one_lt_card
  have hlt4 : Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) < 4 := by
    by_contra hge
    have heq4 : Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) = 4 :=
      le_antisymm (Nat.le_of_dvd (by decide) hdvd) (not_lt.mp hge)
    let Ksub : Subgroup (Subgroup.center (Spin4kGroup k)) :=
      (repKer (spin4kHalfSpinPlusCarrier k hk).rep).comap (Subgroup.center (Spin4kGroup k)).subtype
    have hK_eq : Ksub ≃* repKer (spin4kHalfSpinPlusCarrier k hk).rep :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hle_cent y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hcard_K : Nat.card Ksub = Nat.card (Subgroup.center (Spin4kGroup k)) := by
      rw [Nat.card_congr hK_eq.toEquiv, heq4, hcard_Z]
    have hK_top : Ksub = ⊤ := Subgroup.eq_top_of_card_eq Ksub hcard_K
    have hz1_mem : (⟨z1, hz1c⟩ : Subgroup.center (Spin4kGroup k)) ∈ Ksub := by
      rw [hK_top]; trivial
    exact hz1_not_ker hz1_mem
  rcases hdvd with ⟨q, hq⟩
  have h23 : Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) = 2 ∨
      Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) = 3 := by omega
  rcases h23 with h2 | h3
  · exact h2
  · rw [h3] at hq; omega

/-- Normal central subgroup `ker(S_+) ◁ Spin4kGroup k` defined uniformly for all `k : ℕ`. -/
def spin4kPlusKer (k : ℕ) : Subgroup (Spin4kGroup k) :=
  if hk : 2 ≤ k then repKer (spin4kHalfSpinPlusCarrier k hk).rep else ⊥

instance instNormalSpin4kPlusKer (k : ℕ) : (spin4kPlusKer k).Normal := by
  unfold spin4kPlusKer; split_ifs with hk <;> infer_instance

private lemma isClosed_spin4kPlusKer (k : ℕ) : IsClosed (spin4kPlusKer k : Set (Spin4kGroup k)) :=
  by
  unfold spin4kPlusKer; split_ifs with hk
  · exact isClosed_repKer _
  · change IsClosed {(1 : Spin4kGroup k)}; exact isClosed_singleton

private lemma finite_spin4kPlusKer (k : ℕ) : (spin4kPlusKer k : Set (Spin4kGroup k)).Finite := by
  unfold spin4kPlusKer; split_ifs with hk
  · exact (repKer_le_center_of_simple (spin4kIsCompactConnectedSimpleLieGroup k hk)
      (spin4kHalfSpinPlusCarrier k hk)).2
  · change ({(1 : Spin4kGroup k)} : Set (Spin4kGroup k)).Finite
    exact Set.finite_singleton 1

/-- The concrete semispin compact Lie group `Ss(4k) = Spin4kGroup k ⧸ ker(S_+)` (`D_{2k}`, `k ≥ 2`),
realizing the `ssDeven` family with `|π_1| = 2`, `|Z| = 2`, and faithful half-spinor dimension
`2^{2k-1}`. -/
def SemiSpin4kGroup (k : ℕ) : Type :=
  Spin4kGroup k ⧸ spin4kPlusKer k

instance instGroupSemiSpin4k (k : ℕ) : Group (SemiSpin4kGroup k) :=
  QuotientGroup.Quotient.group (spin4kPlusKer k)
instance instTopologicalSpaceSemiSpin4k (k : ℕ) : TopologicalSpace (SemiSpin4kGroup k) :=
  QuotientGroup.instTopologicalSpace (spin4kPlusKer k)
instance instIsTopologicalGroupSemiSpin4k (k : ℕ) : IsTopologicalGroup (SemiSpin4kGroup k) :=
  QuotientGroup.instIsTopologicalGroup (spin4kPlusKer k)
instance instCompactSpaceSemiSpin4k (k : ℕ) : CompactSpace (SemiSpin4kGroup k) :=
  Quotient.compactSpace
instance instT2SpaceSemiSpin4k (k : ℕ) : T2Space (SemiSpin4kGroup k) :=
  t2Space_quotient_of_isClosed (spin4kPlusKer k) (isClosed_spin4kPlusKer k)
instance instSecondCountableSemiSpin4k (k : ℕ) : SecondCountableTopology (SemiSpin4kGroup k) :=
  secondCountable_quotient (spin4kPlusKer k)
instance instMeasurableSpaceSemiSpin4k (k : ℕ) : MeasurableSpace (SemiSpin4kGroup k) :=
  QuotientGroup.measurableSpace (spin4kPlusKer k)
instance instBorelSpaceSemiSpin4k (k : ℕ) : BorelSpace (SemiSpin4kGroup k) :=
  borelSpace_quotient_of_finite (spin4kPlusKer k) (finite_spin4kPlusKer k)

/-- Canonical continuous surjective central double cover `Spin4kGroup k →* SemiSpin4kGroup k`. -/
def semiSpin4kCover (k : ℕ) : Spin4kGroup k →* SemiSpin4kGroup k :=
  QuotientGroup.mk' (spin4kPlusKer k)

lemma continuous_semiSpin4kCover (k : ℕ) : Continuous (semiSpin4kCover k) :=
  continuous_quotient_mk'

lemma surjective_semiSpin4kCover (k : ℕ) : Function.Surjective (semiSpin4kCover k) :=
  QuotientGroup.mk_surjective

lemma semiSpin4kCover_ker_spec (k : ℕ) (hk : 2 ≤ k) :
    (semiSpin4kCover k).ker ≤ Subgroup.center (Spin4kGroup k) ∧
    Nat.card (semiSpin4kCover k).ker = 2 := by
  have hker_eq : (semiSpin4kCover k).ker = spin4kPlusKer k :=
    QuotientGroup.ker_mk' (spin4kPlusKer k)
  rw [hker_eq]
  have hd : spin4kPlusKer k = repKer (spin4kHalfSpinPlusCarrier k hk).rep := dite_eq_left hk
  rw [hd]
  exact ⟨(repKer_le_center_of_simple (spin4kIsCompactConnectedSimpleLieGroup k hk)
    (spin4kHalfSpinPlusCarrier k hk)).1, spin4kHalfSpinPlus_ker_card k hk⟩

/-- For every `k ≥ 2`, `SemiSpin4kGroup k` inhabits `IsCompactConnectedSimpleLieGroup` with
`quotientDatum = (CompactSimpleGaugeFamily.ssDeven k hk).toCentralQuotientDatum`. -/
def semiSpin4kIsCompactConnectedSimpleLieGroup (k : ℕ) (hk : 2 ≤ k) :
    IsCompactConnectedSimpleLieGroup (SemiSpin4kGroup k) := by
  have heq_ker : spin4kPlusKer k = repKer (spin4kHalfSpinPlusCarrier k hk).rep := dite_eq_left hk
  let eG : (Spin4kGroup k ⧸ repKer (spin4kHalfSpinPlusCarrier k hk).rep) ≃* SemiSpin4kGroup k :=
    QuotientGroup.quotientMulEquivOfEq heq_ker.symm
  let : T2Space (Spin4kGroup k ⧸ repKer (spin4kHalfSpinPlusCarrier k hk).rep) :=
    t2Space_quotient_of_isClosed _ (isClosed_repKer _)
  let : SecondCountableTopology (Spin4kGroup k ⧸ repKer (spin4kHalfSpinPlusCarrier k hk).rep) :=
    secondCountable_quotient _
  let : BorelSpace (Spin4kGroup k ⧸ repKer (spin4kHalfSpinPlusCarrier k hk).rep) :=
    borelSpace_quotient_of_finite _
      (repKer_le_center_of_simple (spin4kIsCompactConnectedSimpleLieGroup k hk)
        (spin4kHalfSpinPlusCarrier k hk)).2
  have hcard2 : Nat.card (repKer (spin4kHalfSpinPlusCarrier k hk).rep) = 2 :=
    spin4kHalfSpinPlus_ker_card k hk
  let L0 := centralQuotientIsCompactConnectedSimpleLieGroup
    (spin4kIsCompactConnectedSimpleLieGroup k hk)
    (spin4kHalfSpinPlusCarrier k hk)
    (CompactSimpleGaugeFamily.ssDeven k hk)
    (by rw [hcard2]; rfl) (by rw [hcard2]; decide)
  obtain ⟨hcont_fwd, hcont_inv⟩ := continuous_quotientMulEquivOfEq heq_ker.symm
  exact transportSimpleLieGroupOfMulEquiv L0 eG hcont_fwd hcont_inv

/-- Concrete faithful chiral half-spinor gauge carrier of dimension `2^{2k-1}` on `SemiSpin4kGroup
  k`. -/
def semiSpin4kFaithfulGaugeCarrier (k : ℕ) (hk : 2 ≤ k) :
    FaithfulGaugeCarrier (SemiSpin4kGroup k) (2 ^ (2 * k - 1)) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) (by
    have heq_ker : spin4kPlusKer k = repKer (spin4kHalfSpinPlusCarrier k hk).rep := dite_eq_left hk
    let eG : (Spin4kGroup k ⧸ repKer (spin4kHalfSpinPlusCarrier k hk).rep) ≃* SemiSpin4kGroup k :=
      QuotientGroup.quotientMulEquivOfEq heq_ker.symm
    have hinj0 := quotientContUnitaryRep_injective_of_eq_ker
      (spin4kHalfSpinPlusCarrier k hk).rep
      (repKer (spin4kHalfSpinPlusCarrier k hk).rep)
      (fun n hn ↦ (mem_repKer_iff _ n).mp hn)
      (fun g hg ↦ (mem_repKer_iff _ g).mpr hg)
    exact hinj0.comp eG.symm.injective)

/-!
## Section 3: Parameterized `m`-Qubit Clifford Algebras & Odd Spin Groups `Spin(2r+1)` (`r ≥ 2`)

To describe spin-`1/2` matter fields in `n` spatial/internal Euclidean dimensions uniformly across
both odd dimensions `n = 2r + 1` (Cartan series `B_r`) and odd-rank even dimensions `n = 4k + 2`
(Cartan series `D_{2k+1}`), we first construct the `m`-qubit Jordan–Wigner Clifford algebra on the
`2^m`-dimensional Hilbert space indexed by binary strings `BitsM m = (Fin m → Bool) ≃ Fin (2^m)`:
- `2m` anticommuting Hermitian unitary matrices `cliffGammaEven m a` (`a : Fin (2m)`), where even
  indices `2j` are real symmetric (`(γ_{2j})ᵀ = γ_{2j}`) and odd indices `2j + 1` are purely
  imaginary skew-symmetric (`(γ_{2j+1})ᵀ = -γ_{2j+1}`);
- the real diagonal chirality matrix `chiralityM m` (`Γ² = 1`, `Γᴴ = Γ`), which anticommutes with
  all `2m` generators `cliffGammaEven m a`.

Appending `chiralityM r` as the `(2r)`-th generator yields `2r + 1` pairwise anticommuting Hermitian
unitary matrices `cliffGammaOdd r` on `ℂ^{2^r}`! We then develop the general Clifford spin group
functor `cliffSpinSubgroup γ` once for *any* anticommuting Hermitian unitary family
`γ : Fin n → Matrix (Fin d) (Fin d) ℂ`: its closed exponential subgroup is connected, preserves
`span_ℝ {γ_a}` by conjugation, and admits the canonical continuous surjective double-cover
homomorphism `cliffSpinToSO : cliffSpinSubgroup γ →* SONGroup n` with exact center pullback
`(Z(SO(n))).comap cliffSpinToSO = Z(cliffSpinSubgroup γ)`.

Furthermore, the product of the `m` imaginary Clifford generators `cliffChargeC m = ∏_{j < m}
γ_{2j+1}`
conjugates every bivector `γ_a γ_b` to `-(γ_a γ_b)ᵀ` *regardless of the parity of `m`*, so every
spin element `u` satisfies the charge-transpose invariance `uᵀ * C * u = C`. On any scalar matrix
`c • I`, this immediately forces `c² = 1` (`c = ±1`), proving `|ker(Spin(n) → SO(n))| = 2`!
-/

/-- `m`-qubit spinor basis index type `Fin m → Bool` of cardinality `2 ^ m`. -/
abbrev BitsM (m : ℕ) : Type := Fin m → Bool

/-- Canonical bijection `BitsM m ≃ Fin (2 ^ m)`. -/
def bitsMEquiv (m : ℕ) : BitsM m ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp [BitsM])

/-- Flip bit `j` in an `m`-qubit bit-vector `x : BitsM m`. -/
def flipBitM {m : ℕ} (j : Fin m) (x : BitsM m) : BitsM m :=
  Function.update x j (!x j)

private lemma flipBitM_invol {m : ℕ} (j : Fin m) (x : BitsM m) :
    flipBitM j (flipBitM j x) = x := by
  funext i; by_cases h : i = j
  · subst h; simp [flipBitM]
  · simp [flipBitM, h]

private lemma flipBitM_comm {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : BitsM m) :
    flipBitM i (flipBitM j x) = flipBitM j (flipBitM i x) := by
  funext l
  by_cases hli : l = i
  · subst hli; simp [flipBitM, hij]
  · by_cases hlj : l = j
    · subst hlj; simp [flipBitM, hli]
    · simp [flipBitM, hli, hlj]

/-- Jordan–Wigner prefix sign `∏_{i < j} (-1)^{x_i}` on `BitsM m`. -/
def jwSignM {m : ℕ} (j : Fin m) (x : BitsM m) : ℂ :=
  ∏ i : Fin m, if i.val < j.val ∧ x i = true then (-1 : ℂ) else 1

private lemma jwSignM_sq {m : ℕ} (j : Fin m) (x : BitsM m) : jwSignM j x * jwSignM j x = 1 := by
  unfold jwSignM; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_; split_ifs <;> norm_num

private lemma jwSignM_conj {m : ℕ} (j : Fin m) (x : BitsM m) : conj (jwSignM j x) = jwSignM j x :=
  by
  unfold jwSignM; rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma jwSignM_flipBit_self {m : ℕ} (j : Fin m) (x : BitsM m) :
    jwSignM j (flipBitM j x) = jwSignM j x := by
  unfold jwSignM
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [flipBitM, hij]

private lemma jwSignM_flipBit_gt {m : ℕ} {i j : Fin m} (h : j.val < i.val) (x : BitsM m) :
    jwSignM j (flipBitM i x) = jwSignM j x := by
  unfold jwSignM
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli
    have hnot : ¬ (l.val < j.val) := by omega
    simp [hnot]
  · simp [flipBitM, hli]

private lemma jwSignM_flipBit_lt {m : ℕ} {i j : Fin m} (h : i.val < j.val) (x : BitsM m) :
    jwSignM j (flipBitM i x) = -jwSignM j x := by
  unfold jwSignM
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ l ∈ Finset.univ.erase i, (if l.val < j.val ∧ flipBitM i x l =
    true then (-1 : ℂ) else 1) =
      ∏ l ∈ Finset.univ.erase i, (if l.val < j.val ∧ x l = true then (-1 : ℂ) else 1) :=
    Finset.prod_congr rfl fun l hl ↦ by simp [flipBitM, (Finset.mem_erase.mp hl).1]
  rw [hrest]
  simp only [flipBitM, Function.update_self, h, true_and]
  cases hx : x i <;> simp

/-- Qubit index `⌊a / 2⌋ : Fin m` for `a : Fin (2 * m)`. -/
def cliffBitIdxM {m : ℕ} (a : Fin (2 * m)) : Fin m := ⟨a.val / 2, by omega⟩

/-- Entry phase of the `a`-th Jordan–Wigner Clifford matrix on `BitsM m`. -/
def cliffPhaseM (m : ℕ) (a : Fin (2 * m)) (x : BitsM m) : ℂ :=
  if a.val % 2 = 0 then jwSignM (cliffBitIdxM a) x
  else jwSignM (cliffBitIdxM a) x * (if x (cliffBitIdxM a) = false then Complex.I else -Complex.I)

/-- `2m` Jordan–Wigner Clifford matrices on `BitsM m`. -/
def cliffGammaBitsM (m : ℕ) (a : Fin (2 * m)) : Matrix (BitsM m) (BitsM m) ℂ :=
  Matrix.of fun x y ↦ if y = flipBitM (cliffBitIdxM a) x then cliffPhaseM m a x else 0

private lemma cliffGammaBitsM_hermitian (m : ℕ) (a : Fin (2 * m)) :
    (cliffGammaBitsM m a)ᴴ = cliffGammaBitsM m a := by
  ext x y
  simp only [cliffGammaBitsM, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  set j : Fin m := cliffBitIdxM a
  have hiff : x = flipBitM j y ↔ y = flipBitM j x :=
    ⟨fun h ↦ by rw [h, flipBitM_invol], fun h ↦ by rw [h, flipBitM_invol]⟩
  by_cases hxy : y = flipBitM j x
  · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy, hxy]
    unfold cliffPhaseM
    simp only [show cliffBitIdxM a = j from rfl]
    by_cases hpar : a.val % 2 = 0
    · simp only [hpar, ↓reduceIte, jwSignM_conj, jwSignM_flipBit_self]
    · simp only [hpar, ↓reduceIte, map_mul, jwSignM_conj, jwSignM_flipBit_self]
      simp only [flipBitM, Function.update_self]
      cases x j <;> simp
  · rw [ite_eq_right (mt hiff.mp hxy), ite_eq_right hxy, map_zero]

private lemma cliffGammaBitsM_mul_self (m : ℕ) (a : Fin (2 * m)) :
    cliffGammaBitsM m a * cliffGammaBitsM m a = 1 := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBitM (cliffBitIdxM a) x)]
  · simp only [cliffGammaBitsM, Matrix.of_apply, ↓reduceIte, flipBitM_invol, Matrix.one_apply]
    set j : Fin m := cliffBitIdxM a
    by_cases hxz : z = x
    · subst z; simp only [↓reduceIte]
      unfold cliffPhaseM
      simp only [show cliffBitIdxM a = j from rfl]
      by_cases hpar : a.val % 2 = 0
      · simp only [hpar, ↓reduceIte, jwSignM_flipBit_self, jwSignM_sq]
      · simp only [hpar, ↓reduceIte, jwSignM_flipBit_self]
        simp only [flipBitM, Function.update_self]
        cases x j <;>
        · simp only [Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte]
          trans (jwSignM j x * jwSignM j x) * (-(Complex.I * Complex.I))
          · ring
          · rw [jwSignM_sq, Complex.I_mul_I]; norm_num
    · rw [ite_eq_right hxz, ite_eq_right (Ne.symm hxz), mul_zero]
  · intro y _ hy; simp [cliffGammaBitsM, hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma cliffGammaBitsM_anticomm (m : ℕ) {a b : Fin (2 * m)} (hab : a ≠ b) :
    cliffGammaBitsM m a * cliffGammaBitsM m b + cliffGammaBitsM m b * cliffGammaBitsM m a = 0 := by
  ext x z
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single (flipBitM (cliffBitIdxM a) x),
      Finset.sum_eq_single (flipBitM (cliffBitIdxM b) x)]
  · simp only [cliffGammaBitsM, Matrix.of_apply, ↓reduceIte]
    set ja : Fin m := cliffBitIdxM a
    set jb : Fin m := cliffBitIdxM b
    by_cases hj : ja = jb
    · have hjeq : a.val / 2 = b.val / 2 := congrArg Fin.val hj
      have hpar_ne : a.val % 2 ≠ b.val % 2 := fun hpeq ↦ hab (Fin.ext (by omega))
      rw [← hj, flipBitM_invol]
      by_cases hzx : z = x
      · subst z; simp only [↓reduceIte]
        unfold cliffPhaseM
        simp only [show cliffBitIdxM a = ja from rfl, show cliffBitIdxM b = jb from rfl,
          ← hj, flipBitM, Function.update_self]
        rcases Nat.mod_two_eq_zero_or_one a.val with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b.val with hb0 | hb1
        · exact absurd (ha0.trans hb0.symm) hpar_ne
        · simp only [ha0, hb1, ↓reduceIte, one_ne_zero]; cases x ja <;> simp <;> ring
        · simp only [ha1, hb0, ↓reduceIte, one_ne_zero]; cases x ja <;> simp <;> ring
        · exact absurd (ha1.trans hb1.symm) hpar_ne
      · simp [hzx]
    · have hcomm_ab : flipBitM ja (flipBitM jb x) = flipBitM jb (flipBitM ja x) :=
        flipBitM_comm hj x
      rw [hcomm_ab]
      by_cases hz : z = flipBitM jb (flipBitM ja x)
      · subst z; simp only [↓reduceIte]
        have hlt_or : ja.val < jb.val ∨ jb.val < ja.val :=
          lt_or_gt_of_ne (fun h ↦ hj (Fin.ext h))
        unfold cliffPhaseM
        simp only [show cliffBitIdxM a = ja from rfl, show cliffBitIdxM b = jb from rfl]
        have hfx1 : flipBitM ja x jb = x jb := by simp [flipBitM, Ne.symm hj]
        have hfx2 : flipBitM jb x ja = x ja := by simp [flipBitM, hj]
        rw [hfx1, hfx2]
        rcases hlt_or with hlt | hgt
        · rw [jwSignM_flipBit_lt hlt, jwSignM_flipBit_gt hlt]; split_ifs <;> ring
        · rw [jwSignM_flipBit_gt hgt, jwSignM_flipBit_lt hgt]; split_ifs <;> ring
      · simp [hz]
  · intro y _ hy; simp [cliffGammaBitsM, hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro y _ hy; simp [cliffGammaBitsM, hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `2m` Hermitian unitary anticommuting Clifford matrices on `Fin (2 ^ m)`. -/
def cliffGammaEven (m : ℕ) (a : Fin (2 * m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.reindex (bitsMEquiv m) (bitsMEquiv m) (cliffGammaBitsM m a)

private lemma cliffGammaEven_hermitian (m : ℕ) (a : Fin (2 * m)) :
    (cliffGammaEven m a)ᴴ = cliffGammaEven m a := by
  simp [cliffGammaEven, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    cliffGammaBitsM_hermitian]

private lemma cliffGammaEven_mul_self (m : ℕ) (a : Fin (2 * m)) :
    cliffGammaEven m a * cliffGammaEven m a = 1 := by
  simp only [cliffGammaEven, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    cliffGammaBitsM_mul_self]
  ext i j; simp [Matrix.one_apply]

private lemma cliffGammaEven_anticomm (m : ℕ) {a b : Fin (2 * m)} (hab : a ≠ b) :
    cliffGammaEven m a * cliffGammaEven m b + cliffGammaEven m b * cliffGammaEven m a = 0 := by
  simp only [cliffGammaEven, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  exact congrFun (congrFun (cliffGammaBitsM_anticomm m hab) _) _

private lemma cliffGammaEven_transpose (m : ℕ) (a : Fin (2 * m)) :
    (cliffGammaEven m a)ᵀ = if a.val % 2 = 0 then cliffGammaEven m a else -cliffGammaEven m a := by
  have hH := cliffGammaEven_hermitian m a
  have hconj : (cliffGammaEven m a).map conj =
      if a.val % 2 = 0 then cliffGammaEven m a else -cliffGammaEven m a := by
    by_cases hpar : a.val % 2 = 0
    · rw [ite_eq_left hpar]; ext i j
      simp only [cliffGammaEven, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        cliffGammaBitsM, Matrix.of_apply]
      by_cases hxy : (bitsMEquiv m).symm j = flipBitM (cliffBitIdxM a) ((bitsMEquiv m).symm i)
      · rw [ite_eq_left hxy]; simp [cliffPhaseM, hpar, jwSignM_conj]
      · rw [ite_eq_right hxy, map_zero]
    · rw [ite_eq_right hpar]; ext i j
      simp only [cliffGammaEven, Matrix.map_apply, Matrix.neg_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, cliffGammaBitsM, Matrix.of_apply]
      by_cases hxy : (bitsMEquiv m).symm j = flipBitM (cliffBitIdxM a) ((bitsMEquiv m).symm i)
      · rw [ite_eq_left hxy]
        simp only [cliffPhaseM, hpar, ↓reduceIte, map_mul, jwSignM_conj]
        cases ((bitsMEquiv m).symm i) (cliffBitIdxM a) <;> simp
      · rw [ite_eq_right hxy, map_zero, neg_zero]
  have hT : (cliffGammaEven m a)ᵀ = ((cliffGammaEven m a)ᴴ).map conj := by
    ext i j; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply]
  rw [hT, hH, hconj]

private lemma cliffGammaBitsM_pair_prod (m : ℕ) (j : Fin m) :
    cliffGammaBitsM m ⟨2 * j.val, by omega⟩ * cliffGammaBitsM m ⟨2 * j.val + 1, by omega⟩ =
      Matrix.diagonal (fun x : BitsM m ↦ (-Complex.I) * (if x j = true then (-1 : ℂ) else 1)) := by
  ext x z
  have hj0 : cliffBitIdxM (⟨2 * j.val, by
    omega⟩ : Fin (2 * m)) = j := Fin.ext (by simp [cliffBitIdxM])
  have hj1 : cliffBitIdxM (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = j :=
    Fin.ext (by dsimp [cliffBitIdxM]; omega)
  have hmod0 : (2 * j.val) % 2 = 0 := by omega
  have hmod1 : (2 * j.val + 1) % 2 = 1 := by omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBitM j x)]
  · simp only [cliffGammaBitsM, Matrix.of_apply, hj0, hj1, ↓reduceIte, flipBitM_invol,
      Matrix.diagonal_apply]
    by_cases hxz : z = x
    · subst z; rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp [cliffPhaseM]
      simp only [hj0, hj1, hmod0, hmod1, ↓reduceIte, one_ne_zero]
      rw [jwSignM_flipBit_self]
      simp only [flipBitM, Function.update_self]
      rw [← mul_assoc, jwSignM_sq, one_mul]
      cases x j <;> simp
    · rw [ite_eq_right hxz, ite_eq_right (Ne.symm hxz), mul_zero]
  · intro y _ hy; simp only [cliffGammaBitsM, Matrix.of_apply, hj0, hy, ↓reduceIte, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Chirality parity sign `(-1)^{popcount x}` on `BitsM m`. -/
def chiralitySignM {m : ℕ} (x : BitsM m) : ℂ :=
  ∏ i : Fin m, if x i = true then (-1 : ℂ) else 1

private lemma chiralitySignM_sq {m : ℕ} (x : BitsM m) : chiralitySignM x * chiralitySignM x = 1 :=
  by
  unfold chiralitySignM; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_; split_ifs <;> norm_num

private lemma chiralitySignM_eq_one_or_neg_one {m : ℕ} (x : BitsM m) :
    chiralitySignM x = 1 ∨ chiralitySignM x = -1 :=
  mul_self_eq_one_iff.mp (chiralitySignM_sq x)

private lemma chiralitySignM_conj {m : ℕ} (x : BitsM m) : conj (chiralitySignM x) =
  chiralitySignM x := by
  unfold chiralitySignM; rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma chiralitySignM_flipBit {m : ℕ} (j : Fin m) (x : BitsM m) :
    chiralitySignM (flipBitM j x) = -chiralitySignM x := by
  unfold chiralitySignM
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j, (if flipBitM j x i = true then (-1 : ℂ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if x i = true then (-1 : ℂ) else 1) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [flipBitM, (Finset.mem_erase.mp hi).1]
  rw [hrest]; simp only [flipBitM, Function.update_self]
  cases x j <;> simp

/-- Chirality matrix `chiralityM m` on `Fin (2 ^ m)`. -/
def chiralityBitsM (m : ℕ) : Matrix (BitsM m) (BitsM m) ℂ :=
  Matrix.diagonal (chiralitySignM (m := m))

def chiralityM (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.reindex (bitsMEquiv m) (bitsMEquiv m) (chiralityBitsM m)

private lemma chiralityM_hermitian (m : ℕ) : (chiralityM m)ᴴ = chiralityM m := by
  simp only [chiralityM, chiralityBitsM, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
  congr 1; ext x y; by_cases h : x = y
  · subst h; simp [Matrix.conjTranspose_apply, chiralitySignM_conj]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

private lemma chiralityM_transpose (m : ℕ) : (chiralityM m)ᵀ = chiralityM m := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [chiralityM, chiralityBitsM]
  · have hs : (bitsMEquiv m).symm j ≠ (bitsMEquiv m).symm i :=
      (bitsMEquiv m).symm.injective.ne (Ne.symm hij)
    simp only [chiralityM, chiralityBitsM, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hs,
        Matrix.diagonal_apply_ne _ (Ne.symm hs)]

private lemma chiralityM_mul_self (m : ℕ) : chiralityM m * chiralityM m = 1 := by
  simp only [chiralityM, chiralityBitsM, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [chiralitySignM_sq]
  · have hs : (bitsMEquiv m).symm i ≠ (bitsMEquiv m).symm j := (bitsMEquiv m).symm.injective.ne h
    simp [h, hs]

private lemma chiralityM_anticomm_gamma (m : ℕ) (a : Fin (2 * m)) :
    chiralityM m * cliffGammaEven m a = -(cliffGammaEven m a * chiralityM m) := by
  ext i j
  simp only [chiralityM, chiralityBitsM, cliffGammaEven, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_apply, Matrix.neg_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, cliffGammaBitsM, Matrix.of_apply]
  split_ifs with hxy
  · rw [hxy, chiralitySignM_flipBit]; ring
  · simp

/-- Charge-transpose matrix `cliffChargeC m = ∏_{j < m} γ_{2j+1}` on `Fin (2 ^ m)`. -/
def cliffChargeC (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  ((List.finRange m).map fun j ↦ cliffGammaEven m ⟨2 * j.val + 1, by omega⟩).prod

private lemma cliffChargeC_spec (m : ℕ) :
    cliffChargeC m * (cliffChargeC m)ᴴ = 1 ∧
    (cliffChargeC m)ᴴ * cliffChargeC m = 1 ∧
    (∀ a : Fin (2 * m),
      cliffChargeC m * cliffGammaEven m a * (cliffChargeC m)ᴴ =
        ((-1 : ℂ) ^ m) • (cliffGammaEven m a)ᵀ) ∧
    cliffChargeC m * chiralityM m * (cliffChargeC m)ᴴ =
      ((-1 : ℂ) ^ m) • (chiralityM m)ᵀ := by
  have hprod_unit : ∀ (L : List (Fin m)),
      let P := (L.map fun j ↦ cliffGammaEven m ⟨2 * j.val + 1, by omega⟩).prod
      P * Pᴴ = 1 ∧ Pᴴ * P = 1 ∧
        P * chiralityM m = ((-1 : ℂ) ^ L.length) • (chiralityM m * P) := by
    intro L; induction L with
    | nil => simp
    | cons j tl ih =>
        rcases ih with ⟨ihU, ihU2, ihG⟩
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        refine ⟨?_, ?_, ?_⟩
        · rw [Matrix.conjTranspose_mul, cliffGammaEven_hermitian]
          calc cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod *
                ((tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prodᴴ *
                  cliffGammaEven m ⟨2 * j.val + 1, by omega⟩)
              = cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                ((tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod *
                  (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prodᴴ) *
                cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [ihU, Matrix.mul_one, cliffGammaEven_mul_self]
        · rw [Matrix.conjTranspose_mul, cliffGammaEven_hermitian]
          calc (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prodᴴ *
                cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                (cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                  (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod)
              = (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prodᴴ *
                (cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                  cliffGammaEven m ⟨2 * j.val + 1, by omega⟩) *
                (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by
                  omega⟩).prod := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [cliffGammaEven_mul_self, Matrix.mul_one, ihU2]
        · have hanti : cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ * chiralityM m =
              -(chiralityM m * cliffGammaEven m ⟨2 * j.val + 1, by omega⟩) := by
            rw [chiralityM_anticomm_gamma, neg_neg]
          calc cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod * chiralityM m
              = cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                ((tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by
                  omega⟩).prod * chiralityM m) := by
                rw [Matrix.mul_assoc]
            _ = cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                (((-1 : ℂ) ^ tl.length) • (chiralityM m *
                  (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod)) := by rw [ihG]
            _ = ((-1 : ℂ) ^ tl.length) • ((cliffGammaEven m ⟨2 * j.val + 1, by
                omega⟩ * chiralityM m) *
                  (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod) := by
                rw [Algebra.mul_smul_comm, Matrix.mul_assoc]
            _ = ((-1 : ℂ) ^ tl.length * (-1 : ℂ)) •
                  (chiralityM m * (cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ *
                    (tl.map fun l ↦ cliffGammaEven m ⟨2 * l.val + 1, by omega⟩).prod)) := by
                rw [hanti, neg_mul, smul_neg, ← neg_smul, neg_eq_neg_one_mul,
                  mul_comm (-1 : ℂ), Matrix.mul_assoc]
  rcases hprod_unit (List.finRange m) with ⟨hCU, hCU2, hCG⟩
  rw [List.length_finRange] at hCG
  refine ⟨hCU, hCU2, fun a ↦ ?_, ?_⟩
  · have hcomm_list : ∀ (L : List (Fin m)), L.Nodup →
        let P := (L.map fun j ↦ cliffGammaEven m ⟨2 * j.val + 1, by omega⟩).prod
        P * cliffGammaEven m a =
          (if ∃ j ∈ L, (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = a then
            (-1 : ℂ) ^ (L.length - 1) else (-1 : ℂ) ^ L.length) • (cliffGammaEven m a * P) := by
      intro L hnd; induction L with
      | nil => simp
      | cons j tl ih =>
          rw [List.nodup_cons] at hnd
          have ihtl := ih hnd.2
          dsimp only at ihtl ⊢
          simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
          by_cases hja : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = a
          · have hnot : ¬ ∃ l ∈ tl, (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m)) = a := by
              rintro ⟨l, hl, hla⟩; apply hnd.1
              have heq : j = l := Fin.ext (by
                have := congrArg Fin.val (hja.trans hla.symm); dsimp only at this; omega)
              rwa [heq]
            rw [ite_eq_right hnot] at ihtl
            have hex : ∃ l ∈ j :: tl, (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m)) = a :=
              ⟨j, List.mem_cons_self, hja⟩
            rw [ite_eq_left hex, Matrix.mul_assoc, ihtl, Algebra.mul_smul_comm, ← Matrix.mul_assoc,
              hja, Matrix.mul_assoc]
          · have hanti : cliffGammaEven m ⟨2 * j.val + 1, by omega⟩ * cliffGammaEven m a =
                -(cliffGammaEven m a * cliffGammaEven m ⟨2 * j.val + 1, by omega⟩) :=
              eq_neg_of_add_eq_zero_left (cliffGammaEven_anticomm m hja)
            by_cases hex_tl : ∃ l ∈ tl, (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m)) = a
            · have hex : ∃ l ∈ j :: tl, (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m)) = a := by
                rcases hex_tl with ⟨l, hl, hla⟩; exact ⟨l, List.mem_cons_of_mem _ hl, hla⟩
              have htl_pos : 1 ≤ tl.length := List.length_pos_of_mem hex_tl.choose_spec.1
              rw [ite_eq_left hex_tl] at ihtl
              rw [ite_eq_left hex, Matrix.mul_assoc, ihtl, Algebra.mul_smul_comm,
                ← Matrix.mul_assoc,
                hanti, neg_mul, smul_neg, ← neg_smul, Matrix.mul_assoc]
              congr 1
              have hexp : tl.length = (tl.length - 1) + 1 := by omega
              conv_rhs => rw [hexp, pow_succ]
              ring
            · have hnot : ¬ ∃ l ∈ j :: tl, (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m)) = a := by
                rintro ⟨l, hl, hla⟩; rcases List.mem_cons.mp hl with rfl | hltl
                · exact hja hla
                · exact hex_tl ⟨l, hltl, hla⟩
              rw [ite_eq_right hex_tl] at ihtl
              rw [ite_eq_right hnot, Matrix.mul_assoc, ihtl, Algebra.mul_smul_comm,
                ← Matrix.mul_assoc,
                hanti, neg_mul, smul_neg, ← neg_smul, Matrix.mul_assoc, pow_succ]
              congr 1; ring
    have hcomm := hcomm_list (List.finRange m) (List.nodup_finRange m)
    dsimp only at hcomm
    rw [List.length_finRange] at hcomm
    rw [cliffGammaEven_transpose m a]
    by_cases hpar : a.val % 2 = 0
    · have hnot : ¬ ∃ j ∈ List.finRange m, (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = a := by
        rintro ⟨j, _, hj⟩; have := congrArg Fin.val hj; dsimp only at this; omega
      rw [ite_eq_right hnot] at hcomm
      rw [ite_eq_left hpar]
      unfold cliffChargeC
      rw [hcomm, Algebra.smul_mul_assoc, Matrix.mul_assoc, hCU, Matrix.mul_one]
    · let j0 : Fin m := ⟨a.val / 2, by omega⟩
      have hex : ∃ j ∈ List.finRange m, (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = a :=
        ⟨j0, List.mem_finRange j0, Fin.ext (by dsimp [j0]; omega)⟩
      have hm_pos : 1 ≤ m := by have := a.isLt; omega
      rw [ite_eq_left hex] at hcomm
      rw [ite_eq_right hpar, smul_neg]
      unfold cliffChargeC
      rw [hcomm, Algebra.smul_mul_assoc, Matrix.mul_assoc, hCU, Matrix.mul_one, ← neg_smul]
      congr 1
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ]
      ring
  · rw [chiralityM_transpose]
    unfold cliffChargeC
    rw [hCG, Algebra.smul_mul_assoc, Matrix.mul_assoc, hCU, Matrix.mul_one]

/-! ### 3b. General Clifford Spin Group Builder (`cliffSpinSubgroup` & `cliffSpinToSO`) -/

/-- Bundles `n` pairwise anticommuting Hermitian involutory Clifford matrices on `ℂ^d`, equipped
with a unitary charge-transpose matrix `C` satisfying `C * (γ_a * γ_b) * Cᴴ = -(γ_a * γ_b)ᵀ`. -/
structure CliffordSystem (n d : ℕ) where
  gamma : Fin n → Matrix (Fin d) (Fin d) ℂ
  hermitian : ∀ a, (gamma a)ᴴ = gamma a
  mul_self : ∀ a, gamma a * gamma a = 1
  anticomm : ∀ {a b}, a ≠ b → gamma a * gamma b + gamma b * gamma a = 0
  chargeC : Matrix (Fin d) (Fin d) ℂ
  chargeC_unit : chargeC * chargeCᴴ = 1 ∧ chargeCᴴ * chargeC = 1
  chargeC_biv : ∀ {a b}, a ≠ b →
    chargeC * (gamma a * gamma b) * chargeCᴴ = -(gamma a * gamma b)ᵀ

abbrev CliffBivIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

private lemma exp_conj_mem_closed_submodule {d : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hV_cl : IsClosed (V : Set (Matrix (Fin d) (Fin d) ℂ)))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX_skew : Xᴴ = -X)
    (had_V : ∀ M ∈ V, X * M - M * X ∈ V)
    {M₀ : Matrix (Fin d) (Fin d) ℂ} (hM₀_mem : M₀ ∈ V) :
    NormedSpace.exp X * (M₀ * NormedSpace.exp (-X)) ∈ V := by
  let C_step (s : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    (NormedSpace.exp (s • X) * M) * NormedSpace.exp (-(s • X))
  let T_step (s : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    M + s • (X * M - M * X)
  let C_iter (s : ℝ) : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun k ↦ Nat.rec M₀ (fun _ acc ↦ C_step s acc) k
  let T_iter (s : ℝ) : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun k ↦ Nat.rec M₀ (fun _ acc ↦ T_step s acc) k
  have hT_mem : ∀ (s : ℝ) (k : ℕ), T_iter s k ∈ V := fun s k ↦ by
    induction k with
    | zero => exact hM₀_mem
    | succ k ih => exact V.add_mem ih (V.smul_mem s (had_V _ ih))
  have hC_isom : ∀ (s : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (C_step s A - C_step s B) = frobNorm (A - B) := fun s A B ↦ by
    let us := expUnitary (s • X) (skew_real_smul s hX_skew)
    let us_inv := expUnitary (-(s • X)) (by
      rw [Matrix.conjTranspose_neg, skew_real_smul s hX_skew, neg_neg])
    have hid : C_step s A - C_step s B = (us.1 * (A - B)) * us_inv.1 := by
      change (NormedSpace.exp (s • X) * A) * NormedSpace.exp (-(s • X)) -
        (NormedSpace.exp (s • X) * B) * NormedSpace.exp (-(s • X)) =
        (NormedSpace.exp (s • X) * (A - B)) * NormedSpace.exp (-(s • X))
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hid, frobNorm_unitary_mul_right _ us_inv, frobNorm_unitary_mul_left us]
  have hC_iter : ∀ (s : ℝ) (k : ℕ),
      C_iter s k =
        (NormedSpace.exp (((k : ℝ) * s) • X) * M₀) * NormedSpace.exp (-(((k : ℝ) * s) • X)) :=
          fun s k ↦ by
    induction k with
    | zero => simp [C_iter]
    | succ k ih =>
        change C_step s (C_iter s k) = _
        rw [ih]
        dsimp only [C_step]
        have hc1 : Commute (s • X) (((k : ℝ) * s) • X) := by
          change (s • X) * (((k : ℝ) * s) • X) = (((k : ℝ) * s) • X) * (s • X)
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm s]
        have hc2 : Commute (-(((k : ℝ) * s) • X)) (-(s • X)) := by
          change (-(((k : ℝ) * s) • X)) * (-(s • X)) = (-(s • X)) * (-(((k : ℝ) * s) • X))
          simp only [neg_mul, Matrix.mul_neg, neg_neg, hc1.eq]
        have hadd1 : s • X + ((k : ℝ) * s) • X = (((k + 1 : ℕ) : ℝ) * s) • X := by
          rw [← add_smul]; congr 1; push_cast; ring
        have hadd2 : -(((k : ℝ) * s) • X) + -(s • X) = -((((k + 1 : ℕ) : ℝ) * s) • X) := by
          rw [← neg_add, ← add_smul]; congr 2; push_cast; ring
        calc (NormedSpace.exp (s • X) * ((NormedSpace.exp (((k : ℝ) * s) • X) * M₀) *
              NormedSpace.exp (-(((k : ℝ) * s) • X)))) * NormedSpace.exp (-(s • X))
            = ((NormedSpace.exp (s • X) * NormedSpace.exp (((k : ℝ) * s) • X)) * M₀) *
              (NormedSpace.exp (-(((k : ℝ) * s) • X)) * NormedSpace.exp (-(s • X))) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [← Matrix.exp_add_of_commute _ _ hc1,
              ← Matrix.exp_add_of_commute _ _ hc2, hadd1, hadd2]
  let B₀ : ℝ := Real.exp (2 * frobNorm X) * frobNorm M₀
  have hexp_pow : ∀ (x : ℝ) (m : ℕ), (Real.exp x) ^ m = Real.exp ((m : ℝ) * x) := fun x m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← Real.exp_add]; congr 1; push_cast; ring
  have hT_norm : ∀ {s : ℝ}, 0 ≤ s → ∀ (k : ℕ), (k : ℝ) * s ≤ 1 →
      frobNorm (T_iter s k) ≤ B₀ := by
    intro s hs0 k hks
    have hpow : ∀ m : ℕ, frobNorm (T_iter s m) ≤ (1 + 2 * s * frobNorm X) ^ m * frobNorm M₀ :=
      fun m ↦ by
      induction m with
      | zero => simp [T_iter]
      | succ m ih =>
          change frobNorm (T_step s (T_iter s m)) ≤ _
          dsimp only [T_step]
          set Y := T_iter s m
          have hcomm_bd : frobNorm (X * Y - Y * X) ≤ 2 * frobNorm X * frobNorm Y := by
            have h1 := frobNorm_sub_le (X * Y) (Y * X)
            have h2 := frobNorm_mul_le X Y
            have h3 := frobNorm_mul_le Y X
            linarith
          have hstep : frobNorm (Y + s • (X * Y - Y * X)) ≤ (1 + 2 * s * frobNorm X) *
            frobNorm Y := by
            have h1 := frobNorm_add_le Y (s • (X * Y - Y * X))
            rw [frobNorm_smul, abs_of_nonneg hs0] at h1
            have h2 := mul_le_mul_of_nonneg_left hcomm_bd hs0
            linarith
          calc frobNorm (Y + s • (X * Y - Y * X))
              ≤ (1 + 2 * s * frobNorm X) * ((1 + 2 * s * frobNorm X) ^ m * frobNorm M₀) :=
                hstep.trans (mul_le_mul_of_nonneg_left ih (by
                  have := frobNorm_nonneg X; positivity))
            _ = (1 + 2 * s * frobNorm X) ^ (m + 1) * frobNorm M₀ := by rw [pow_succ']; ring
    have h1 : 1 + 2 * s * frobNorm X ≤ Real.exp (2 * s * frobNorm X) := by
      linarith [Real.add_one_le_exp (2 * s * frobNorm X)]
    have h2 : (1 + 2 * s * frobNorm X) ^ k ≤ Real.exp (2 * frobNorm X) := by
      calc (1 + 2 * s * frobNorm X) ^ k
          ≤ (Real.exp (2 * s * frobNorm X)) ^ k :=
            pow_le_pow_left₀ (by have := frobNorm_nonneg X; positivity) h1 k
        _ = Real.exp ((k : ℝ) * (2 * s * frobNorm X)) := hexp_pow _ k
        _ ≤ Real.exp (2 * frobNorm X) := Real.exp_le_exp.mpr (by
            have hX0 := frobNorm_nonneg X
            have heq : (k : ℝ) * (2 * s * frobNorm X) = ((k : ℝ) * s) * (2 * frobNorm X) := by
              ring
            rw [heq]; exact mul_le_of_le_one_left (by positivity) hks)
    exact (hpow k).trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg M₀))
  let K_X : ℝ := frobNorm X ^ 2 +
    frobNorm X ^ 2 * Real.exp (frobNorm X) * (1 + frobNorm X * (1 + frobNorm X *
      Real.exp (frobNorm X))) +
    (1 + frobNorm X) * (frobNorm X ^ 2 * Real.exp (frobNorm X))
  have hKX_nn : 0 ≤ K_X := by have := frobNorm_nonneg X; dsimp [K_X]; positivity
  have herr_tendsto : Tendsto (fun N : ℕ ↦
      frobNorm (T_iter (1 / (N + 1 : ℝ)) (N + 1) -
        (NormedSpace.exp X * M₀) * NormedSpace.exp (-X))) atTop (𝓝 0) := by
    have hbd : ∀ N : ℕ,
        frobNorm (T_iter (1 / (N + 1 : ℝ)) (N + 1) -
          (NormedSpace.exp X * M₀) * NormedSpace.exp (-X)) ≤
        (1 / (N + 1 : ℝ)) * (K_X * B₀) := fun N ↦ by
      let s : ℝ := 1 / (N + 1 : ℝ)
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have hs_le1 : s ≤ 1 := by
        dsimp [s]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
      have hiter_bd : ∀ k : ℕ, k ≤ N + 1 →
          frobNorm (C_iter s k - T_iter s k) ≤ (k : ℝ) * (s ^ 2 * (K_X * B₀)) := by
        intro k hk; induction k with
        | zero => simp [C_iter, T_iter]
        | succ m ih =>
            have hm_le : m ≤ N + 1 := Nat.le_of_succ_le hk
            have hms_le : (m : ℝ) * s ≤ 1 := by
              dsimp [s]; rw [mul_one_div]
              exact div_le_one_of_le₀ (by exact_mod_cast hm_le) (by positivity)
            change frobNorm (C_step s (C_iter s m) - T_step s (T_iter s m)) ≤ _
            set Cm := C_iter s m
            set Tm := T_iter s m
            have hid : C_step s Cm - T_step s Tm =
                (C_step s Cm - C_step s Tm) + (C_step s Tm - T_step s Tm) := by abel
            rw [hid]
            have ht := frobNorm_add_le (C_step s Cm - C_step s Tm) (C_step s Tm - T_step s Tm)
            rw [hC_isom s Cm Tm] at ht
            have had := ad_exp_sub_commutator_bound X Tm hs_pos.le hs_le1
            have had_eq : C_step s Tm - T_step s Tm =
                (NormedSpace.exp (s • X) * Tm) * NormedSpace.exp (-(s • X)) - Tm - s • (X *
                  Tm - Tm * X) := by
              dsimp [C_step, T_step]; abel
            have had_rhs : s ^ 2 * (frobNorm X ^ 2 * frobNorm Tm +
                frobNorm X ^ 2 * Real.exp (frobNorm X) * frobNorm Tm *
                  (1 + frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X))) +
                (1 + frobNorm X) * frobNorm Tm * (frobNorm X ^ 2 * Real.exp (frobNorm X))) =
                s ^ 2 * (K_X * frobNorm Tm) := by dsimp [K_X]; ring
            rw [← had_eq, had_rhs] at had
            have had_B₀ : frobNorm (C_step s Tm - T_step s Tm) ≤ s ^ 2 * (K_X * B₀) :=
              had.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hT_norm hs_pos.le m hms_le) hKX_nn) (by positivity))
            have hih := ih hm_le
            push_cast
            linarith
      have htop := hiter_bd (N + 1) le_rfl
      have hmul1 : ((N + 1 : ℕ) : ℝ) * s = 1 := by
        dsimp [s]; push_cast; exact mul_one_div_cancel (by positivity)
      have hC_end : C_iter s (N + 1) = (NormedSpace.exp X * M₀) * NormedSpace.exp (-X) := by
        rw [hC_iter s (N + 1), hmul1, one_smul]
      rw [hC_end, frobNorm_sub_rev] at htop
      have hsimp : ((N + 1 : ℕ) : ℝ) * (s ^ 2 * (K_X * B₀)) = s * (K_X * B₀) := by
        calc ((N + 1 : ℕ) : ℝ) * (s ^ 2 * (K_X * B₀))
            = (((N + 1 : ℕ) : ℝ) * s) * (s * (K_X * B₀)) := by ring
          _ = s * (K_X * B₀) := by rw [hmul1, one_mul]
      rwa [hsimp] at htop
    have hzero : Tendsto (fun N : ℕ ↦ (1 / (N + 1 : ℝ)) * (K_X * B₀)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (K_X * B₀)
    exact squeeze_zero (fun _ ↦ frobNorm_nonneg _) hbd hzero
  have hT_tendsto : Tendsto (fun N : ℕ ↦ T_iter (1 / (N + 1 : ℝ)) (N + 1)) atTop
      (𝓝 ((NormedSpace.exp X * M₀) * NormedSpace.exp (-X))) :=
    tendsto_matrix_of_tendsto_frobNorm herr_tendsto
  have hT_tendsto' : Tendsto (fun N : ℕ ↦ T_iter (1 / (N + 1 : ℝ)) (N + 1)) atTop
      (𝓝 (NormedSpace.exp X * (M₀ * NormedSpace.exp (-X)))) := by
    simpa only [Matrix.mul_assoc] using hT_tendsto
  exact hV_cl.mem_of_tendsto hT_tendsto' (Filter.Eventually.of_forall fun N ↦ hT_mem _ (N + 1))

section GeneralCliffordSpin

variable {n d : ℕ} (S : CliffordSystem n d)

private lemma CliffordSystem.anti_swap {a b : Fin n} (hab : a ≠ b) :
    S.gamma b * S.gamma a = -(S.gamma a * S.gamma b) :=
  eq_neg_of_add_eq_zero_right (S.anticomm hab)

private lemma CliffordSystem.bivector_skew_and_sq {a b : Fin n} (hab : a ≠ b) :
    (S.gamma a * S.gamma b)ᴴ = -(S.gamma a * S.gamma b) ∧
    (S.gamma a * S.gamma b) * (S.gamma a * S.gamma b) = -1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, S.hermitian, S.hermitian, S.anti_swap hab]
  · calc (S.gamma a * S.gamma b) * (S.gamma a * S.gamma b)
        = S.gamma a * (S.gamma b * S.gamma a) * S.gamma b := by simp only [Matrix.mul_assoc]
      _ = -((S.gamma a * S.gamma a) * (S.gamma b * S.gamma b)) := by
          rw [S.anti_swap hab]; simp only [Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [S.mul_self, S.mul_self, Matrix.one_mul]

private lemma CliffordSystem.gamma_frobInner (a b : Fin n) :
    frobInner (S.gamma a) (S.gamma b) = if a = b then (d : ℝ) else 0 := by
  unfold frobInner
  rw [S.hermitian]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, S.mul_self, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  · rw [ite_eq_right hab]
    have htr : Matrix.trace (S.gamma a * S.gamma b) = -Matrix.trace (S.gamma a * S.gamma b) := by
      conv_lhs => rw [Matrix.trace_mul_comm, S.anti_swap hab, Matrix.trace_neg]
    have h0 : Matrix.trace (S.gamma a * S.gamma b) = 0 :=
      (mul_eq_zero.mp (by
        linear_combination htr : (2 : ℂ) * Matrix.trace (S.gamma a * S.gamma b) =
          0)).resolve_left (by norm_num)
    rw [h0, Complex.zero_re]


/-- Real Lie algebra spanned by Clifford bivectors `γ_a * γ_b` (`a < b`). -/
def cliffLieAlg : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) :=
  Submodule.span ℝ (Set.range fun p : CliffBivIdx n ↦ S.gamma p.1.1 * S.gamma p.1.2)

private lemma cliffBiv_mem {a b : Fin n} (hab : a ≠ b) :
    S.gamma a * S.gamma b ∈ cliffLieAlg S := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact Submodule.subset_span ⟨⟨(a, b), hlt⟩, rfl⟩
  · have hmem : S.gamma b * S.gamma a ∈ cliffLieAlg S :=
      Submodule.subset_span ⟨⟨(b, a), hgt⟩, rfl⟩
    rw [S.anti_swap hab.symm]
    exact (cliffLieAlg S).neg_mem hmem

private lemma cliffLieAlg_skew {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ cliffLieAlg S) :
    Xᴴ = -X := by
  refine Submodule.span_induction ?_ (by simp)
    (fun A B _ _ hA hB ↦ by rw [Matrix.conjTranspose_add, hA, hB, neg_add])
    (fun r A _ hA ↦ by rw [Matrix.conjTranspose_smul, star_trivial, hA, smul_neg]) hX
  rintro _ ⟨p, rfl⟩
  exact (S.bivector_skew_and_sq (ne_of_lt p.2)).1

/-- Closed subgroup of `U(d)` generated by Clifford bivector exponentials `exp(X)` (`X ∈ cliffLieAlg
  S`). -/
def cliffSpinSubgroup : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
  subgroupTopClosure (Subgroup.closure
    {u : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, u.1 = NormedSpace.exp X})

instance instCompactSpaceCliffSpin : CompactSpace (cliffSpinSubgroup S) :=
  isCompact_iff_compactSpace.mp (isClosed_subgroupTopClosure _).isCompact

instance instSecondCountableCliffSpin : SecondCountableTopology (cliffSpinSubgroup S) := by
  have emb : Topology.IsInducing (fun g : cliffSpinSubgroup S ↦
    (g.1.1 : Matrix (Fin d) (Fin d) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact emb.secondCountableTopology

instance instMeasurableSpaceCliffSpin : MeasurableSpace (cliffSpinSubgroup S) :=
  borel (cliffSpinSubgroup S)
instance instBorelSpaceCliffSpin : BorelSpace (cliffSpinSubgroup S) := ⟨rfl⟩

def cliffSpinExp {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ cliffLieAlg S) (t : ℝ) :
    cliffSpinSubgroup S :=
  ⟨expUnitary (t • X) (skew_real_smul t (cliffLieAlg_skew S hX)),
    subset_closure (Subgroup.subset_closure ⟨t • X, (cliffLieAlg S).smul_mem t hX, rfl⟩)⟩

private theorem connectedSpace_cliffSpin : ConnectedSpace (cliffSpinSubgroup S) := by
  have : Nonempty (cliffSpinSubgroup S) := ⟨1⟩
  let C : Subgroup (cliffSpinSubgroup S) :=
    { carrier := connectedComponent (1 : cliffSpinSubgroup S)
      one_mem' := mem_connectedComponent
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul : IsPreconnected ((fun x : cliffSpinSubgroup S ↦ a *
          x) '' connectedComponent 1) :=
          isPreconnected_connectedComponent.image _ (continuous_const.mul
            continuous_id).continuousOn
        have hsub := hmul.subset_connectedComponent ⟨1, mem_connectedComponent, mul_one a⟩
        have hab_mem : a * b ∈ connectedComponent a := hsub ⟨b, hb, rfl⟩
        rwa [← connectedComponent_eq ha] at hab_mem
      inv_mem' := fun {a} ha ↦ by
        have hinv : IsPreconnected ((fun x : cliffSpinSubgroup S ↦ x⁻¹) '' connectedComponent 1) :=
          isPreconnected_connectedComponent.image _ continuous_inv.continuousOn
        exact hinv.subset_connectedComponent ⟨1, mem_connectedComponent, inv_one⟩ ⟨a, ha, rfl⟩ }
  have hC_cl : IsClosed (C : Set (cliffSpinSubgroup S)) := isClosed_connectedComponent
  have hgen : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (hX : X ∈ cliffLieAlg S),
      cliffSpinExp S hX 1 ∈ C := fun X hX ↦ by
    let γ : ℝ → cliffSpinSubgroup S := fun s ↦ cliffSpinExp S hX s
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_matrix_exp.comp (continuous_id.smul continuous_const)) _)
          _
    have hγ0 : γ 0 = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp ((0 : ℝ) • X) = 1; simp
    exact (isConnected_range hγ_cont).isPreconnected.subset_connectedComponent ⟨0, hγ0⟩ ⟨1, rfl⟩
  have hall : ∀ u : cliffSpinSubgroup S, u ∈ C := fun u ↦ by
    let Tset : Set (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.val '' (C : Set (cliffSpinSubgroup S))
    have hT_cl : IsClosed Tset := (hC_cl.isCompact.image continuous_subtype_val).isClosed
    have hgen_sub : Subgroup.closure
        {w : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, w.1 = NormedSpace.exp X} ≤
        C.map (cliffSpinSubgroup S).subtype := by
      rw [Subgroup.closure_le]
      rintro w ⟨X, hX, hw⟩
      refine ⟨cliffSpinExp S hX 1, hgen X hX, ?_⟩
      apply Subtype.ext; change NormedSpace.exp ((1 : ℝ) • X) = w.1; rw [one_smul, hw]
    have hmemT : u.1 ∈ Tset := by
      have heq : (C.map (cliffSpinSubgroup S).subtype : Set _) = Tset := rfl
      rw [← heq]
      exact closure_minimal hgen_sub (heq.symm ▸ hT_cl) u.2
    rcases hmemT with ⟨v, hvC, hvu⟩
    exact (Subtype.ext hvu) ▸ hvC
  have htop : connectedComponent (1 : cliffSpinSubgroup S) = Set.univ :=
    Set.eq_univ_iff_forall.mpr hall
  exact { toPreconnectedSpace := ⟨htop ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨1⟩ }

/-- Every `u ∈ cliffSpinSubgroup S` preserves the charge-transpose bilinear form `uᵀ * C * u = C`.
-/
private lemma cliffSpin_charge_transpose (u : cliffSpinSubgroup S) :
    u.1.1ᵀ * S.chargeC * u.1.1 = S.chargeC := by
  rcases S.chargeC_unit with ⟨hCU, hCU2⟩
  have hcl : IsClosed {w : Matrix.unitaryGroup (Fin d) ℂ | w.1ᵀ * S.chargeC * w.1 = S.chargeC} := by
    have hT : Continuous (fun w : Matrix.unitaryGroup (Fin d) ℂ ↦ w.1ᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
    exact isClosed_eq ((hT.mul continuous_const).mul continuous_subtype_val) continuous_const
  refine closure_minimal ?_ hcl u.2
  have hsub : Subgroup.closure
      {w : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, w.1 = NormedSpace.exp X} ≤
      { carrier := {w | w.1ᵀ * S.chargeC * w.1 = S.chargeC}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          change (x.1 * y.1)ᵀ * S.chargeC * (x.1 * y.1) = S.chargeC
          rw [Matrix.transpose_mul]
          calc y.1ᵀ * x.1ᵀ * S.chargeC * (x.1 * y.1)
              = y.1ᵀ * (x.1ᵀ * S.chargeC * x.1) * y.1 := by simp only [Matrix.mul_assoc]
            _ = S.chargeC := by rw [hx, hy]
        inv_mem' := fun {x} hx ↦ by
          have h2 : x.1 * (x⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = 1 := by
            rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
          have h2T : ((x⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1)ᵀ * x.1ᵀ = 1 := by
            rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
          change ((x⁻¹).1)ᵀ * S.chargeC * (x⁻¹).1 = S.chargeC
          calc ((x⁻¹).1)ᵀ * S.chargeC * (x⁻¹).1
              = ((x⁻¹).1)ᵀ * (x.1ᵀ * S.chargeC * x.1) * (x⁻¹).1 := by rw [hx]
            _ = (((x⁻¹).1)ᵀ * x.1ᵀ) * S.chargeC * (x.1 * (x⁻¹).1) := by simp only [Matrix.mul_assoc]
            _ = S.chargeC := by rw [h2T, h2, Matrix.one_mul, Matrix.mul_one] } := by
    rw [Subgroup.closure_le]
    rintro w ⟨X, hX, hw⟩
    change w.1ᵀ * S.chargeC * w.1 = S.chargeC
    rw [hw]
    have hCX : S.chargeC * X * S.chargeCᴴ = -Xᵀ := by
      refine Submodule.span_induction ?_ (by simp)
        (fun A B _ _ hA hB ↦ by
          rw [Matrix.mul_add, Matrix.add_mul, hA, hB, Matrix.transpose_add, neg_add])
        (fun r A _ hA ↦ by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hA, Matrix.transpose_smul,
            smul_neg]) hX
      rintro _ ⟨p, rfl⟩
      exact S.chargeC_biv (ne_of_lt p.2)
    have hpow : ∀ k : ℕ, S.chargeC * X ^ k * S.chargeCᴴ = (-Xᵀ) ^ k := fun k ↦ by
      induction k with
      | zero => simp [hCU]
      | succ k ih =>
          rw [pow_succ, pow_succ, ← ih, ← hCX]
          calc S.chargeC * (X ^ k * X) * S.chargeCᴴ
              = S.chargeC * X ^ k * (S.chargeCᴴ * S.chargeC) * X * S.chargeCᴴ := by
                rw [hCU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (S.chargeC * X ^ k * S.chargeCᴴ) * (S.chargeC * X * S.chargeCᴴ) := by
                simp only [Matrix.mul_assoc]
    have hpowT : ∀ k : ℕ, (X ^ k)ᵀ = (Xᵀ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ, Matrix.transpose_mul, ih]
    let φ1 : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun A ↦ S.chargeC * A * S.chargeCᴴ, map_zero' := by simp,
        map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
    have h1 := (matrix_exp_hasSum X).map φ1 ((continuous_const.mul continuous_id).mul
      continuous_const)
    have h2 := matrix_exp_hasSum (-Xᵀ)
    have hconj_exp : S.chargeC * NormedSpace.exp X * S.chargeCᴴ = NormedSpace.exp (-Xᵀ) := by
      refine (h1.congr_fun fun k ↦ ?_).unique h2
      change (k.factorial : ℚ)⁻¹ • (-Xᵀ) ^ k = S.chargeC * ((k.factorial : ℚ)⁻¹ • X ^ k) *
        S.chargeCᴴ
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hpow k]
    let φT : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
      { toFun := Matrix.transpose, map_zero' := Matrix.transpose_zero, map_add' :=
        Matrix.transpose_add }
    have hT_cont : Continuous (Matrix.transpose : Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin d) (Fin d) ℂ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    have hexpT : (NormedSpace.exp X)ᵀ = NormedSpace.exp (Xᵀ) := by
      refine (((matrix_exp_hasSum X).map φT hT_cont).congr_fun fun k ↦
        ?_).unique (matrix_exp_hasSum (Xᵀ))
      change (k.factorial : ℚ)⁻¹ • (Xᵀ) ^ k = ((k.factorial : ℚ)⁻¹ • X ^ k)ᵀ
      rw [Matrix.transpose_smul, hpowT k]
    have hcancel : NormedSpace.exp (Xᵀ) * NormedSpace.exp (-Xᵀ) = 1 := by
      have hc : Commute (Xᵀ) (-Xᵀ) := by change Xᵀ * -Xᵀ = -Xᵀ * Xᵀ; simp
      rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
    have hmulR : S.chargeC * NormedSpace.exp X = NormedSpace.exp (-Xᵀ) * S.chargeC := by
      calc S.chargeC * NormedSpace.exp X
          = S.chargeC * NormedSpace.exp X * (S.chargeCᴴ * S.chargeC) := by rw [hCU2, Matrix.mul_one]
        _ = (S.chargeC * NormedSpace.exp X * S.chargeCᴴ) * S.chargeC := by
            simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (-Xᵀ) * S.chargeC := by rw [hconj_exp]
    calc (NormedSpace.exp X)ᵀ * S.chargeC * NormedSpace.exp X
        = NormedSpace.exp (Xᵀ) * (S.chargeC * NormedSpace.exp X) := by rw [hexpT, Matrix.mul_assoc]
      _ = (NormedSpace.exp (Xᵀ) * NormedSpace.exp (-Xᵀ)) * S.chargeC := by
          rw [hmulR, Matrix.mul_assoc]
      _ = S.chargeC := by rw [hcancel, Matrix.one_mul]
  exact hsub

/-- Every `u ∈ cliffSpinSubgroup S` preserves the real linear span of `{S.gamma a}` under
  conjugation. -/
private lemma cliffSpin_preserves_gammaSpan (u : cliffSpinSubgroup S) (b : Fin n) :
    u.1.1 * S.gamma b * u.1.1ᴴ ∈ Submodule.span ℝ (Set.range S.gamma) := by
  let V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) := Submodule.span ℝ (Set.range S.gamma)
  have hV_cl : IsClosed (V : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    Submodule.closed_of_finiteDimensional V
  have hcl : IsClosed {w : Matrix.unitaryGroup (Fin d) ℂ | ∀ c : Fin n, w.1 * S.gamma c *
    w.1ᴴ ∈ V} := by
    have heq : {w : Matrix.unitaryGroup (Fin d) ℂ | ∀ c : Fin n, w.1 * S.gamma c * w.1ᴴ ∈ V} =
        ⋂ c : Fin n, {w | w.1 * S.gamma c * w.1ᴴ ∈ V} := by ext w; simp
    rw [heq]
    exact isClosed_iInter fun c ↦ hV_cl.preimage
      ((continuous_subtype_val.mul continuous_const).mul (continuous_star.comp
        continuous_subtype_val))
  have hmem_all : ∀ c : Fin n, u.1.1 * S.gamma c * u.1.1ᴴ ∈ V := by
    refine closure_minimal ?_ hcl u.2
    have hV_mul : ∀ (w : Matrix.unitaryGroup (Fin d) ℂ),
        (∀ c, w.1 * S.gamma c * w.1ᴴ ∈ V) → ∀ M ∈ V, w.1 * M * w.1ᴴ ∈ V := fun w hw M hM ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun A B _ _ hA hB ↦ by rw [Matrix.mul_add, Matrix.add_mul]; exact V.add_mem hA hB)
        (fun r A _ hA ↦ by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; exact V.smul_mem r hA) hM
      rintro _ ⟨c, rfl⟩; exact hw c
    have hsub : Subgroup.closure
        {w : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, w.1 = NormedSpace.exp X} ≤
        { carrier := {w | ∀ c, w.1 * S.gamma c * w.1ᴴ ∈ V}
          one_mem' := fun c ↦ by
            change (1 : Matrix _ _ ℂ) * S.gamma c * (1 : Matrix _ _ ℂ)ᴴ ∈ V
            rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
            exact Submodule.subset_span ⟨c, rfl⟩
          mul_mem' := fun {x y} hx hy c ↦ by
            change (x.1 * y.1) * S.gamma c * (x.1 * y.1)ᴴ ∈ V
            rw [Matrix.conjTranspose_mul]
            have heq : (x.1 * y.1) * S.gamma c * (y.1ᴴ * x.1ᴴ) =
                x.1 * (y.1 * S.gamma c * y.1ᴴ) * x.1ᴴ := by simp only [Matrix.mul_assoc]
            rw [heq]; exact hV_mul x hx _ (hy c)
          inv_mem' := fun {x} hx c ↦ by
            have hinv : (x⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = x.1ᴴ := rfl
            let T : V →ₗ[ℝ] V :=
              { toFun := fun M ↦ ⟨x.1 * M.1 * x.1ᴴ, hV_mul x hx M.1 M.2⟩
                map_add' := fun A B ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
                map_smul' := fun r A ↦ Subtype.ext (by
                  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]) }
            have hT_inj : Function.Injective T := fun A B hAB ↦ by
              have heq : x.1 * A.1 * x.1ᴴ = x.1 * B.1 * x.1ᴴ := congrArg Subtype.val hAB
              have hL : x.1ᴴ * x.1 = 1 := (Unitary.mem_iff.mp x.2).1
              have hsimp : ∀ M : Matrix (Fin d) (Fin d) ℂ, x.1ᴴ * (x.1 * M * x.1ᴴ) * x.1 = M :=
                fun M ↦ by
                calc x.1ᴴ * (x.1 * M * x.1ᴴ) * x.1 = (x.1ᴴ * x.1) * M * (x.1ᴴ * x.1) := by
                       simp only [Matrix.mul_assoc]
                  _ = M := by rw [hL, Matrix.one_mul, Matrix.mul_one]
              have h1 := congrArg (fun M ↦ x.1ᴴ * M * x.1) heq
              rw [hsimp A.1, hsimp B.1] at h1
              exact Subtype.ext h1
            obtain ⟨M, hM⟩ := (LinearMap.injective_iff_surjective.mp hT_inj) ⟨S.gamma c,
              Submodule.subset_span ⟨c, rfl⟩⟩
            have hMeq : x.1 * M.1 * x.1ᴴ = S.gamma c := congrArg Subtype.val hM
            change (x⁻¹).1 * S.gamma c * (x⁻¹).1ᴴ ∈ V
            rw [hinv, Matrix.conjTranspose_conjTranspose, ← hMeq]
            have hL : x.1ᴴ * x.1 = 1 := (Unitary.mem_iff.mp x.2).1
            have hsimp : x.1ᴴ * (x.1 * M.1 * x.1ᴴ) * x.1 = M.1 := by
              calc x.1ᴴ * (x.1 * M.1 * x.1ᴴ) * x.1 = (x.1ᴴ * x.1) * M.1 * (x.1ᴴ * x.1) := by
                     simp only [Matrix.mul_assoc]
                _ = M.1 := by rw [hL, Matrix.one_mul, Matrix.mul_one]
            rw [hsimp]; exact M.2 } := by
      rw [Subgroup.closure_le]
      rintro w ⟨X, hX, hw⟩ c
      have had_V : ∀ M ∈ V, X * M - M * X ∈ V := fun M hM ↦ by
        refine Submodule.span_induction (p := fun A _ ↦ A * M - M * A ∈ V) ?_ (by simp)
          (fun A B _ _ hA hB ↦ by
            have heq : (A + B) * M - M * (A + B) = (A * M - M * A) + (B * M - M * B) := by
              rw [Matrix.add_mul, Matrix.mul_add]; abel
            rw [heq]; exact V.add_mem hA hB)
          (fun r A _ hA ↦ by
            have heq : (r • A) * M - M * (r • A) = r • (A * M - M * A) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
            rw [heq]; exact V.smul_mem r hA) hX
        rintro _ ⟨p, rfl⟩
        refine Submodule.span_induction (p := fun B _ ↦ (S.gamma p.1.1 * S.gamma p.1.2) * B - B *
          (S.gamma p.1.1 * S.gamma p.1.2) ∈ V)
          ?_ (by simp)
          (fun A B _ _ hA hB ↦ by
            have heq : (S.gamma p.1.1 * S.gamma p.1.2) * (A + B) - (A + B) * (S.gamma p.1.1 *
              S.gamma p.1.2) =
                ((S.gamma p.1.1 * S.gamma p.1.2) * A - A * (S.gamma p.1.1 * S.gamma p.1.2)) +
                ((S.gamma p.1.1 * S.gamma p.1.2) * B - B * (S.gamma p.1.1 * S.gamma p.1.2)) := by
              rw [Matrix.mul_add, Matrix.add_mul]; abel
            rw [heq]; exact V.add_mem hA hB)
          (fun r A _ hA ↦ by
            have heq : (S.gamma p.1.1 * S.gamma p.1.2) * (r • A) - (r • A) * (S.gamma p.1.1 *
              S.gamma p.1.2) =
                r • ((S.gamma p.1.1 * S.gamma p.1.2) * A - A * (S.gamma p.1.1 * S.gamma p.1.2)) :=
                  by
              rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
            rw [heq]; exact V.smul_mem r hA) hM
        rintro _ ⟨a, rfl⟩
        by_cases h1 : a = p.1.1
        · rw [h1]
          have heq : (S.gamma p.1.1 * S.gamma p.1.2) * S.gamma p.1.1 -
              S.gamma p.1.1 * (S.gamma p.1.1 * S.gamma p.1.2) = (-2 : ℝ) • S.gamma p.1.2 := by
            rw [Matrix.mul_assoc, S.anti_swap (ne_of_lt p.2), Matrix.mul_neg, ← Matrix.mul_assoc,
              S.mul_self, Matrix.one_mul]
            ext i j; simp [Complex.real_smul]; ring
          rw [heq]; exact V.smul_mem _ (Submodule.subset_span ⟨p.1.2, rfl⟩)
        · by_cases h2 : a = p.1.2
          · rw [h2]
            have heq : (S.gamma p.1.1 * S.gamma p.1.2) * S.gamma p.1.2 -
                S.gamma p.1.2 * (S.gamma p.1.1 * S.gamma p.1.2) = (2 : ℝ) • S.gamma p.1.1 := by
              rw [Matrix.mul_assoc, S.mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
                S.anti_swap (ne_of_lt p.2), neg_mul, Matrix.mul_assoc, S.mul_self,
                Matrix.mul_one, sub_neg_eq_add]
              ext i j; simp [Complex.real_smul]; ring
            rw [heq]; exact V.smul_mem _ (Submodule.subset_span ⟨p.1.1, rfl⟩)
          · have heq : (S.gamma p.1.1 * S.gamma p.1.2) * S.gamma a -
                S.gamma a * (S.gamma p.1.1 * S.gamma p.1.2) = 0 := by
              rw [Matrix.mul_assoc, S.anti_swap h2, Matrix.mul_neg, ← Matrix.mul_assoc,
                S.anti_swap h1, neg_mul, neg_neg, Matrix.mul_assoc, sub_self]
            rw [heq]; exact V.zero_mem
      have hX_skew : Xᴴ = -X := cliffLieAlg_skew S hX
      have hwH : w.1ᴴ = NormedSpace.exp (-X) := by
        have hl : w.1ᴴ * w.1 = 1 := (Unitary.mem_iff.mp w.2).1
        have hexp : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
          have hc : Commute X (-X) := by change X * -X = -X * X; simp
          rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
        calc w.1ᴴ = w.1ᴴ * (NormedSpace.exp X * NormedSpace.exp (-X)) := by
               rw [hexp, Matrix.mul_one]
          _ = (w.1ᴴ * w.1) * NormedSpace.exp (-X) := by rw [← hw, ← Matrix.mul_assoc]
          _ = NormedSpace.exp (-X) := by rw [hl, Matrix.one_mul]
      rw [hwH, hw, Matrix.mul_assoc]
      exact exp_conj_mem_closed_submodule hV_cl hX_skew had_V (Submodule.subset_span ⟨c, rfl⟩)
    exact hsub
  exact hmem_all b

/-- Vector-representation matrix `(1 / d) * ⟨γ_a, u γ_b uᴴ⟩_F` induced by `u ∈ cliffSpinSubgroup S`.
-/
def cliffVecMat (u : cliffSpinSubgroup S) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ (((1 / (d : ℝ)) * frobInner (S.gamma a) (u.1.1 * S.gamma b * u.1.1ᴴ) : ℝ) : ℂ)

/-- Canonical continuous double-cover homomorphism `cliffSpinToSO : cliffSpinSubgroup S →* SONGroup
  n`
for any `CliffordSystem n d` with `1 ≤ d`. -/
def cliffSpinToSO (hd : 1 ≤ d) : cliffSpinSubgroup S →* SONGroup n :=
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspan_gamma : ∀ M ∈ Submodule.span ℝ (Set.range S.gamma),
      M = ∑ a : Fin n, ((1 / (d : ℝ)) * frobInner (S.gamma a) M) • S.gamma a := by
    intro M hM
    refine Submodule.span_induction ?_ (by simp [frobInner_zero_right])
      (fun A B _ _ hA hB ↦ by
        simp only [frobInner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
        rw [← hA, ← hB])
      (fun r A _ hA ↦ by
        simp only [frobInner_smul_right, mul_left_comm (1 / (d : ℝ)) r]
        conv_rhs => arg 2; ext a; rw [mul_smul]
        rw [← Finset.smul_sum, ← hA]) hM
    rintro _ ⟨a, rfl⟩
    rw [Finset.sum_eq_single a]
    · rw [S.gamma_frobInner, ite_eq_left rfl, one_div_mul_cancel hd_pos.ne', one_smul]
    · intro b _ hba; rw [S.gamma_frobInner, ite_eq_right hba, mul_zero, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hmul : ∀ u v : cliffSpinSubgroup S, cliffVecMat S (u * v) = cliffVecMat S u *
    cliffVecMat S v := by
    intro u v; ext a b
    have hsp := hspan_gamma _ (cliffSpin_preserves_gammaSpan S v b)
    have hconj : (u * v).1.1 * S.gamma b * (u * v).1.1ᴴ =
        ∑ c : Fin n, ((1 / (d : ℝ)) * frobInner (S.gamma c) (v.1.1 * S.gamma b * v.1.1ᴴ)) •
          (u.1.1 * S.gamma c * u.1.1ᴴ) := by
      have huv : (u * v).1.1 * S.gamma b * (u * v).1.1ᴴ =
          u.1.1 * (v.1.1 * S.gamma b * v.1.1ᴴ) * u.1.1ᴴ := by
        change (u.1.1 * v.1.1) * S.gamma b * (u.1.1 * v.1.1)ᴴ = _
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [huv]
      conv_lhs => arg 1; arg 2; rw [hsp]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp only [cliffVecMat, Matrix.of_apply, Matrix.mul_apply, hconj, frobInner_sum_right,
      Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hone : cliffVecMat S 1 = 1 := by
    ext a b; simp only [cliffVecMat, Matrix.of_apply]
    change (((1 / (d : ℝ)) * frobInner (S.gamma a) (1 * S.gamma b * 1ᴴ) : ℝ) : ℂ) = _
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, S.gamma_frobInner]
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, one_div_mul_cancel hd_pos.ne']; simp
    · rw [ite_eq_right h, mul_zero]; simp [Matrix.one_apply_ne h]
  have hH : ∀ u : cliffSpinSubgroup S, (cliffVecMat S u)ᴴ = cliffVecMat S u⁻¹ := by
    intro u; ext a b
    simp only [cliffVecMat, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal]
    have huinv : (u⁻¹).1.1 = u.1.1ᴴ := rfl
    congr 2; rw [huinv, Matrix.conjTranspose_conjTranspose]
    unfold frobInner
    rw [S.hermitian, S.hermitian]
    have htr : Matrix.trace (S.gamma b * (u.1.1 * S.gamma a * u.1.1ᴴ)) =
        Matrix.trace (S.gamma a * (u.1.1ᴴ * S.gamma b * u.1.1)) := by
      rw [Matrix.mul_assoc u.1.1, ← Matrix.mul_assoc (S.gamma b), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [htr]
  have hcont : Continuous (cliffVecMat S) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    have hcu : Continuous (fun u : cliffSpinSubgroup S ↦ (u.1.1 : Matrix _ _ ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hconj : Continuous (fun u : cliffSpinSubgroup S ↦ u.1.1 * S.gamma b * u.1.1ᴴ) :=
      (hcu.mul continuous_const).mul (continuous_star.comp hcu)
    have htr : Continuous (fun u : cliffSpinSubgroup S ↦ Matrix.trace ((S.gamma a)ᴴ * (u.1.1 *
      S.gamma b * u.1.1ᴴ))) := by
      unfold Matrix.trace; refine continuous_finsetSum _ fun r _ ↦ ?_
      exact (continuous_apply r).comp ((continuous_apply r).comp (continuous_const.mul hconj))
    exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp htr))
  { toFun := fun u ↦
      have hunit : cliffVecMat S u * (cliffVecMat S u)ᴴ = 1 := by
        rw [hH u, ← hmul, mul_inv_cancel, hone]
      have him : ∀ a b : Fin n, (cliffVecMat S u a b).im = 0 := fun _ _ ↦ Complex.ofReal_im _
      have hdet_im : ∀ v : cliffSpinSubgroup S, ((cliffVecMat S v).det).im = 0 := fun v ↦ by
        rw [Matrix.det_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hp : ∀ T : Finset (Fin n), (∏ i ∈ T, cliffVecMat S v (σ i) i).im = 0 := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              have ha_im : (cliffVecMat S v (σ a) a).im = 0 := Complex.ofReal_im _
              rw [Finset.prod_insert ha, Complex.mul_im, ha_im, ih]; ring
        rw [Units.smul_def, zsmul_eq_mul, Complex.mul_im, Complex.intCast_im, hp Finset.univ]; ring
      have hdet_sq : ∀ v : cliffSpinSubgroup S, ((cliffVecMat S v).det).re ^ 2 = 1 := fun v ↦ by
        have hv : cliffVecMat S v * (cliffVecMat S v)ᴴ = 1 := by
          rw [hH v, ← hmul, mul_inv_cancel, hone]
        have hHT : (cliffVecMat S v)ᴴ = (cliffVecMat S v)ᵀ := by
          ext a b; simp [cliffVecMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]
        rw [hHT] at hv
        have hd' := congrArg Matrix.det hv
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hd'
        have hre := congrArg Complex.re hd'
        rw [sq, Complex.mul_re, hdet_im v] at hre; simpa [sq] using hre
      have hdet1 : (cliffVecMat S u).det = 1 := by
        have : ConnectedSpace (cliffSpinSubgroup S) := connectedSpace_cliffSpin S
        let f : cliffSpinSubgroup S → ℝ := fun v ↦ ((cliffVecMat S v).det).re
        have hf_cont : Continuous f := Complex.continuous_re.comp (Continuous.matrix_det hcont)
        have hre1 : f u = 1 := by
          rcases sq_eq_one_iff.mp (hdet_sq u) with h1 | hm1
          · exact h1
          · exfalso
            have hmem0 : (0 : ℝ) ∈ Set.Icc (f u) (f 1) := by
              dsimp [f]
              rw [hm1, hone, Matrix.det_one, Complex.one_re]; norm_num
            obtain ⟨v, hv⟩ := (isConnected_range hf_cont).isPreconnected.Icc_subset ⟨u, rfl⟩ ⟨1,
              rfl⟩ hmem0
            have hsq := hdet_sq v; change f v ^ 2 = 1 at hsq; rw [hv] at hsq; norm_num at hsq
        exact Complex.ext hre1 (hdet_im u)
      ⟨⟨cliffVecMat S u, Matrix.mem_unitaryGroup_iff.mpr hunit⟩, ⟨him, hdet1⟩⟩
    map_one' := son_ext hone
    map_mul' := fun u v ↦ son_ext (hmul u v) }

private lemma continuous_cliffSpinToSO (hd : 1 ≤ d) : Continuous (cliffSpinToSO S hd) := by
  have hind : Topology.IsInducing (fun R : SONGroup n ↦ (R.1.1 : Matrix (Fin n) (Fin n) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  have hcu : Continuous (fun u : cliffSpinSubgroup S ↦ (u.1.1 : Matrix _ _ ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hconj : Continuous (fun u : cliffSpinSubgroup S ↦ u.1.1 * S.gamma b * u.1.1ᴴ) :=
    (hcu.mul continuous_const).mul (continuous_star.comp hcu)
  have htr : Continuous (fun u : cliffSpinSubgroup S ↦ Matrix.trace ((S.gamma a)ᴴ * (u.1.1 *
    S.gamma b * u.1.1ᴴ))) := by
    unfold Matrix.trace; refine continuous_finsetSum _ fun r _ ↦ ?_
    exact (continuous_apply r).comp ((continuous_apply r).comp (continuous_const.mul hconj))
  exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp htr))

/-- Surjectivity of `cliffSpinToSO` and exact center pullback for `3 ≤ n` and `1 ≤ d`. -/
private lemma cliffSpinToSO_surjective_and_center (hn : 3 ≤ n) (hd : 1 ≤ d) :
    Function.Surjective (cliffSpinToSO S hd) ∧
    (Subgroup.center (SONGroup n)).comap (cliffSpinToSO S hd) =
      Subgroup.center (cliffSpinSubgroup S) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrot : ∀ (a b : Fin n) (hab : a ≠ b) (θ : ℝ),
      ∃ u : cliffSpinSubgroup S, cliffSpinToSO S hd u = soRot2D n a b hab θ := by
    intro a b hab θ
    let u := cliffSpinExp S (cliffBiv_mem S hab) (-(θ / 2))
    refine ⟨u, son_ext ?_⟩
    have hu_val : u.1.1 = (Real.cos (θ / 2) : ℂ) • 1 - (Real.sin (θ / 2) : ℂ) • (S.gamma a *
      S.gamma b) := by
      change NormedSpace.exp ((-(θ / 2)) • _) = _
      rw [exp_smul_of_sq_eq_neg_one _ (S.bivector_skew_and_sq hab).2 (-(θ / 2))]
      simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
    have huH_val : u.1.1ᴴ = (Real.cos (θ / 2) : ℂ) • 1 + (Real.sin (θ / 2) : ℂ) • (S.gamma a *
      S.gamma b) := by
      rw [hu_val, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (S.bivector_skew_and_sq hab).1]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_neg, sub_neg_eq_add]
    have hcos2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
      have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact h.symm
    have hsin2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
      have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact h.symm
    have hact : ∀ c : Fin n, u.1.1 * S.gamma c * u.1.1ᴴ =
        if c = a then (Real.cos θ : ℂ) • S.gamma a + (Real.sin θ : ℂ) • S.gamma b
        else if c = b then (-(Real.sin θ : ℂ)) • S.gamma a + (Real.cos θ : ℂ) • S.gamma b
        else S.gamma c := by
      intro c; rw [huH_val, hu_val]
      by_cases hca : c = a
      · subst hca; rw [ite_eq_left rfl]
        have hba : (S.gamma c * S.gamma b) * S.gamma c = -S.gamma b := by
          rw [Matrix.mul_assoc, S.anti_swap hab, Matrix.mul_neg, ← Matrix.mul_assoc, S.mul_self,
            Matrix.one_mul]
        have hba2 : S.gamma c * (S.gamma c * S.gamma b) = S.gamma b := by
          rw [← Matrix.mul_assoc, S.mul_self, Matrix.one_mul]
        have hba3 : (-S.gamma b) * (S.gamma c * S.gamma b) = S.gamma c := by
          rw [neg_mul, ← Matrix.mul_assoc, S.anti_swap hab, neg_mul, neg_neg, Matrix.mul_assoc,
            S.mul_self, Matrix.mul_one]
        simp only [Matrix.sub_mul, Matrix.mul_add, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hba, hba2, hba3]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul]
        have h1 : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) *
          (Real.sin (θ / 2) : ℂ) = (Real.cos θ : ℂ) := by
          exact_mod_cast (by simpa [sq] using hcos2)
        have h2 : 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
          exact_mod_cast hsin2
        linear_combination S.gamma c i j * h1 + S.gamma b i j * h2
      · by_cases hcb : c = b
        · subst hcb; rw [ite_eq_right hca, ite_eq_left rfl]
          have hab1 : (S.gamma a * S.gamma c) * S.gamma c = S.gamma a := by
            rw [Matrix.mul_assoc, S.mul_self, Matrix.mul_one]
          have hab2 : S.gamma c * (S.gamma a * S.gamma c) = -S.gamma a := by
            rw [← Matrix.mul_assoc, S.anti_swap hab, neg_mul, Matrix.mul_assoc, S.mul_self,
              Matrix.mul_one]
          have hab3 : S.gamma a * (S.gamma a * S.gamma c) = S.gamma c := by
            rw [← Matrix.mul_assoc, S.mul_self, Matrix.one_mul]
          simp only [Matrix.sub_mul, Matrix.mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hab1, hab2, hab3]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
            smul_eq_mul]
          have h1 : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) *
            (Real.sin (θ / 2) : ℂ) = (Real.cos θ : ℂ) := by
            exact_mod_cast (by simpa [sq] using hcos2)
          have h2 : 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
            exact_mod_cast hsin2
          linear_combination S.gamma c i j * h1 - S.gamma a i j * h2
        · rw [ite_eq_right hca, ite_eq_right hcb]
          have hcomm_c : (S.gamma a * S.gamma b) * S.gamma c = S.gamma c * (S.gamma a *
            S.gamma b) := by
            rw [Matrix.mul_assoc, S.anti_swap hcb, Matrix.mul_neg, ← Matrix.mul_assoc,
              S.anti_swap hca, neg_mul, neg_neg, Matrix.mul_assoc]
          have h1 : ((Real.cos (θ / 2) : ℂ) • 1 - (Real.sin (θ / 2) : ℂ) • (S.gamma a *
            S.gamma b)) * S.gamma c =
              S.gamma c * ((Real.cos (θ / 2) : ℂ) • 1 - (Real.sin (θ / 2) : ℂ) • (S.gamma a *
                S.gamma b)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
                hcomm_c]
          have huH : u.1.1 * u.1.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.1.2
          rw [h1, Matrix.mul_assoc, ← hu_val, ← huH_val, huH, Matrix.mul_one]
    ext r c
    change (((1 / (d : ℝ)) * frobInner (S.gamma r) (u.1.1 * S.gamma c * u.1.1ᴴ) : ℝ) : ℂ) =
      embedMat2x2 a b hab _ r c
    rw [hact c, embedMat2x2_apply]
    have hrc_smul : ∀ (x : ℝ) (M : Matrix (Fin d) (Fin d) ℂ), (x : ℂ) • M = x • M :=
      fun x M ↦ by ext i j; simp [Complex.real_smul]
    by_cases hca : c = a
    · subst hca; rw [ite_eq_left rfl, hrc_smul, hrc_smul, frobInner_add_right,
        frobInner_smul_right, frobInner_smul_right, S.gamma_frobInner, S.gamma_frobInner]
      by_cases hrc : r = c
      · subst hrc; rw [ite_eq_left rfl, ite_eq_right hab, mul_zero, add_zero, mul_left_comm,
          one_div_mul_cancel hd_pos.ne', mul_one]; simp
      · by_cases hrb : r = b
        · subst hrb; rw [ite_eq_right hab.symm, ite_eq_left rfl, mul_zero, zero_add, mul_left_comm,
            one_div_mul_cancel hd_pos.ne', mul_one]; simp [hab.symm]
        · rw [ite_eq_right hrc, ite_eq_right hrb, mul_zero, mul_zero, add_zero, mul_zero]
          simp [hrc, hrb]
    · by_cases hcb : c = b
      · subst hcb; rw [ite_eq_right hca, ite_eq_left rfl, ← Complex.ofReal_neg, hrc_smul, hrc_smul,
          frobInner_add_right, frobInner_smul_right, frobInner_smul_right, S.gamma_frobInner,
            S.gamma_frobInner]
        by_cases hra : r = a
        · subst hra; rw [ite_eq_left rfl, ite_eq_right hab, mul_zero, add_zero, mul_left_comm,
            one_div_mul_cancel hd_pos.ne', mul_one]; simp [hab.symm]
        · by_cases hrc : r = c
          · subst hrc
            rw [ite_eq_right hab.symm, ite_eq_left rfl, mul_zero, zero_add, mul_left_comm,
              one_div_mul_cancel hd_pos.ne', mul_one]; simp [hab.symm]
          · rw [ite_eq_right hra, ite_eq_right hrc, mul_zero, mul_zero, add_zero, mul_zero]
            simp [hra, hrc]
      · rw [ite_eq_right hca, ite_eq_right hcb, S.gamma_frobInner]
        by_cases hrc : r = c
        · subst hrc; rw [ite_eq_left rfl, one_div_mul_cancel hd_pos.ne']; simp [hca, hcb]
        · rw [ite_eq_right hrc, mul_zero]
          by_cases hra : r = a <;> by_cases hrb : r = b <;> simp [hrc, hca, hcb, hra, hrb]
  have hsurj : Function.Surjective (cliffSpinToSO S hd) := fun R ↦ by
    have hle : Subgroup.closure {r : SONGroup n | ∃ (a b : Fin n) (hab : a ≠ b) (θ : ℝ),
        r = soRot2D n a b hab θ} ≤ (cliffSpinToSO S hd).range := by
      rw [Subgroup.closure_le]; rintro _ ⟨a, b, hab, θ, rfl⟩; exact hrot a b hab θ
    exact hle (son_mem_closure_soRot2D n (by omega) R)
  refine ⟨hsurj, le_antisymm ?_ ?_⟩
  · intro u hu
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff] at hu
    have hschur := (sonFundRep_isSubspaceIrreducible n hn).toIsSchurIrreducible
    obtain ⟨c, hc⟩ := hschur (cliffVecMat S u) fun R ↦ by
      change R.1.1 * (cliffSpinToSO S hd u).1.1 = (cliffSpinToSO S hd u).1.1 * R.1.1
      simpa [son_coe_mul] using congrArg (fun x : SONGroup n ↦ x.1.1) (hu R)
    have hc_real : c.im = 0 := by
      have hi := congrArg Complex.im (congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩)
      have h0im : (cliffVecMat S u ⟨0, by omega⟩ ⟨0, by omega⟩).im = 0 := Complex.ofReal_im _
      rw [h0im, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
      exact hi.symm
    have hexp_gamma : ∀ M ∈ Submodule.span ℝ (Set.range S.gamma),
        M = ∑ a : Fin n, ((1 / (d : ℝ)) * frobInner (S.gamma a) M) • S.gamma a := by
      intro M hM
      refine Submodule.span_induction ?_ (by simp [frobInner_zero_right])
        (fun A B _ _ hA hB ↦ by
          simp only [frobInner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
          rw [← hA, ← hB])
        (fun r A _ hA ↦ by
          simp only [frobInner_smul_right, mul_left_comm (1 / (d : ℝ)) r]
          conv_rhs => arg 2; ext a; rw [mul_smul]
          rw [← Finset.smul_sum, ← hA]) hM
      rintro _ ⟨a, rfl⟩
      rw [Finset.sum_eq_single a]
      · rw [S.gamma_frobInner, ite_eq_left rfl, one_div_mul_cancel hd_pos.ne', one_smul]
      · intro b _ hba; rw [S.gamma_frobInner, ite_eq_right hba, mul_zero, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have huc_act : ∀ b : Fin n, u.1.1 * S.gamma b * u.1.1ᴴ = (c.re : ℝ) • S.gamma b := fun b ↦ by
      rw [hexp_gamma _ (cliffSpin_preserves_gammaSpan S u b), Finset.sum_eq_single b]
      · have hbb := congrArg Complex.re (congrFun (congrFun hc b) b)
        have hre_lhs : (cliffVecMat S u b b).re =
            (1 / (d : ℝ)) * frobInner (S.gamma b) (u.1.1 * S.gamma b * u.1.1ᴴ) :=
              Complex.ofReal_re _
        rw [hre_lhs, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hbb
        rw [hbb]
      · intro a _ hab
        have hab0 := congrArg Complex.re (congrFun (congrFun hc a) b)
        have hre_lhs : (cliffVecMat S u a b).re =
            (1 / (d : ℝ)) * frobInner (S.gamma a) (u.1.1 * S.gamma b * u.1.1ᴴ) :=
              Complex.ofReal_re _
        rw [hre_lhs, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero,
          Complex.zero_re] at hab0
        rw [hab0, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hc_sq : c.re * c.re = 1 := by
      have hu1 := Matrix.mem_unitaryGroup_iff.mp (cliffSpinToSO S hd u).1.2
      have h00 := congrArg Complex.re (congrFun (congrFun hu1 ⟨0, by omega⟩) ⟨0, by omega⟩)
      change ((cliffVecMat S u * (cliffVecMat S u)ᴴ) ⟨0, by omega⟩ ⟨0, by omega⟩).re = 1 at h00
      rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq] at h00
      simpa [Complex.star_def, Complex.mul_re, hc_real] using h00
    have hu_comm_biv : ∀ a b : Fin n,
        u.1.1 * (S.gamma a * S.gamma b) = (S.gamma a * S.gamma b) * u.1.1 := fun a b ↦ by
      have huH : u.1.1ᴴ * u.1.1 = 1 := (Unitary.mem_iff.mp u.1.2).1
      have h1 : u.1.1 * (S.gamma a * S.gamma b) * u.1.1ᴴ = S.gamma a * S.gamma b := by
        calc u.1.1 * (S.gamma a * S.gamma b) * u.1.1ᴴ
            = (u.1.1 * S.gamma a * u.1.1ᴴ) * (u.1.1 * S.gamma b * u.1.1ᴴ) := by
              calc u.1.1 * (S.gamma a * S.gamma b) * u.1.1ᴴ
                  = u.1.1 * S.gamma a * (u.1.1ᴴ * u.1.1) * S.gamma b * u.1.1ᴴ := by
                    rw [huH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = (u.1.1 * S.gamma a * u.1.1ᴴ) * (u.1.1 * S.gamma b * u.1.1ᴴ) := by
                    simp only [Matrix.mul_assoc]
          _ = S.gamma a * S.gamma b := by
              rw [huc_act a, huc_act b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
                hc_sq, one_smul]
      have h2 := congrArg (· * u.1.1) h1
      simpa [Matrix.mul_assoc, huH] using h2
    rw [Subgroup.mem_center_iff]
    intro g; apply Subtype.ext; apply Subtype.ext
    have hcl : IsClosed {w : Matrix.unitaryGroup (Fin d) ℂ | w.1 * u.1.1 = u.1.1 * w.1} :=
      isClosed_eq (continuous_subtype_val.mul continuous_const) (continuous_const.mul
        continuous_subtype_val)
    refine closure_minimal ?_ hcl g.2
    have hsub : Subgroup.closure
        {w : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, w.1 = NormedSpace.exp X} ≤
        { carrier := {w | w.1 * u.1.1 = u.1.1 * w.1}
          one_mem' := by simp
          mul_mem' := fun {x y} hx hy ↦ by
            change (x.1 * y.1) * u.1.1 = u.1.1 * (x.1 * y.1)
            rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]
          inv_mem' := fun {x} hx ↦ by
            have h1 : (x⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * x.1 = 1 := by
              rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
            have h2 : x.1 * (x⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = 1 := by
              rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
            change (x⁻¹).1 * u.1.1 = u.1.1 * (x⁻¹).1
            calc (x⁻¹).1 * u.1.1 = (x⁻¹).1 * u.1.1 * (x.1 * (x⁻¹).1) := by rw [h2, Matrix.mul_one]
              _ = (x⁻¹).1 * (u.1.1 * x.1) * (x⁻¹).1 := by simp only [Matrix.mul_assoc]
              _ = (x⁻¹).1 * (x.1 * u.1.1) * (x⁻¹).1 := by rw [← hx]
              _ = ((x⁻¹).1 * x.1) * u.1.1 * (x⁻¹).1 := by simp only [Matrix.mul_assoc]
              _ = u.1.1 * (x⁻¹).1 := by rw [h1, Matrix.one_mul] } := by
      rw [Subgroup.closure_le]
      rintro w ⟨X, hX, hw⟩
      change w.1 * u.1.1 = u.1.1 * w.1
      rw [hw]
      have hXu : X * u.1.1 = u.1.1 * X := by
        refine Submodule.span_induction ?_ (by simp)
          (fun A B _ _ hA hB ↦ by rw [Matrix.add_mul, Matrix.mul_add, hA, hB])
          (fun r A _ hA ↦ by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hA]) hX
        rintro _ ⟨p, rfl⟩; exact (hu_comm_biv p.1.1 p.1.2).symm
      have hpow : ∀ k : ℕ, X ^ k * u.1.1 = u.1.1 * X ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Matrix.mul_assoc, hXu, ← Matrix.mul_assoc, ih,
          Matrix.mul_assoc]
      let φL : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
        { toFun := fun A ↦ A * u.1.1, map_zero' := Matrix.zero_mul _, map_add' := fun _ _ ↦
          Matrix.add_mul _ _ _ }
      let φR : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
        { toFun := fun A ↦ u.1.1 * A, map_zero' := Matrix.mul_zero _, map_add' := Matrix.mul_add _ }
      have hL := (matrix_exp_hasSum X).map φL (continuous_id.mul continuous_const)
      have hR := (matrix_exp_hasSum X).map φR (continuous_const.mul continuous_id)
      exact (hL.congr_fun fun k ↦ by
        change u.1.1 * ((k.factorial : ℚ)⁻¹ • X ^ k) = ((k.factorial : ℚ)⁻¹ • X ^ k) * u.1.1
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hpow k]).unique hR
    exact hsub
  · intro z hz
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro R; obtain ⟨g, rfl⟩ := hsurj R
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]

/-- Closed normal subgroup dichotomy and adjoint simplicity for `cliffSpinSubgroup S` (`5 ≤ n`, `1 ≤
  d`). -/
private lemma cliffSpin_normal_and_adjointSimple (hn : 5 ≤ n) (hd : 1 ≤ d) :
    (∀ (N : Subgroup (cliffSpinSubgroup S)), N.Normal →
      IsClosed (N : Set (cliffSpinSubgroup S)) →
      N = ⊤ ∨ N ≤ Subgroup.center (cliffSpinSubgroup S)) ∧
    IsSimpleGroup (cliffSpinSubgroup S ⧸ Subgroup.center (cliffSpinSubgroup S)) := by
  obtain ⟨hsurj, hcent⟩ := cliffSpinToSO_surjective_and_center S (by omega) hd
  refine ⟨fun N hN hN_cl ↦ ?_, ?_⟩
  · let M : Subgroup (SONGroup n) := N.map (cliffSpinToSO S hd)
    have hM_norm : M.Normal := hN.map (cliffSpinToSO S hd) hsurj
    rcases son_normal_dichotomy n hn M hM_norm with htop | hle
    · left
      have hcomm_in_N : ∀ a b : cliffSpinSubgroup S, a * b * a⁻¹ * b⁻¹ ∈ N := fun a b ↦ by
        have haM : cliffSpinToSO S hd a ∈ M := by rw [htop]; trivial
        have hbM : cliffSpinToSO S hd b ∈ M := by rw [htop]; trivial
        rcases haM with ⟨na, hnaN, hna_eq⟩
        rcases hbM with ⟨nb, hnbN, hnb_eq⟩
        have hza : na⁻¹ * a ∈ Subgroup.center (cliffSpinSubgroup S) := by
          rw [← hcent, Subgroup.mem_comap, map_mul, map_inv, hna_eq, inv_mul_cancel]
          exact (Subgroup.center (SONGroup n)).one_mem
        have hzb : nb⁻¹ * b ∈ Subgroup.center (cliffSpinSubgroup S) := by
          rw [← hcent, Subgroup.mem_comap, map_mul, map_inv, hnb_eq, inv_mul_cancel]
          exact (Subgroup.center (SONGroup n)).one_mem
        let za := na⁻¹ * a; let zb := nb⁻¹ * b
        have ha_eq : a = na * za := by simp [za]
        have hb_eq : b = nb * zb := by simp [zb]
        have heq_comm : a * b * a⁻¹ * b⁻¹ = na * nb * na⁻¹ * nb⁻¹ := by
          rw [ha_eq, hb_eq]
          have hza_c := Subgroup.mem_center_iff.mp hza
          have hzb_c := Subgroup.mem_center_iff.mp hzb
          calc (na * za) * (nb * zb) * (na * za)⁻¹ * (nb * zb)⁻¹
              = na * (za * nb) * zb * (za⁻¹ * na⁻¹) * (zb⁻¹ * nb⁻¹) := by group
            _ = na * (nb * za) * zb * (za⁻¹ * na⁻¹) * (zb⁻¹ * nb⁻¹) := by rw [← hza_c nb]
            _ = na * nb * (za * zb) * za⁻¹ * na⁻¹ * zb⁻¹ * nb⁻¹ := by group
            _ = na * nb * (zb * za) * za⁻¹ * na⁻¹ * zb⁻¹ * nb⁻¹ := by rw [← hza_c zb]
            _ = na * nb * (zb * na⁻¹) * zb⁻¹ * nb⁻¹ := by group
            _ = na * nb * (na⁻¹ * zb) * zb⁻¹ * nb⁻¹ := by rw [← hzb_c na⁻¹]
            _ = na * nb * na⁻¹ * nb⁻¹ := by group
        rw [heq_comm]
        simpa [mul_assoc] using N.mul_mem hnaN (hN.conj_mem _ (N.inv_mem hnaN) nb)
      have hbiv_exp_in_N : ∀ (a b : Fin n) (hab : a ≠ b) (t : ℝ),
          cliffSpinExp S (cliffBiv_mem S hab) t ∈ N := fun a b hab t ↦ by
        obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          omega : 0 < ((Finset.univ.erase a).erase b).card)
        have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
        let g := cliffSpinExp S (cliffBiv_mem S hab) (t / 2)
        let h := cliffSpinExp S (cliffBiv_mem S hca.symm) (Real.pi / 2)
        have hh_val : h.1.1 = S.gamma a * S.gamma c := by
          change NormedSpace.exp ((Real.pi / 2) • _) = _
          rw [exp_smul_of_sq_eq_neg_one _ (S.bivector_skew_and_sq hca.symm).2 (Real.pi / 2)]
          simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
        have hh_inv : (h⁻¹).1.1 = -(S.gamma a * S.gamma c) := by
          change h.1.1ᴴ = _; rw [hh_val, (S.bivector_skew_and_sq hca.symm).1]
        have hconj_J : h.1.1 * (S.gamma a * S.gamma b) * (h⁻¹).1.1 = -(S.gamma a * S.gamma b) := by
          rw [hh_val, hh_inv, Matrix.mul_neg]
          calc -((S.gamma a * S.gamma c) * (S.gamma a * S.gamma b) * (S.gamma a * S.gamma c))
              = -(S.gamma a * (S.gamma c * S.gamma a) * S.gamma b * (S.gamma a * S.gamma c)) := by
                simp only [Matrix.mul_assoc]
            _ = (S.gamma a * S.gamma a) * S.gamma c * S.gamma b * (S.gamma a * S.gamma c) := by
                rw [S.anti_swap hca.symm]
                simp only [Matrix.mul_neg, neg_mul, neg_neg, Matrix.mul_assoc]
            _ = S.gamma c * (S.gamma b * S.gamma a) * S.gamma c := by
                rw [S.mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = -(S.gamma c * S.gamma a * S.gamma b * S.gamma c) := by
                rw [S.anti_swap hab]; simp only [Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
            _ = S.gamma a * S.gamma c * (S.gamma b * S.gamma c) := by
                rw [S.anti_swap hca.symm]; simp only [neg_mul, neg_neg, Matrix.mul_assoc]
            _ = -(S.gamma a * (S.gamma c * S.gamma c) * S.gamma b) := by
                rw [S.anti_swap hcb]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = -(S.gamma a * S.gamma b) := by rw [S.mul_self, Matrix.mul_one]
        have hcomm_eq : g * h * g⁻¹ * h⁻¹ = cliffSpinExp S (cliffBiv_mem S hab) t := by
          apply Subtype.ext; apply Subtype.ext
          have hg_val : g.1.1 = (Real.cos (t / 2) : ℂ) • 1 + (Real.sin (t / 2) : ℂ) • (S.gamma a *
            S.gamma b) :=
            exp_smul_of_sq_eq_neg_one _ (S.bivector_skew_and_sq hab).2 (t / 2)
          have hginv_val : (g⁻¹).1.1 = (Real.cos (t / 2) : ℂ) • 1 - (Real.sin (t / 2) : ℂ) •
            (S.gamma a * S.gamma b) := by
            change g.1.1ᴴ = _
            rw [hg_val, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_smul,
              Matrix.conjTranspose_one, (S.bivector_skew_and_sq hab).1]
            simp only [Complex.star_def, Complex.conj_ofReal, smul_neg, ← sub_eq_add_neg]
          have hconj_ginv : h.1.1 * (g⁻¹).1.1 * (h⁻¹).1.1 = g.1.1 := by
            have hh1 : h.1.1 * (h⁻¹).1.1 = 1 := by change (h * h⁻¹).1.1 = 1; simp
            rw [hginv_val, Matrix.mul_sub, Matrix.sub_mul, Algebra.mul_smul_comm,
              Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, hh1, hconj_J, smul_neg,
              sub_neg_eq_add, ← hg_val]
          have hcos2 : Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 = Real.cos t := by
            have h1 := Real.cos_two_mul' (t / 2)
            rw [show 2 * (t / 2) = t by ring] at h1; exact h1.symm
          have hsin2 : 2 * Real.sin (t / 2) * Real.cos (t / 2) = Real.sin t := by
            have h1 := Real.sin_two_mul (t / 2)
            rw [show 2 * (t / 2) = t by ring] at h1; exact h1.symm
          change g.1.1 * h.1.1 * (g⁻¹).1.1 * (h⁻¹).1.1 = NormedSpace.exp (t • _)
          rw [exp_smul_of_sq_eq_neg_one _ (S.bivector_skew_and_sq hab).2 t]
          calc g.1.1 * h.1.1 * (g⁻¹).1.1 * (h⁻¹).1.1
              = g.1.1 * (h.1.1 * (g⁻¹).1.1 * (h⁻¹).1.1) := by simp only [Matrix.mul_assoc]
            _ = g.1.1 * g.1.1 := by rw [hconj_ginv]
            _ = (Real.cos t : ℂ) • 1 + (Real.sin t : ℂ) • (S.gamma a * S.gamma b) := by
                rw [hg_val]
                simp only [Matrix.add_mul, Matrix.mul_add, Algebra.smul_mul_assoc,
                  Algebra.mul_smul_comm,
                  Matrix.one_mul, Matrix.mul_one, (S.bivector_skew_and_sq hab).2]
                ext i j
                simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
                  smul_eq_mul]
                have h1 : (Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) *
                  (Real.sin (t / 2) : ℂ) = (Real.cos t : ℂ) := by
                  exact_mod_cast (by simpa [sq] using hcos2)
                have h2 : 2 * (Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) = (Real.sin t : ℂ) :=
                  by exact_mod_cast hsin2
                by_cases hij : i = j
                · rw [ite_eq_left hij]; linear_combination h1 + (S.gamma a * S.gamma b) i j * h2
                · rw [ite_eq_right hij]; linear_combination (S.gamma a * S.gamma b) i j * h2
        exact hcomm_eq ▸ hcomm_in_N g h
      let NU : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) := N.map (cliffSpinSubgroup S).subtype
      have hNU_cl : IsClosed (NU : Set (Matrix.unitaryGroup (Fin d) ℂ)) := by
        have hset : (NU : Set _) = Subtype.val '' (N : Set (cliffSpinSubgroup S)) := by
          ext u; simp [NU]
        rw [hset]; exact (hN_cl.isCompact.image continuous_subtype_val).isClosed
      have hspan_le : cliffLieAlg S ≤ lieTangent NU hNU_cl := by
        rw [cliffLieAlg, Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        exact ⟨(S.bivector_skew_and_sq (ne_of_lt p.2)).1, fun t ↦
          ⟨cliffSpinExp S (cliffBiv_mem S (ne_of_lt p.2)) t,
            hbiv_exp_in_N p.1.1 p.1.2 (ne_of_lt p.2) t, rfl⟩⟩
      have hgen_le : Subgroup.closure
          {u : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, u.1 = NormedSpace.exp X} ≤ NU :=
            by
        rw [Subgroup.closure_le]
        rintro u ⟨X, hX, hu⟩
        obtain ⟨hXsk, hXt⟩ := hspan_le hX
        have hu_eq : u = expUnitary ((1 : ℝ) • X) (skew_real_smul 1 hXsk) :=
          Subtype.ext (by simp [expUnitary_val, hu])
        exact hu_eq ▸ hXt 1
      have hsub_le : ∀ g ∈ cliffSpinSubgroup S, g ∈ NU := by
        have hcl : closure (Subgroup.closure
            {u : Matrix.unitaryGroup (Fin d) ℂ | ∃ X ∈ cliffLieAlg S, u.1 = NormedSpace.exp X} :
              Set (Matrix.unitaryGroup (Fin d) ℂ)) ⊆
            (NU : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
          closure_minimal (fun u hu ↦ hgen_le hu) hNU_cl
        intro g hg
        exact hcl hg
      ext g; simp only [Subgroup.mem_top, iff_true]
      obtain ⟨n', hn'N, hn'_eq⟩ := hsub_le g.1 g.2
      exact (Subtype.ext hn'_eq) ▸ hn'N
    · right; intro x hx; rw [← hcent]; exact hle ⟨x, hx, rfl⟩
  · let f : cliffSpinSubgroup S →* (SONGroup n ⧸ Subgroup.center (SONGroup n)) :=
      (QuotientGroup.mk' (Subgroup.center (SONGroup n))).comp (cliffSpinToSO S hd)
    have hf_surj : Function.Surjective f := QuotientGroup.mk_surjective.comp hsurj
    have hf_ker : f.ker = Subgroup.center (cliffSpinSubgroup S) := by
      ext u; simp only [f, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, ← hcent, Subgroup.mem_comap]
    have heq_adj : (cliffSpinSubgroup S ⧸ Subgroup.center (cliffSpinSubgroup S)) ≃*
        (SONGroup n ⧸ Subgroup.center (SONGroup n)) :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    exact isSimpleGroup_of_equiv heq_adj.symm (pso_isSimpleGroup n hn)

/-- If every `u ∈ ker(cliffSpinToSO S hd)` is a scalar matrix `c • 1`, then `ker(cliffSpinToSO S
  hd)`
has exact cardinality `2` (`{1, -1}`). -/
private lemma cliffSpinToSO_ker_card_two (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hscalar : ∀ u ∈ (cliffSpinToSO S hd).ker, ∃ c : ℂ, u.1.1 = c • 1) :
    Nat.card (cliffSpinToSO S hd).ker = 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  have h01 : a0 ≠ a1 := fun h ↦ by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  let z1 : cliffSpinSubgroup S := cliffSpinExp S (cliffBiv_mem S h01) Real.pi
  have hz1_val : z1.1.1 = -1 := by
    change NormedSpace.exp (Real.pi • (S.gamma a0 * S.gamma a1)) = -1
    rw [exp_smul_of_sq_eq_neg_one _ (S.bivector_skew_and_sq h01).2 Real.pi]
    simp [Real.cos_pi, Real.sin_pi]
  have hz1_ne : z1 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg (fun u : cliffSpinSubgroup S ↦ u.1.1) h) ⟨0, hd⟩) ⟨0,
      hd⟩
    rw [hz1_val] at h00; simp at h00; norm_num at h00
  have hz1_ker : z1 ∈ (cliffSpinToSO S hd).ker := by
    rw [MonoidHom.mem_ker]; apply son_ext
    change cliffVecMat S z1 = (1 : Matrix (Fin n) (Fin n) ℂ)
    ext a b
    change (((1 / (d : ℝ)) * frobInner (S.gamma a) (z1.1.1 * S.gamma b * z1.1.1ᴴ) : ℝ) : ℂ) =
      (1 : Matrix (Fin n) (Fin n) ℂ) a b
    have hconj1 : z1.1.1 * S.gamma b * z1.1.1ᴴ = S.gamma b := by
      rw [hz1_val]; simp
    rw [hconj1, S.gamma_frobInner]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, one_div_mul_cancel hd_pos.ne']; simp
    · rw [ite_eq_right hab, mul_zero]; simp [Matrix.one_apply_ne hab]
  have hmem2 : ∀ u : (cliffSpinToSO S hd).ker, u.1 = 1 ∨ u.1 = z1 := fun ⟨u, hu⟩ ↦ by
    obtain ⟨c, hc⟩ := hscalar u hu
    have hCT := cliffSpin_charge_transpose S u
    rw [hc, Matrix.transpose_smul, Matrix.transpose_one, Algebra.smul_mul_assoc, Matrix.one_mul,
      Algebra.mul_smul_comm, Matrix.mul_one, smul_smul] at hCT
    have hC1 : ((c * c) • S.chargeC) * S.chargeCᴴ = S.chargeC * S.chargeCᴴ :=
      congrArg (· * S.chargeCᴴ) hCT
    rw [Algebra.smul_mul_assoc, S.chargeC_unit.1] at hC1
    have hc2 : c * c = 1 := by
      simpa using congrFun (congrFun hC1 ⟨0, hd⟩) ⟨0, hd⟩
    rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
    · left; apply Subtype.ext; apply Subtype.ext; simpa using hc
    · right; apply Subtype.ext; apply Subtype.ext; simpa [hz1_val] using hc
  let e2 : Bool ≃ (cliffSpinToSO S hd).ker :=
    { toFun := fun b ↦ if b then ⟨z1, hz1_ker⟩ else 1
      invFun := fun u ↦ decide (u.1 = z1)
      left_inv := fun b ↦ by cases b <;> simp [hz1_ne.symm]
      right_inv := fun u ↦ by
        rcases hmem2 u with h1 | h2
        · have hu1 : u = 1 := Subtype.ext h1; subst hu1; simp [hz1_ne.symm]
        · have huz : u = ⟨z1, hz1_ker⟩ := Subtype.ext h2; subst huz; simp }
  rw [← Nat.card_congr e2]; simp

end GeneralCliffordSpin

/-! ### 3c. Concrete Odd Spin Groups `SpinOddGroup r ≤ U(2^r)` (`r ≥ 2`, Series `B_r`) -/

/-- Alias (`CS3`) for the `r`-qubit chirality matrix `Γ` on `ℂ^{2^r}`. -/
abbrev chiralityOpR (r : ℕ) : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ := chiralityM r

/-- `2r + 1` Hermitian involutory anticommuting Clifford matrices on `Fin (2 ^ r)`. -/
def cliffGammaOdd (r : ℕ) (a : Fin (2 * r + 1)) : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ :=
  if h : a.val < 2 * r then cliffGammaEven r ⟨a.val, h⟩ else chiralityM r

/-- Staked alias (`CS3`) for the `2r + 1` Hermitian Clifford matrices on `ℂ^{2^r}`. -/
abbrev cliffordGammaR (r : ℕ) (a : Fin (2 * r + 1)) : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ :=
  cliffGammaOdd r a

/-- Canonical `CliffordSystem (2 * r + 1) (2 ^ r)` for `Spin(2r + 1)`. -/
def spinOddCliffordSystem (r : ℕ) : CliffordSystem (2 * r + 1) (2 ^ r) where
  gamma := cliffGammaOdd r
  hermitian a := by
    unfold cliffGammaOdd; split_ifs with h
    · exact cliffGammaEven_hermitian r _
    · exact chiralityM_hermitian r
  mul_self a := by
    unfold cliffGammaOdd; split_ifs with h
    · exact cliffGammaEven_mul_self r _
    · exact chiralityM_mul_self r
  anticomm {a b} hab := by
    unfold cliffGammaOdd
    split_ifs with ha hb
    · exact cliffGammaEven_anticomm r (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [chiralityM_anticomm_gamma, add_neg_cancel]
    · rw [chiralityM_anticomm_gamma, neg_add_cancel]
    · exfalso; apply hab; apply Fin.ext; omega
  chargeC := cliffChargeC r
  chargeC_unit := ⟨(cliffChargeC_spec r).1, (cliffChargeC_spec r).2.1⟩
  chargeC_biv {a b} hab := by
    rcases cliffChargeC_spec r with ⟨hCU, hCU2, hCe, hCg⟩
    have hsingle : ∀ c : Fin (2 * r + 1),
        cliffChargeC r * cliffGammaOdd r c * (cliffChargeC r)ᴴ =
          ((-1 : ℂ) ^ r) • (cliffGammaOdd r c)ᵀ := fun c ↦ by
      unfold cliffGammaOdd; split_ifs with hc
      · exact hCe ⟨c.val, hc⟩
      · exact hCg
    have hprod : cliffChargeC r * (cliffGammaOdd r a * cliffGammaOdd r b) * (cliffChargeC r)ᴴ =
        (cliffChargeC r * cliffGammaOdd r a * (cliffChargeC r)ᴴ) *
        (cliffChargeC r * cliffGammaOdd r b * (cliffChargeC r)ᴴ) := by
      calc cliffChargeC r * (cliffGammaOdd r a * cliffGammaOdd r b) * (cliffChargeC r)ᴴ
          = cliffChargeC r * cliffGammaOdd r a * ((cliffChargeC r)ᴴ * cliffChargeC r) *
              cliffGammaOdd r b * (cliffChargeC r)ᴴ := by
            rw [hCU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hprod, hsingle a, hsingle b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hsq : ((-1 : ℂ) ^ r) * ((-1 : ℂ) ^ r) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsq, one_smul, ← Matrix.transpose_mul]
    have hanti : cliffGammaOdd r b * cliffGammaOdd r a = -(cliffGammaOdd r a * cliffGammaOdd r b) :=
      by
      unfold cliffGammaOdd; split_ifs with hb ha
      · exact eq_neg_of_add_eq_zero_right
          (cliffGammaEven_anticomm r (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))))
      · rw [chiralityM_anticomm_gamma, neg_neg]
      · rw [chiralityM_anticomm_gamma]
      · exfalso; apply hab; apply Fin.ext; omega
    rw [hanti, Matrix.transpose_neg]

/-- Concrete compact odd spin matrix group `SpinOddGroup r ≤ U(2^r)` (`Spin(2r+1)`, Cartan series
  `B_r`). -/
abbrev SpinOddGroup (r : ℕ) : Type := cliffSpinSubgroup (spinOddCliffordSystem r)

instance (priority := 10000) instGroupSpinOddGroup (r : ℕ) : Group (SpinOddGroup r) :=
  Subgroup.toGroup _
instance (priority := 10000) instMonoidSpinOddGroup (r : ℕ) : Monoid (SpinOddGroup r) :=
  (instGroupSpinOddGroup r).toMonoid
instance (priority := 10000) instMulOneClassSpinOddGroup (r : ℕ) : MulOneClass (SpinOddGroup r) :=
  (instMonoidSpinOddGroup r).toMulOneClass

/-- Fundamental `2^r`-dimensional spinor representation of `SpinOddGroup r`. -/
def spinOddFundRep (r : ℕ) : ContUnitaryRep (SpinOddGroup r) (2 ^ r) where
  ρ g := g.1.1
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary g := Matrix.mem_unitaryGroup_iff.mp g.1.2
  ρ_cont i j := ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j)

/-- Subspace irreducibility of `spinOddFundRep r` on `ℂ^{2^r}` for all `r ≥ 1`:
the `r` Cartan bivectors `γ_{2j} γ_{2j+1}` project onto a single bit-string basis vector `e_{x₀}`,
and the single-bit bivectors `γ_{2j} γ_{2r} = γ_{2j} Γ` flip any chosen bit `j` independently! -/
theorem spinOddFundRep_isSubspaceIrreducible (r : ℕ) :
    IsSubspaceIrreducible (spinOddFundRep r) := by
  refine ⟨Nat.two_pow_pos r, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 ^ r), v i₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hv0 (funext hnone)
    let x₀ : BitsM r := (bitsMEquiv r).symm i₀
    -- Step 1: Filter bit `j : Fin r` via `exp((π/2) • γ_{2j} γ_{2j+1})`.
    have hdiag_proj : ∀ (j : Fin r) (u : Fin (2 ^ r) → ℂ), u ∈ W →
        (fun i ↦ if (bitsMEquiv r).symm i j = x₀ j then u i else 0) ∈ W := by
      intro j u huW
      let a : Fin (2 * r + 1) := ⟨2 * j.val, by omega⟩
      let b : Fin (2 * r + 1) := ⟨2 * j.val + 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      let gj : SpinOddGroup r := cliffSpinExp (spinOddCliffordSystem r)
        (cliffBiv_mem (spinOddCliffordSystem r) hab) (Real.pi / 2)
      have hgj_val : gj.1.1 = cliffGammaEven r ⟨2 * j.val, by
        omega⟩ * cliffGammaEven r ⟨2 * j.val + 1, by omega⟩ := by
        change NormedSpace.exp ((Real.pi / 2) • _) = _
        rw [exp_smul_of_sq_eq_neg_one _ ((spinOddCliffordSystem r).bivector_skew_and_sq hab).2
          (Real.pi / 2)]
        have ha_lt : 2 * j.val < 2 * r := by omega
        have hb_lt : 2 * j.val + 1 < 2 * r := by omega
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two, spinOddCliffordSystem, cliffGammaOdd, a, b,
          ha_lt, hb_lt]
      have hact : ∀ i : Fin (2 ^ r), ((spinOddFundRep r).ρ gj *ᵥ u) i =
          ((-Complex.I) * (if (bitsMEquiv r).symm i j = true then (-1 : ℂ) else 1)) * u i := fun i ↦
            by
        simp only [spinOddFundRep, Matrix.mulVec, dotProduct, hgj_val, cliffGammaEven,
          Matrix.reindex_apply, Matrix.submatrix_mul_equiv, cliffGammaBitsM_pair_prod]
        rw [Finset.sum_eq_single i]
        · simp [Matrix.submatrix_apply]
        · intro l _ hli
          have hne_x : (bitsMEquiv r).symm i ≠ (bitsMEquiv r).symm l :=
            (bitsMEquiv r).symm.injective.ne hli.symm
          simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne_x]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      let sgn0 : ℂ := if x₀ j = true then (-1 : ℂ) else 1
      let w : Fin (2 ^ r) → ℂ := (1 / 2 : ℂ) • (u + (Complex.I * sgn0) •
        ((spinOddFundRep r).ρ gj *ᵥ u))
      have hwW : w ∈ W := W.smul_mem _ (W.add_mem huW (W.smul_mem _ (hW gj u huW)))
      have hw_eq : w = fun i ↦ if (bitsMEquiv r).symm i j = x₀ j then u i else 0 := by
        ext i; dsimp [w, sgn0]; rw [hact i]
        cases (bitsMEquiv r).symm i j <;> cases x₀ j <;> simp <;> ring_nf <;> rw [Complex.I_sq] <;>
          ring
      rwa [← hw_eq]
    have hfilter_all : ∀ (m : ℕ), m ≤ r →
        (fun i : Fin (2 ^ r) ↦
          if ∀ j : Fin r, j.val < m → (bitsMEquiv r).symm i j = x₀ j then v i else 0) ∈ W := by
      intro m; induction m with
      | zero => intro _; simpa using hvW
      | succ m ih =>
          intro hm
          let j₀ : Fin r := ⟨m, by omega⟩
          have hnext := hdiag_proj j₀ _ (ih (by omega))
          convert hnext using 1; ext i
          by_cases h1 : (bitsMEquiv r).symm i j₀ = x₀ j₀
          · by_cases h2 : ∀ j : Fin r, j.val < m → (bitsMEquiv r).symm i j = x₀ j
            · have hall : ∀ j : Fin r, j.val < m + 1 → (bitsMEquiv r).symm i j = x₀ j := fun j hj ↦
                by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
                · exact h2 j hlt
                · have hj_eq : j = j₀ := Fin.ext heq; exact hj_eq ▸ h1
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall]
            · have hnot : ¬ ∀ j : Fin r, j.val < m + 1 → (bitsMEquiv r).symm i j = x₀ j :=
                fun h ↦ h2 (fun j hj ↦ h j (by omega))
              rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot]
          · have hnot : ¬ ∀ j : Fin r, j.val < m + 1 → (bitsMEquiv r).symm i j = x₀ j :=
              fun h ↦ h1 (h j₀ (by simp [j₀]))
            rw [ite_eq_right h1, ite_eq_right hnot]
    have hsingle_v : v i₀ • Pi.single i₀ (1 : ℂ) ∈ W := by
      have h := hfilter_all r le_rfl
      convert h using 1; ext i
      by_cases hi : i = i₀
      · subst hi; simp [x₀]
      · have hne : ∃ j : Fin r, (bitsMEquiv r).symm i j ≠ x₀ j := by
          by_contra hall; push Not at hall
          exact hi ((bitsMEquiv r).symm.injective (funext hall))
        rcases hne with ⟨j, hj⟩
        have hnot : ¬ ∀ l : Fin r, l.val < r → (bitsMEquiv r).symm i l = x₀ l := fun hf ↦
          hj (hf j j.isLt)
        rw [ite_eq_right hnot]; simp [hi]
    have hei₀ : Pi.single i₀ (1 : ℂ) ∈ W := by
      have h := W.smul_mem (v i₀)⁻¹ hsingle_v
      rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at h
    -- Step 2: Single-bit flip `γ_{2a} * γ_{2r} = γ_{2a} * chiralityM r` flips bit `a : Fin r`!
    have hflip1 : ∀ (x : BitsM r) (a : Fin r),
        Pi.single (bitsMEquiv r x) (1 : ℂ) ∈ W →
        Pi.single (bitsMEquiv r (flipBitM a x)) (1 : ℂ) ∈ W := by
      intro x a hxW
      let ia : Fin (2 * r + 1) := ⟨2 * a.val, by omega⟩
      let ilast : Fin (2 * r + 1) := ⟨2 * r, by omega⟩
      have hne : ia ≠ ilast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [ia, ilast] at this; omega
      let g : SpinOddGroup r := cliffSpinExp (spinOddCliffordSystem r)
        (cliffBiv_mem (spinOddCliffordSystem r) hne) (Real.pi / 2)
      have hg_val : g.1.1 = cliffGammaEven r ⟨2 * a.val, by omega⟩ * chiralityM r := by
        change NormedSpace.exp ((Real.pi / 2) • _) = _
        rw [exp_smul_of_sq_eq_neg_one _ ((spinOddCliffordSystem r).bivector_skew_and_sq hne).2
          (Real.pi / 2)]
        have ha_lt : 2 * a.val < 2 * r := by omega
        have hnot : ¬ ((2 * r) < 2 * r) := lt_irrefl _
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two, spinOddCliffordSystem, cliffGammaOdd, ia,
          ilast, ha_lt]
      let sgn : ℂ := jwSignM a (flipBitM a x) * chiralitySignM x
      have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by
        have hsq : sgn * sgn = 1 := by
          dsimp [sgn]
          calc (jwSignM a (flipBitM a x) * chiralitySignM x) * (jwSignM a (flipBitM a x) *
                 chiralitySignM x)
              = (jwSignM a (flipBitM a x) * jwSignM a (flipBitM a x)) * (chiralitySignM x *
                chiralitySignM x) := by ring
            _ = 1 := by rw [jwSignM_sq, chiralitySignM_sq, mul_one]
        rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
      have hact : (spinOddFundRep r).ρ g *ᵥ Pi.single (bitsMEquiv r x) (1 : ℂ) =
          sgn • Pi.single (bitsMEquiv r (flipBitM a x)) (1 : ℂ) := by
        ext i
        simp only [spinOddFundRep, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          hg_val, cliffGammaEven, chiralityM, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [chiralityBitsM, Matrix.mul_diagonal, cliffGammaBitsM, Matrix.of_apply]
        have hca : cliffBitIdxM (⟨2 * a.val, by omega⟩ : Fin (2 * r)) = a :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        have hma : (2 * a.val) % 2 = 0 := by omega
        simp only [hca, cliffPhaseM, hma, ↓reduceIte]
        have hiff : x = flipBitM a ((bitsMEquiv r).symm i) ↔ i = bitsMEquiv r (flipBitM a x) :=
          ⟨fun h ↦ (bitsMEquiv r).symm.injective (by
            rw [h, flipBitM_invol, Equiv.symm_apply_apply]),
           fun h ↦ by subst h; simp [flipBitM_invol]⟩
        by_cases hi : i = bitsMEquiv r (flipBitM a x)
        · subst hi; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl]; simp [sgn]
        · rw [ite_eq_right (mt hiff.mp hi), ite_eq_right hi]; ring
      have hmem := hW g _ hxW; rw [hact] at hmem
      have hsc := W.smul_mem sgn⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hsgn_ne, one_smul] at hsc
    -- Step 3: Induction on Hamming distance reaches every `y : BitsM r`!
    have hreach : ∀ (d : ℕ) (y : BitsM r),
        (Finset.univ.filter fun j : Fin r ↦ y j ≠ x₀ j).card ≤ d →
        Pi.single (bitsMEquiv r y) (1 : ℂ) ∈ W := by
      intro d; induction d with
      | zero =>
          intro y hy0
          have hyx : y = x₀ := funext fun j ↦ by
            by_contra hne
            have hm : j ∈ Finset.univ.filter (fun l : Fin r ↦ y l ≠ x₀ l) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            have := Finset.card_pos.mpr ⟨j, hm⟩; omega
          rw [hyx]; simpa [x₀] using hei₀
      | succ d ih =>
          intro y hy
          set D := Finset.univ.filter (fun j : Fin r ↦ y j ≠ x₀ j)
          have hyD : D.card ≤ d + 1 := hy
          by_cases hD0 : D.card = 0
          · exact ih y (by change D.card ≤ d; omega)
          · obtain ⟨a, haD⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hD0)
            let y' := flipBitM a y
            have hD' : (Finset.univ.filter fun j : Fin r ↦ y' j ≠ x₀ j) = D.erase a := by
              ext j
              simp only [D, y', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              have ha_ne : y a ≠ x₀ a := (Finset.mem_filter.mp haD).2
              by_cases hja : j = a
              · subst hja; simp [flipBitM]; cases hy1 : y j <;> cases hx1 : x₀ j <;> simp_all
              · simp [flipBitM, hja]
            have hcard_le : (Finset.univ.filter fun j : Fin r ↦ y' j ≠ x₀ j).card ≤ d := by
              have : D.card ≤ d + 1 := hy
              rw [hD', Finset.card_erase_of_mem haD]; omega
            simpa [y', flipBitM_invol] using hflip1 y' a (ih y' hcard_le)
    rw [eq_top_iff]; intro u _
    have hu : u = ∑ i : Fin (2 ^ r), u i • Pi.single i (1 : ℂ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    refine Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) ?_
    rw [show i = bitsMEquiv r ((bitsMEquiv r).symm i) from ((bitsMEquiv r).apply_symm_apply i).symm]
    exact hreach r _ ((Finset.card_filter_le _ _).trans_eq (by simp))

/-- Canonical surjective double cover `spinOddToSO r : SpinOddGroup r →* SONGroup (2 * r + 1)`. -/
def spinOddToSO (r : ℕ) : SpinOddGroup r →* SONGroup (2 * r + 1) :=
  cliffSpinToSO (spinOddCliffordSystem r) Nat.one_le_two_pow

lemma continuous_spinOddToSO (r : ℕ) : Continuous (spinOddToSO r) :=
  continuous_cliffSpinToSO (spinOddCliffordSystem r) Nat.one_le_two_pow

lemma surjective_spinOddToSO (r : ℕ) (hr : 1 ≤ r) : Function.Surjective (spinOddToSO r) :=
  (cliffSpinToSO_surjective_and_center (spinOddCliffordSystem r) (by omega) Nat.one_le_two_pow).1

lemma spinOdd_center_and_ker_card (r : ℕ) (hr : 1 ≤ r) :
    (spinOddToSO r).ker = Subgroup.center (SpinOddGroup r) ∧
    Nat.card (Subgroup.center (SpinOddGroup r)) = 2 ∧
    Nat.card (spinOddToSO r).ker = 2 := by
  obtain ⟨_, hcent⟩ :=
    cliffSpinToSO_surjective_and_center (spinOddCliffordSystem r) (by omega) Nat.one_le_two_pow
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  have hZ_so := (son_center_odd (2 * r + 1) (by omega) hodd).1
  have hker_eq : (spinOddToSO r).ker = Subgroup.center (SpinOddGroup r) := by
    change (cliffSpinToSO (spinOddCliffordSystem r) _).ker = _
    rw [← MonoidHom.comap_bot, ← hZ_so, hcent]
  have hker_card : Nat.card (spinOddToSO r).ker = 2 := by
    refine cliffSpinToSO_ker_card_two (spinOddCliffordSystem r) (by
      omega) Nat.one_le_two_pow fun u hu ↦ ?_
    have huZ : u ∈ Subgroup.center (SpinOddGroup r) := hker_eq ▸ hu
    have hschur := (spinOddFundRep_isSubspaceIrreducible r).toIsSchurIrreducible
    exact hschur u.1.1 fun g ↦ congrArg (fun x : SpinOddGroup r ↦
      x.1.1) (Subgroup.mem_center_iff.mp huZ g)
  exact ⟨hker_eq, hker_eq ▸ hker_card, hker_card⟩

/-- For every `r ≥ 2`, `SpinOddGroup r` (`Spin(2r+1) ≤ U(2^r)`, series `B_r`) inhabits
`IsCompactConnectedSimpleLieGroup` with `quotientDatum = (CompactSimpleGaugeFamily.spinOdd r
hr).toCentralQuotientDatum`. -/
def spinOddIsCompactConnectedSimpleLieGroup (r : ℕ) (hr : 2 ≤ r) :
    IsCompactConnectedSimpleLieGroup (SpinOddGroup r) where
  connected := connectedSpace_cliffSpin (spinOddCliffordSystem r)
  repDim := 2 ^ r
  hrepDim := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  carrier :=
    { rep := spinOddFundRep r
      two_le_dim := by
        have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        omega
      subspace_irred := spinOddFundRep_isSubspaceIrreducible r }
  quotientDatum := (CompactSimpleGaugeFamily.spinOdd r hr).toCentralQuotientDatum
  hCenter_finite := by
    have hc := (spinOdd_center_and_ker_card r (by omega)).2.1
    let : Finite (Subgroup.center (SpinOddGroup r)) := Nat.finite_of_card_ne_zero (by omega)
    exact Set.toFinite _
  hCenter_card := (spinOdd_center_and_ker_card r (by omega)).2.1
  hClosedNormal_dichotomy :=
    (cliffSpin_normal_and_adjointSimple (spinOddCliffordSystem r) (by omega) Nat.one_le_two_pow).1
  hAdjointSimple :=
    (cliffSpin_normal_and_adjointSimple (spinOddCliffordSystem r) (by omega) Nat.one_le_two_pow).2

/-- Concrete faithful `2^r`-dimensional spinor gauge carrier on `SpinOddGroup r` (`r ≥ 2`). -/
def spinOddFaithfulGaugeCarrier (r : ℕ) (hr : 2 ≤ r) :
    FaithfulGaugeCarrier (SpinOddGroup r) (2 ^ r) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (spinOddIsCompactConnectedSimpleLieGroup r hr)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-!
## Section 4: Chiral Weyl `Spin(4k+2) ≤ U(2^{2k})` (`k ≥ 2`, Series `D_{2k+1}`)

In odd-rank even Euclidean dimensions `4k + 2` (`k ≥ 2`, starting at `Spin(10)` for `k = 2`),
there are `m = 2k + 1` qubits (`Fin (2k+1) → Bool`), so the Dirac spinor space `ℂ^{2^{2k+1}}` splits
into positive-chirality and negative-chirality Weyl half-spinors `S_+ ⊕ S_-`, each of dimension
`2^{2k}`.

Why does `Spin(4k+2)` admit a *faithful irreducible* chiral Weyl representation `S_+ ≤ U(2^{2k})`,
whereas `Spin(4k)` does not?
1. The double cover `Spin(4k+2)_Dirac → SO(4k+2)` is surjective, `|Z(SO(4k+2))| = 2`, and
   `|ker| = 2` (`{±I}`), so by Lagrange's theorem `|Z(Spin(4k+2)_Dirac)| = 2 × 2 = 4`.
2. Forming the product of the `2k + 1` commuting pair bivectors `z_0 = ∏_{j < 2k+1} exp((π/2) γ_{2j}
   γ_{2j+1})`
   inside `Spin(4k+2)_Dirac` yields `z_0 = (-i)^{2k+1} • Γ = ((-1)^k (-i)) • Γ`!
3. On the positive-chirality subspace `S_+` (`Γ = +1`), the powers `{1, z_0, z_0², z_0³}` act as the
   *four distinct scalar matrices* `{+I, ∓i I, -I, ±i I}`! Consequently, `Z(Spin(4k+2))` is cyclic
   of
   order `4`, `S_+` has trivial kernel on `Z(Spin(4k+2))`, and by `repKer_le_center_of_simple` the
   chiral restriction `Spin(4k+2)_Dirac → U(2^{2k})` is globally *injective*!

We therefore define `Spin4k2Group k ≤ U(2^{2k})` directly as the compact matrix image of `S_+`
inside
`U(2^{2k})`, obtaining a topological group isomorphism with `Spin(4k+2)_Dirac`, simultaneous
subspace irreducibility and faithfulness on `ℂ^{2^{2k}}`, and the continuous surjective double cover
`spin4k2ToSO k : Spin4k2Group k →* SONGroup (4 * k + 2)`.
-/

/-- Canonical `CliffordSystem (4 * k + 2) (2 ^ (2 * k + 1))` on `2k + 1` qubits. -/
def spin4k2CliffordSystem (k : ℕ) : CliffordSystem (4 * k + 2) (2 ^ (2 * k + 1)) :=
  have heq : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  { gamma := fun a ↦ cliffGammaEven (2 * k + 1) (a.cast heq.symm)
    hermitian := fun a ↦ cliffGammaEven_hermitian (2 * k + 1) _
    mul_self := fun a ↦ cliffGammaEven_mul_self (2 * k + 1) _
    anticomm := fun {a b} hab ↦
      cliffGammaEven_anticomm (2 * k + 1) (fun h ↦ hab (Fin.ext (by
        simpa using congrArg Fin.val h)))
    chargeC := cliffChargeC (2 * k + 1)
    chargeC_unit := ⟨(cliffChargeC_spec (2 * k + 1)).1, (cliffChargeC_spec (2 * k + 1)).2.1⟩
    chargeC_biv := fun {a b} hab ↦ by
      rcases cliffChargeC_spec (2 * k + 1) with ⟨_, hCU2, hCe, _⟩
      have hprod : cliffChargeC (2 * k + 1) *
          (cliffGammaEven (2 * k + 1) (a.cast heq.symm) * cliffGammaEven (2 * k +
            1) (b.cast heq.symm)) *
          (cliffChargeC (2 * k + 1))ᴴ =
          (cliffChargeC (2 * k + 1) * cliffGammaEven (2 * k + 1) (a.cast heq.symm) *
            (cliffChargeC (2 * k + 1))ᴴ) *
          (cliffChargeC (2 * k + 1) * cliffGammaEven (2 * k + 1) (b.cast heq.symm) *
            (cliffChargeC (2 * k + 1))ᴴ) := by
        calc cliffChargeC (2 * k + 1) *
              (cliffGammaEven (2 * k + 1) (a.cast heq.symm) * cliffGammaEven (2 * k +
                1) (b.cast heq.symm)) *
              (cliffChargeC (2 * k + 1))ᴴ
            = cliffChargeC (2 * k + 1) * cliffGammaEven (2 * k + 1) (a.cast heq.symm) *
              ((cliffChargeC (2 * k + 1))ᴴ * cliffChargeC (2 * k + 1)) *
              cliffGammaEven (2 * k + 1) (b.cast heq.symm) * (cliffChargeC (2 * k + 1))ᴴ := by
              rw [hCU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hprod, hCe, hCe, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have hsq : ((-1 : ℂ) ^ (2 * k + 1)) * ((-1 : ℂ) ^ (2 * k + 1)) = 1 := by
        rw [← pow_add, show (2 * k + 1) + (2 * k + 1) = 2 * (2 * k + 1) by omega, pow_mul]; norm_num
      rw [hsq, one_smul, ← Matrix.transpose_mul]
      have hne' : a.cast heq.symm ≠ b.cast heq.symm :=
        fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
      rw [eq_neg_of_add_eq_zero_right (cliffGammaEven_anticomm (2 * k + 1) hne'),
        Matrix.transpose_neg] }

/-- Auxiliary Dirac realization `Spin4k2DiracGroup k ≤ U(2^{2k+1})`. -/
abbrev Spin4k2DiracGroup (k : ℕ) : Type := cliffSpinSubgroup (spin4k2CliffordSystem k)

private lemma spin4k2Dirac_comm_chirality (k : ℕ) (u : Spin4k2DiracGroup k) :
    chiralityM (2 * k + 1) * u.1.1 = u.1.1 * chiralityM (2 * k + 1) := by
  have hcl : IsClosed {w : Matrix.unitaryGroup (Fin (2 ^ (2 * k + 1))) ℂ |
      chiralityM (2 * k + 1) * w.1 = w.1 * chiralityM (2 * k + 1)} :=
    isClosed_eq (continuous_const.mul continuous_subtype_val) (continuous_subtype_val.mul
      continuous_const)
  refine closure_minimal ?_ hcl u.2
  have hsub : Subgroup.closure
      {w : Matrix.unitaryGroup (Fin (2 ^ (2 * k + 1))) ℂ |
        ∃ X ∈ cliffLieAlg (spin4k2CliffordSystem k), w.1 = NormedSpace.exp X} ≤
      { carrier := {w | chiralityM (2 * k + 1) * w.1 = w.1 * chiralityM (2 * k + 1)}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change chiralityM (2 * k + 1) * (a.1 * b.1) = (a.1 * b.1) * chiralityM (2 * k + 1)
          rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc, hb, ← Matrix.mul_assoc]
        inv_mem' := fun {a} ha ↦ by
          have h1 : (a⁻¹ : Matrix.unitaryGroup (Fin (2 ^ (2 * k + 1))) ℂ).1 * a.1 = 1 := by
            rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
          have h2 : a.1 * (a⁻¹ : Matrix.unitaryGroup (Fin (2 ^ (2 * k + 1))) ℂ).1 = 1 := by
            rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
          change chiralityM (2 * k + 1) * (a⁻¹).1 = (a⁻¹).1 * chiralityM (2 * k + 1)
          calc chiralityM (2 * k + 1) * (a⁻¹).1
              = ((a⁻¹).1 * a.1) * chiralityM (2 * k + 1) * (a⁻¹).1 := by rw [h1, Matrix.one_mul]
            _ = (a⁻¹).1 * (a.1 * chiralityM (2 * k + 1)) * (a⁻¹).1 := by
                simp only [Matrix.mul_assoc]
            _ = (a⁻¹).1 * (chiralityM (2 * k + 1) * a.1) * (a⁻¹).1 := by rw [← ha]
            _ = (a⁻¹).1 * chiralityM (2 * k + 1) * (a.1 * (a⁻¹).1) := by
                simp only [Matrix.mul_assoc]
            _ = (a⁻¹).1 * chiralityM (2 * k + 1) := by rw [h2, Matrix.mul_one] } := by
    rw [Subgroup.closure_le]
    rintro w ⟨X, hX, hw⟩
    change chiralityM (2 * k + 1) * w.1 = w.1 * chiralityM (2 * k + 1)
    rw [hw]
    have hXcomm : chiralityM (2 * k + 1) * X = X * chiralityM (2 * k + 1) := by
      refine Submodule.span_induction ?_ (by simp)
        (fun A B _ _ hA hB ↦ by rw [Matrix.mul_add, Matrix.add_mul, hA, hB])
        (fun r A _ hA ↦ by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hA]) hX
      rintro _ ⟨p, rfl⟩
      have heq_n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      let a' : Fin (2 * (2 * k + 1)) := p.1.1.cast heq_n.symm
      let b' : Fin (2 * (2 * k + 1)) := p.1.2.cast heq_n.symm
      change chiralityM (2 * k + 1) * (cliffGammaEven (2 * k + 1) a' * cliffGammaEven (2 * k +
        1) b') =
        (cliffGammaEven (2 * k + 1) a' * cliffGammaEven (2 * k + 1) b') * chiralityM (2 * k + 1)
      calc chiralityM (2 * k + 1) * (cliffGammaEven (2 * k + 1) a' * cliffGammaEven (2 * k + 1) b')
          = (chiralityM (2 * k + 1) * cliffGammaEven (2 * k + 1) a') * cliffGammaEven (2 * k +
            1) b' := by
            rw [Matrix.mul_assoc]
        _ = -(cliffGammaEven (2 * k + 1) a' * (chiralityM (2 * k + 1) * cliffGammaEven (2 * k +
            1) b')) := by
            rw [chiralityM_anticomm_gamma, neg_mul, Matrix.mul_assoc]
        _ = (cliffGammaEven (2 * k + 1) a' * cliffGammaEven (2 * k + 1) b') * chiralityM (2 * k +
            1) := by
            rw [chiralityM_anticomm_gamma, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hpow : ∀ m : ℕ, chiralityM (2 * k + 1) * X ^ m = X ^ m * chiralityM (2 * k + 1) := fun m ↦
      by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ X m, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hXcomm, ← Matrix.mul_assoc]
    let φL : Matrix (Fin (2 ^ (2 * k + 1))) (Fin (2 ^ (2 * k + 1))) ℂ →+ _ :=
      { toFun := fun A ↦ chiralityM (2 * k + 1) * A, map_zero' := Matrix.mul_zero _, map_add' :=
        Matrix.mul_add _ }
    let φR : Matrix (Fin (2 ^ (2 * k + 1))) (Fin (2 ^ (2 * k + 1))) ℂ →+ _ :=
      { toFun := fun A ↦ A * chiralityM (2 * k + 1), map_zero' := Matrix.zero_mul _, map_add' :=
        fun _ _ ↦ Matrix.add_mul _ _ _ }
    have hL := (matrix_exp_hasSum X).map φL (continuous_const.mul continuous_id)
    have hR := (matrix_exp_hasSum X).map φR (continuous_id.mul continuous_const)
    exact (hL.congr_fun fun m ↦ by
      change ((m.factorial : ℚ)⁻¹ • X ^ m) * chiralityM (2 * k + 1) =
        chiralityM (2 * k + 1) * ((m.factorial : ℚ)⁻¹ • X ^ m)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hpow m]).unique hR
  exact hsub

/-- Positive-chirality and negative-chirality bit-string subtypes on `2k + 1` qubits, each of exact
cardinality `2 ^ (2 * k)`. -/
abbrev EvenBits4k2 (k : ℕ) : Type := {x : BitsM (2 * k + 1) // chiralitySignM x = 1}
abbrev OddBits4k2 (k : ℕ) : Type := {x : BitsM (2 * k + 1) // chiralitySignM x = -1}

def chiralSwap4k2 (k : ℕ) : EvenBits4k2 k ≃ OddBits4k2 k where
  toFun x := ⟨flipBitM ⟨0, by omega⟩ x.1, by rw [chiralitySignM_flipBit, x.2]⟩
  invFun y := ⟨flipBitM ⟨0, by omega⟩ y.1, by rw [chiralitySignM_flipBit, y.2, neg_neg]⟩
  left_inv x := Subtype.ext (flipBitM_invol _ x.1)
  right_inv y := Subtype.ext (flipBitM_invol _ y.1)

def chiralSplit4k2 (k : ℕ) : EvenBits4k2 k ⊕ OddBits4k2 k ≃ BitsM (2 * k + 1) where
  toFun | Sum.inl x => x.1 | Sum.inr y => y.1
  invFun x :=
    if h : chiralitySignM x = 1 then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨x, (chiralitySignM_eq_one_or_neg_one x).resolve_left h⟩
  left_inv s := by
    cases s with
    | inl x => simp [x.2]
    | inr y => have hne : chiralitySignM y.1 ≠ 1 := by rw [y.2]; norm_num
               simp [hne]
  right_inv x := by dsimp only; split_ifs <;> rfl

private lemma card_evenBits4k2 (k : ℕ) : Fintype.card (EvenBits4k2 k) = 2 ^ (2 * k) := by
  have hsum : Fintype.card (EvenBits4k2 k) + Fintype.card (OddBits4k2 k) = 2 ^ (2 * k + 1) := by
    have h1 := Fintype.card_congr (chiralSplit4k2 k)
    rw [Fintype.card_sum] at h1
    simpa [BitsM] using h1
  have heq : Fintype.card (EvenBits4k2 k) = Fintype.card (OddBits4k2 k) :=
    Fintype.card_congr (chiralSwap4k2 k)
  have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ, mul_comm]
  omega

private lemma card_oddBits4k2 (k : ℕ) : Fintype.card (OddBits4k2 k) = 2 ^ (2 * k) := by
  rw [← Fintype.card_congr (chiralSwap4k2 k), card_evenBits4k2 k]

def evenBits4k2Equiv (k : ℕ) : EvenBits4k2 k ≃ Fin (2 ^ (2 * k)) :=
  Fintype.equivFinOfCardEq (card_evenBits4k2 k)

def oddBits4k2Equiv (k : ℕ) : OddBits4k2 k ≃ Fin (2 ^ (2 * k)) :=
  Fintype.equivFinOfCardEq (card_oddBits4k2 k)

private lemma spin4k2Dirac_offdiag_zero (k : ℕ) (u : Spin4k2DiracGroup k) {x y : BitsM (2 * k + 1)}
    (hdiff : chiralitySignM x ≠ chiralitySignM y) :
    u.1.1 (bitsMEquiv (2 * k + 1) x) (bitsMEquiv (2 * k + 1) y) = 0 := by
  have hcomm := congrFun (congrFun (spin4k2Dirac_comm_chirality k u)
    (bitsMEquiv (2 * k + 1) x)) (bitsMEquiv (2 * k + 1) y)
  have hlhs : (chiralityM (2 * k + 1) * u.1.1) (bitsMEquiv (2 * k + 1) x) (bitsMEquiv (2 * k +
    1) y) =
      chiralitySignM x * u.1.1 (bitsMEquiv (2 * k + 1) x) (bitsMEquiv (2 * k + 1) y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (bitsMEquiv (2 * k + 1) x)]
    · simp [chiralityM, chiralityBitsM, Equiv.symm_apply_apply]
    · intro l _ hl
      have hne : x ≠ (bitsMEquiv (2 * k + 1)).symm l := by
        rw [← Equiv.symm_apply_apply (bitsMEquiv (2 * k + 1)) x]
        exact (bitsMEquiv (2 * k + 1)).symm.injective.ne (Ne.symm hl)
      simp [chiralityM, chiralityBitsM, Equiv.symm_apply_apply, Matrix.diagonal_apply_ne _ hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrhs : (u.1.1 * chiralityM (2 * k + 1)) (bitsMEquiv (2 * k + 1) x) (bitsMEquiv (2 * k +
    1) y) =
      u.1.1 (bitsMEquiv (2 * k + 1) x) (bitsMEquiv (2 * k + 1) y) * chiralitySignM y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (bitsMEquiv (2 * k + 1) y)]
    · simp [chiralityM, chiralityBitsM, Equiv.symm_apply_apply]
    · intro l _ hl
      have hne : (bitsMEquiv (2 * k + 1)).symm l ≠ y := by
        rw [← Equiv.symm_apply_apply (bitsMEquiv (2 * k + 1)) y]
        exact (bitsMEquiv (2 * k + 1)).symm.injective.ne hl
      simp [chiralityM, chiralityBitsM, Equiv.symm_apply_apply, Matrix.diagonal_apply_ne _ hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hlhs, hrhs] at hcomm
  exact (mul_eq_zero.mp (by linear_combination hcomm :
    (chiralitySignM x - chiralitySignM y) * u.1.1 (bitsMEquiv (2 * k + 1) x) (bitsMEquiv (2 * k +
      1) y) = 0)).resolve_left
    (sub_ne_zero.mpr hdiff)

/-- Positive-chirality Weyl representation `S_+ : ContUnitaryRep (Spin4k2DiracGroup k) (2 ^ (2 *
  k))`. -/
def spin4k2DiracHalfSpinPlus (k : ℕ) : ContUnitaryRep (Spin4k2DiracGroup k) (2 ^ (2 * k)) where
  ρ u := Matrix.of fun i j ↦
    u.1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1)
          (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm j).1)
  ρ_one := by
    ext i j; simp only [Matrix.of_apply]
    change (1 : Matrix _ _ ℂ) _ _ = (1 : Matrix _ _ ℂ) i j
    simp [Matrix.one_apply, Subtype.ext_iff.symm]
  ρ_mul u v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    change (u.1.1 * v.1.1) _ _ = _
    rw [Matrix.mul_apply, ← (bitsMEquiv (2 * k + 1)).sum_comp, ← (chiralSplit4k2 k).sum_comp,
      Fintype.sum_sum_type]
    have hodd0 : ∑ y : OddBits4k2 k,
        u.1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1) (bitsMEquiv (2 * k +
          1) y.1) *
        v.1.1 (bitsMEquiv (2 * k + 1) y.1) (bitsMEquiv (2 * k +
          1) ((evenBits4k2Equiv k).symm j).1) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        have hd : chiralitySignM ((evenBits4k2Equiv k).symm i).1 ≠ chiralitySignM y.1 := by
          rw [((evenBits4k2Equiv k).symm i).2, y.2]; norm_num
        rw [spin4k2Dirac_offdiag_zero k u hd, zero_mul]
    dsimp [chiralSplit4k2]
    rw [hodd0, add_zero, ← (evenBits4k2Equiv k).symm.sum_comp]
  ρ_unitary u := by
    have hmul : ∀ a b : Spin4k2DiracGroup k,
        (Matrix.of fun i j : Fin (2 ^ (2 * k)) ↦
          (a * b).1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1)
                      (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm j).1)) =
        (Matrix.of fun i j ↦ a.1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1)
                                   (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm j).1)) *
        (Matrix.of fun i j ↦ b.1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1)
                                   (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm j).1)) := by
      intro a b; ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
      change (a.1.1 * b.1.1) _ _ = _
      rw [Matrix.mul_apply, ← (bitsMEquiv (2 * k + 1)).sum_comp, ← (chiralSplit4k2 k).sum_comp,
        Fintype.sum_sum_type]
      have hodd0 : ∑ y : OddBits4k2 k,
          a.1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1) (bitsMEquiv (2 * k +
            1) y.1) *
          b.1.1 (bitsMEquiv (2 * k + 1) y.1) (bitsMEquiv (2 * k +
            1) ((evenBits4k2Equiv k).symm j).1) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hd : chiralitySignM ((evenBits4k2Equiv k).symm i).1 ≠ chiralitySignM y.1 := by
            rw [((evenBits4k2Equiv k).symm i).2, y.2]; norm_num
          rw [spin4k2Dirac_offdiag_zero k a hd, zero_mul]
      dsimp [chiralSplit4k2]; rw [hodd0, add_zero, ← (evenBits4k2Equiv k).symm.sum_comp]
    have hinv_eq : (Matrix.of fun i j : Fin (2 ^ (2 * k)) ↦
        u.1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1)
              (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm j).1))ᴴ =
        Matrix.of fun i j ↦ (u⁻¹).1.1 (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm i).1)
                                       (bitsMEquiv (2 * k + 1) ((evenBits4k2Equiv k).symm j).1) :=
                                         by
      ext i j; rfl
    rw [hinv_eq, ← hmul u u⁻¹, mul_inv_cancel]
    ext i j; simp only [Matrix.of_apply]
    change (1 : Matrix _ _ ℂ) _ _ = (1 : Matrix _ _ ℂ) i j
    simp [Matrix.one_apply, Subtype.ext_iff.symm]
  ρ_cont i j := ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem _ _)

/-- Negative-chirality Weyl representation `S_- : ContUnitaryRep (Spin4k2DiracGroup k) (2 ^ (2 *
  k))`. -/
def spin4k2DiracHalfSpinMinus (k : ℕ) : ContUnitaryRep (Spin4k2DiracGroup k) (2 ^ (2 * k)) where
  ρ u := Matrix.of fun i j ↦
    u.1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1)
          (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1)
  ρ_one := by
    ext i j; simp only [Matrix.of_apply]
    change (1 : Matrix _ _ ℂ) _ _ = (1 : Matrix _ _ ℂ) i j
    simp [Matrix.one_apply, Subtype.ext_iff.symm]
  ρ_mul u v := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
    change (u.1.1 * v.1.1) _ _ = _
    rw [Matrix.mul_apply, ← (bitsMEquiv (2 * k + 1)).sum_comp, ← (chiralSplit4k2 k).sum_comp,
      Fintype.sum_sum_type]
    have hev0 : ∑ x : EvenBits4k2 k,
        u.1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1) (bitsMEquiv (2 * k + 1) x.1) *
        v.1.1 (bitsMEquiv (2 * k + 1) x.1) (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1) =
          0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hd : chiralitySignM ((oddBits4k2Equiv k).symm i).1 ≠ chiralitySignM x.1 := by
          rw [((oddBits4k2Equiv k).symm i).2, x.2]; norm_num
        rw [spin4k2Dirac_offdiag_zero k u hd, zero_mul]
    dsimp [chiralSplit4k2]; rw [hev0, zero_add, ← (oddBits4k2Equiv k).symm.sum_comp]
  ρ_unitary u := by
    have hmul : ∀ a b : Spin4k2DiracGroup k,
        (Matrix.of fun i j : Fin (2 ^ (2 * k)) ↦
          (a * b).1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1)
                      (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1)) =
        (Matrix.of fun i j ↦ a.1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1)
                                   (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1)) *
        (Matrix.of fun i j ↦ b.1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1)
                                   (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1)) := by
      intro a b; ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
      change (a.1.1 * b.1.1) _ _ = _
      rw [Matrix.mul_apply, ← (bitsMEquiv (2 * k + 1)).sum_comp, ← (chiralSplit4k2 k).sum_comp,
        Fintype.sum_sum_type]
      have hev0 : ∑ x : EvenBits4k2 k,
          a.1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1) (bitsMEquiv (2 * k +
            1) x.1) *
          b.1.1 (bitsMEquiv (2 * k + 1) x.1) (bitsMEquiv (2 * k +
            1) ((oddBits4k2Equiv k).symm j).1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hd : chiralitySignM ((oddBits4k2Equiv k).symm i).1 ≠ chiralitySignM x.1 := by
            rw [((oddBits4k2Equiv k).symm i).2, x.2]; norm_num
          rw [spin4k2Dirac_offdiag_zero k a hd, zero_mul]
      dsimp [chiralSplit4k2]; rw [hev0, zero_add, ← (oddBits4k2Equiv k).symm.sum_comp]
    have hinv_eq : (Matrix.of fun i j : Fin (2 ^ (2 * k)) ↦
        u.1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1)
              (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1))ᴴ =
        Matrix.of fun i j ↦ (u⁻¹).1.1 (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm i).1)
                                       (bitsMEquiv (2 * k + 1) ((oddBits4k2Equiv k).symm j).1) := by
      ext i j; rfl
    rw [hinv_eq, ← hmul u u⁻¹, mul_inv_cancel]
    ext i j; simp only [Matrix.of_apply]
    change (1 : Matrix _ _ ℂ) _ _ = (1 : Matrix _ _ ℂ) i j
    simp [Matrix.one_apply, Subtype.ext_iff.symm]
  ρ_cont i j := ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem _ _)

private lemma spin4k2Plus_single_mem (k : ℕ)
    {W : Submodule ℂ (Fin (2 ^ (2 * k)) → ℂ)}
    (hW : ∀ g : Spin4k2DiracGroup k, ∀ u ∈ W, (spin4k2DiracHalfSpinPlus k).ρ g *ᵥ u ∈ W)
    {v : Fin (2 ^ (2 * k)) → ℂ} (hvW : v ∈ W) {i₀ : Fin (2 ^ (2 * k))} (hi₀ : v i₀ ≠ 0) :
    Pi.single i₀ (1 : ℂ) ∈ W := by
  have heq_n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  let x₀ : EvenBits4k2 k := (evenBits4k2Equiv k).symm i₀
  have hdiag_proj : ∀ (j : Fin (2 * k + 1)) (u : Fin (2 ^ (2 * k)) → ℂ), u ∈ W →
      (fun i ↦ if ((evenBits4k2Equiv k).symm i).1 j = x₀.1 j then u i else 0) ∈ W := by
    intro j u huW
    let a : Fin (4 * k + 2) := ⟨2 * j.val, by omega⟩
    let b : Fin (4 * k + 2) := ⟨2 * j.val + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    let gj : Spin4k2DiracGroup k := cliffSpinExp (spin4k2CliffordSystem k)
      (cliffBiv_mem (spin4k2CliffordSystem k) hab) (Real.pi / 2)
    have hgj_val : gj.1.1 =
        cliffGammaEven (2 * k + 1) ⟨2 * j.val, by omega⟩ *
        cliffGammaEven (2 * k + 1) ⟨2 * j.val + 1, by omega⟩ := by
      change NormedSpace.exp ((Real.pi / 2) • _) = _
      rw [exp_smul_of_sq_eq_neg_one _ ((spin4k2CliffordSystem k).bivector_skew_and_sq hab).2
        (Real.pi / 2)]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, spin4k2CliffordSystem, a, b]
    have hact : ∀ i : Fin (2 ^ (2 * k)), ((spin4k2DiracHalfSpinPlus k).ρ gj *ᵥ u) i =
        ((-Complex.I) * (if ((evenBits4k2Equiv k).symm i).1 j = true then (-1 : ℂ) else 1)) *
          u i := fun i ↦ by
      simp only [spin4k2DiracHalfSpinPlus, Matrix.mulVec, dotProduct, Matrix.of_apply, hgj_val,
        cliffGammaEven, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          cliffGammaBitsM_pair_prod]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.submatrix_apply]
      · intro l _ hli
        have hne_x : ((evenBits4k2Equiv k).symm i).1 ≠ ((evenBits4k2Equiv k).symm l).1 :=
          fun h ↦ hli ((evenBits4k2Equiv k).symm.injective (Subtype.ext h)).symm
        simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne_x]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    let sgn0 : ℂ := if x₀.1 j = true then (-1 : ℂ) else 1
    let w : Fin (2 ^ (2 * k)) → ℂ :=
      (1 / 2 : ℂ) • (u + (Complex.I * sgn0) • ((spin4k2DiracHalfSpinPlus k).ρ gj *ᵥ u))
    have hwW : w ∈ W := W.smul_mem _ (W.add_mem huW (W.smul_mem _ (hW gj u huW)))
    have hw_eq : w = fun i ↦ if ((evenBits4k2Equiv k).symm i).1 j = x₀.1 j then u i else 0 := by
      ext i; dsimp [w, sgn0]; rw [hact i]
      cases ((evenBits4k2Equiv k).symm i).1 j <;> cases x₀.1 j <;> simp <;> ring_nf <;>
        rw [Complex.I_sq] <;> ring
    rwa [← hw_eq]
  have hfilter_all : ∀ (n : ℕ), n ≤ 2 * k + 1 →
      (fun i : Fin (2 ^ (2 * k)) ↦
        if ∀ j : Fin (2 * k + 1), j.val < n → ((evenBits4k2Equiv k).symm i).1 j =
          x₀.1 j then v i else 0) ∈ W := by
    intro n; induction n with
    | zero => intro _; simpa using hvW
    | succ n ih =>
        intro hn
        let j₀ : Fin (2 * k + 1) := ⟨n, by omega⟩
        have hnext := hdiag_proj j₀ _ (ih (by omega))
        convert hnext using 1; ext i
        by_cases h1 : ((evenBits4k2Equiv k).symm i).1 j₀ = x₀.1 j₀
        · by_cases h2 : ∀ j : Fin (2 * k + 1), j.val < n → ((evenBits4k2Equiv k).symm i).1 j =
            x₀.1 j
          · have hall : ∀ j : Fin (2 * k + 1),
              j.val < n + 1 → ((evenBits4k2Equiv k).symm i).1 j = x₀.1 j := fun j hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact h2 j hlt
              · have hj_eq : j = j₀ := Fin.ext heq
                exact hj_eq ▸ h1
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall]
          · have hnot : ¬ ∀ j : Fin (2 * k + 1),
              j.val < n + 1 → ((evenBits4k2Equiv k).symm i).1 j = x₀.1 j :=
              fun h ↦ h2 (fun j hj ↦ h j (by omega))
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot]
        · have hnot : ¬ ∀ j : Fin (2 * k + 1),
            j.val < n + 1 → ((evenBits4k2Equiv k).symm i).1 j = x₀.1 j :=
            fun h ↦ h1 (h j₀ (by simp [j₀]))
          rw [ite_eq_right h1, ite_eq_right hnot]
  have hsingle_v : v i₀ • Pi.single i₀ (1 : ℂ) ∈ W := by
    have h := hfilter_all (2 * k + 1) le_rfl
    convert h using 1; ext i
    by_cases hi : i = i₀
    · subst hi; simp [x₀]
    · have hne : ∃ j : Fin (2 * k + 1), ((evenBits4k2Equiv k).symm i).1 j ≠ x₀.1 j := by
        by_contra hall; push Not at hall
        exact hi ((evenBits4k2Equiv k).symm.injective (Subtype.ext (funext hall)))
      rcases hne with ⟨j, hj⟩
      have hnot : ¬ ∀ l : Fin (2 * k + 1),
        l.val < 2 * k + 1 → ((evenBits4k2Equiv k).symm i).1 l = x₀.1 l :=
        fun hf ↦ hj (hf j j.isLt)
      rw [ite_eq_right hnot]; simp [hi]
  have hei₀ : Pi.single i₀ (1 : ℂ) ∈ W := by
    have h := W.smul_mem (v i₀)⁻¹ hsingle_v
    rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at h
  exact hei₀

private lemma spin4k2Plus_eq_top (k : ℕ)
    {W : Submodule ℂ (Fin (2 ^ (2 * k)) → ℂ)}
    (hW : ∀ g : Spin4k2DiracGroup k, ∀ u ∈ W, (spin4k2DiracHalfSpinPlus k).ρ g *ᵥ u ∈ W)
    {i₀ : Fin (2 ^ (2 * k))} (hei₀ : Pi.single i₀ (1 : ℂ) ∈ W) : W = ⊤ := by
  have heq_n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  let x₀ : EvenBits4k2 k := (evenBits4k2Equiv k).symm i₀
  have hflip_step : ∀ (x : EvenBits4k2 k) (a b : Fin (2 * k + 1)), a ≠ b →
      Pi.single (evenBits4k2Equiv k x) (1 : ℂ) ∈ W →
      Pi.single (evenBits4k2Equiv k ⟨flipBitM a (flipBitM b x.1), by
        rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg, x.2]⟩) (1 : ℂ) ∈ W := by
    intro x a b hab hxW
    let ia : Fin (4 * k + 2) := ⟨2 * a.val, by omega⟩
    let ib : Fin (4 * k + 2) := ⟨2 * b.val, by omega⟩
    have ha_ne_b : ia ≠ ib := fun h ↦ hab (Fin.ext (by
      have := congrArg Fin.val h; dsimp [ia, ib] at this; omega))
    let g : Spin4k2DiracGroup k := cliffSpinExp (spin4k2CliffordSystem k)
      (cliffBiv_mem (spin4k2CliffordSystem k) ha_ne_b) (Real.pi / 2)
    have hg_val : g.1.1 = cliffGammaEven (2 * k + 1) ⟨2 * a.val, by omega⟩ *
        cliffGammaEven (2 * k + 1) ⟨2 * b.val, by omega⟩ := by
      change NormedSpace.exp ((Real.pi / 2) • _) = _
      rw [exp_smul_of_sq_eq_neg_one _ ((spin4k2CliffordSystem k).bivector_skew_and_sq ha_ne_b).2
        (Real.pi / 2)]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, spin4k2CliffordSystem, ia, ib]
    let x' : EvenBits4k2 k := ⟨flipBitM a (flipBitM b x.1), by
      rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg, x.2]⟩
    let sgn : ℂ := jwSignM a x'.1 * jwSignM b (flipBitM a x'.1)
    have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by
      have hsq : sgn * sgn = 1 := by
        dsimp [sgn]
        calc (jwSignM a x'.1 * jwSignM b (flipBitM a x'.1)) * (jwSignM a x'.1 *
               jwSignM b (flipBitM a x'.1))
            = (jwSignM a x'.1 * jwSignM a x'.1) * (jwSignM b (flipBitM a x'.1) *
              jwSignM b (flipBitM a x'.1)) := by ring
          _ = 1 := by rw [jwSignM_sq, jwSignM_sq, mul_one]
      rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
    have hact : (spin4k2DiracHalfSpinPlus k).ρ g *ᵥ Pi.single (evenBits4k2Equiv k x) (1 : ℂ) =
        sgn • Pi.single (evenBits4k2Equiv k x') (1 : ℂ) := by
      ext i
      simp only [spin4k2DiracHalfSpinPlus, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, Matrix.of_apply, Equiv.symm_apply_apply, hg_val, cliffGammaEven,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]
      rw [Matrix.mul_apply, Finset.sum_eq_single (flipBitM a ((evenBits4k2Equiv k).symm i).1)]
      · have hca : cliffBitIdxM (⟨2 * a.val, by omega⟩ : Fin (2 * (2 * k + 1))) = a :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        have hcb : cliffBitIdxM (⟨2 * b.val, by omega⟩ : Fin (2 * (2 * k + 1))) = b :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        have hma : (2 * a.val) % 2 = 0 := by omega
        have hmb : (2 * b.val) % 2 = 0 := by omega
        simp only [cliffGammaBitsM, Matrix.of_apply, hca, hcb, ↓reduceIte, cliffPhaseM, hma,
          hmb]
        have hiff : x.1 = flipBitM b (flipBitM a ((evenBits4k2Equiv k).symm i).1) ↔ i =
          evenBits4k2Equiv k x' :=
          ⟨fun h ↦ (evenBits4k2Equiv k).symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Subtype.ext (by
              change ((evenBits4k2Equiv k).symm i).1 = flipBitM a (flipBitM b x.1)
              rw [h, flipBitM_invol, flipBitM_invol])),
           fun h ↦ by subst h; simp [x', flipBitM_invol]⟩
        by_cases hi : i = evenBits4k2Equiv k x'
        · subst hi; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl]; simp [sgn]
        · rw [ite_eq_right (mt hiff.mp hi), ite_eq_right hi, mul_zero]
      · intro y _ hy
        have hca : cliffBitIdxM (⟨2 * a.val, by omega⟩ : Fin (2 * (2 * k + 1))) = a :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        simp only [cliffGammaBitsM, Matrix.of_apply, hca, hy, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmem := hW g _ hxW; rw [hact] at hmem
    have hsc := W.smul_mem sgn⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hsgn_ne, one_smul] at hsc
  have hreach : ∀ (d : ℕ) (y : EvenBits4k2 k),
      (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ y.1 j ≠ x₀.1 j).card ≤ d →
      Pi.single (evenBits4k2Equiv k y) (1 : ℂ) ∈ W := by
    intro d; induction d with
    | zero =>
        intro y hy0
        have hyx : y = x₀ := Subtype.ext (funext fun j ↦ by
          by_contra hne
          have hm : j ∈ Finset.univ.filter (fun l : Fin (2 * k + 1) ↦ y.1 l ≠ x₀.1 l) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          have := Finset.card_pos.mpr ⟨j, hm⟩; omega)
        rw [hyx]; simpa [x₀] using hei₀
    | succ d ih =>
        intro y hy
        set D := Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ y.1 j ≠ x₀.1 j)
        have hyD : D.card ≤ d + 1 := hy
        by_cases hD0 : D.card = 0
        · exact ih y (by change D.card ≤ d; omega)
        · have hD_even : Even D.card := by
            have hprod : chiralitySignM y.1 * chiralitySignM x₀.1 = (-1 : ℂ) ^ D.card := by
              unfold chiralitySignM; rw [← Finset.prod_mul_distrib]
              have hterm : ∀ j : Fin (2 * k + 1),
                  (if y.1 j = true then (-1 : ℂ) else 1) * (if x₀.1 j =
                    true then (-1 : ℂ) else 1) =
                  if j ∈ D then (-1 : ℂ) else 1 := fun j ↦ by
                simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
                cases y.1 j <;> cases x₀.1 j <;> simp
              simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
                Finset.prod_const]
              congr 2; ext j; simp
            rw [y.2, x₀.2, mul_one] at hprod
            rcases Nat.even_or_odd D.card with hev | hodd
            · exact hev
            · rw [hodd.neg_one_pow] at hprod; norm_num at hprod
          have hD2 : 2 ≤ D.card := by rcases hD_even with ⟨m, hm⟩; omega
          obtain ⟨a, haD⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
          obtain ⟨b, hbD⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem haD]; omega : 0 < (D.erase a).card)
          have hba : b ≠ a := (Finset.mem_erase.mp hbD).1
          have hbD' : b ∈ D := (Finset.mem_erase.mp hbD).2
          let y' : EvenBits4k2 k := ⟨flipBitM a (flipBitM b y.1), by
            rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg, y.2]⟩
          have hD' : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ y'.1 j ≠ x₀.1 j) =
            (D.erase a).erase b := by
            ext j
            simp only [D, y', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            have ha_ne : y.1 a ≠ x₀.1 a := (Finset.mem_filter.mp haD).2
            have hb_ne : y.1 b ≠ x₀.1 b := (Finset.mem_filter.mp hbD').2
            by_cases hja : j = a
            · subst hja
              simp [flipBitM, hba.symm]; cases hy1 : y.1 j <;> cases hx1 : x₀.1 j <;> simp_all
            · by_cases hjb : j = b
              · subst hjb
                simp [flipBitM, hja]; cases hy1 : y.1 j <;> cases hx1 : x₀.1 j <;> simp_all
              · simp [flipBitM, hja, hjb]
          have hcard_lt : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ y'.1 j ≠ x₀.1 j).card ≤
            d := by
            have : D.card ≤ d + 1 := hy
            rw [hD', Finset.card_erase_of_mem hbD, Finset.card_erase_of_mem haD]; omega
          have hy_back : (⟨flipBitM a (flipBitM b y'.1), by
              rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg,
                y'.2]⟩ : EvenBits4k2 k) = y :=
            Subtype.ext (by
              dsimp [y']; rw [flipBitM_comm hba.symm, flipBitM_invol, flipBitM_invol])
          simpa [hy_back] using hflip_step y' a b hba.symm (ih y' hcard_lt)
  rw [eq_top_iff]; intro u _
  have hu : u = ∑ i : Fin (2 ^ (2 * k)), u i • Pi.single i (1 : ℂ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [hu]
  refine Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) ?_
  rw [show i = evenBits4k2Equiv k ((evenBits4k2Equiv k).symm i) from ((evenBits4k2Equiv
    k).apply_symm_apply i).symm]
  exact hreach (2 * k + 1) _ ((Finset.card_filter_le _ _).trans_eq (by simp))

private lemma spin4k2Minus_single_mem (k : ℕ)
    {W : Submodule ℂ (Fin (2 ^ (2 * k)) → ℂ)}
    (hW : ∀ g : Spin4k2DiracGroup k, ∀ u ∈ W, (spin4k2DiracHalfSpinMinus k).ρ g *ᵥ u ∈ W)
    {v : Fin (2 ^ (2 * k)) → ℂ} (hvW : v ∈ W) {i₀ : Fin (2 ^ (2 * k))} (hi₀ : v i₀ ≠ 0) :
    Pi.single i₀ (1 : ℂ) ∈ W := by
  have heq_n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  let x₀ : OddBits4k2 k := (oddBits4k2Equiv k).symm i₀
  have hdiag_proj : ∀ (j : Fin (2 * k + 1)) (u : Fin (2 ^ (2 * k)) → ℂ), u ∈ W →
      (fun i ↦ if ((oddBits4k2Equiv k).symm i).1 j = x₀.1 j then u i else 0) ∈ W := by
    intro j u huW
    let a : Fin (4 * k + 2) := ⟨2 * j.val, by omega⟩
    let b : Fin (4 * k + 2) := ⟨2 * j.val + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    let gj : Spin4k2DiracGroup k := cliffSpinExp (spin4k2CliffordSystem k)
      (cliffBiv_mem (spin4k2CliffordSystem k) hab) (Real.pi / 2)
    have hgj_val : gj.1.1 =
        cliffGammaEven (2 * k + 1) ⟨2 * j.val, by omega⟩ *
        cliffGammaEven (2 * k + 1) ⟨2 * j.val + 1, by omega⟩ := by
      change NormedSpace.exp ((Real.pi / 2) • _) = _
      rw [exp_smul_of_sq_eq_neg_one _ ((spin4k2CliffordSystem k).bivector_skew_and_sq hab).2
        (Real.pi / 2)]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, spin4k2CliffordSystem, a, b]
    have hact : ∀ i : Fin (2 ^ (2 * k)), ((spin4k2DiracHalfSpinMinus k).ρ gj *ᵥ u) i =
        ((-Complex.I) * (if ((oddBits4k2Equiv k).symm i).1 j = true then (-1 : ℂ) else 1)) *
          u i := fun i ↦ by
      simp only [spin4k2DiracHalfSpinMinus, Matrix.mulVec, dotProduct, Matrix.of_apply, hgj_val,
        cliffGammaEven, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          cliffGammaBitsM_pair_prod]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.submatrix_apply]
      · intro l _ hli
        have hne_x : ((oddBits4k2Equiv k).symm i).1 ≠ ((oddBits4k2Equiv k).symm l).1 :=
          fun h ↦ hli ((oddBits4k2Equiv k).symm.injective (Subtype.ext h)).symm
        simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne_x]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    let sgn0 : ℂ := if x₀.1 j = true then (-1 : ℂ) else 1
    let w : Fin (2 ^ (2 * k)) → ℂ :=
      (1 / 2 : ℂ) • (u + (Complex.I * sgn0) • ((spin4k2DiracHalfSpinMinus k).ρ gj *ᵥ u))
    have hwW : w ∈ W := W.smul_mem _ (W.add_mem huW (W.smul_mem _ (hW gj u huW)))
    have hw_eq : w = fun i ↦ if ((oddBits4k2Equiv k).symm i).1 j = x₀.1 j then u i else 0 := by
      ext i; dsimp [w, sgn0]; rw [hact i]
      cases ((oddBits4k2Equiv k).symm i).1 j <;> cases x₀.1 j <;> simp <;> ring_nf <;>
        rw [Complex.I_sq] <;> ring
    rwa [← hw_eq]
  have hfilter_all : ∀ (n : ℕ), n ≤ 2 * k + 1 →
      (fun i : Fin (2 ^ (2 * k)) ↦
        if ∀ j : Fin (2 * k + 1), j.val < n → ((oddBits4k2Equiv k).symm i).1 j =
          x₀.1 j then v i else 0) ∈ W := by
    intro n; induction n with
    | zero => intro _; simpa using hvW
    | succ n ih =>
        intro hn
        let j₀ : Fin (2 * k + 1) := ⟨n, by omega⟩
        have hnext := hdiag_proj j₀ _ (ih (by omega))
        convert hnext using 1; ext i
        by_cases h1 : ((oddBits4k2Equiv k).symm i).1 j₀ = x₀.1 j₀
        · by_cases h2 : ∀ j : Fin (2 * k + 1), j.val < n → ((oddBits4k2Equiv k).symm i).1 j =
            x₀.1 j
          · have hall : ∀ j : Fin (2 * k + 1),
              j.val < n + 1 → ((oddBits4k2Equiv k).symm i).1 j = x₀.1 j := fun j hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact h2 j hlt
              · have hj_eq : j = j₀ := Fin.ext heq
                exact hj_eq ▸ h1
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall]
          · have hnot : ¬ ∀ j : Fin (2 * k + 1),
              j.val < n + 1 → ((oddBits4k2Equiv k).symm i).1 j = x₀.1 j :=
              fun h ↦ h2 (fun j hj ↦ h j (by omega))
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot]
        · have hnot : ¬ ∀ j : Fin (2 * k + 1),
            j.val < n + 1 → ((oddBits4k2Equiv k).symm i).1 j = x₀.1 j :=
            fun h ↦ h1 (h j₀ (by simp [j₀]))
          rw [ite_eq_right h1, ite_eq_right hnot]
  have hsingle_v : v i₀ • Pi.single i₀ (1 : ℂ) ∈ W := by
    have h := hfilter_all (2 * k + 1) le_rfl
    convert h using 1; ext i
    by_cases hi : i = i₀
    · subst hi; simp [x₀]
    · have hne : ∃ j : Fin (2 * k + 1), ((oddBits4k2Equiv k).symm i).1 j ≠ x₀.1 j := by
        by_contra hall; push Not at hall
        exact hi ((oddBits4k2Equiv k).symm.injective (Subtype.ext (funext hall)))
      rcases hne with ⟨j, hj⟩
      have hnot : ¬ ∀ l : Fin (2 * k + 1),
        l.val < 2 * k + 1 → ((oddBits4k2Equiv k).symm i).1 l = x₀.1 l :=
        fun hf ↦ hj (hf j j.isLt)
      rw [ite_eq_right hnot]; simp [hi]
  have hei₀ : Pi.single i₀ (1 : ℂ) ∈ W := by
    have h := W.smul_mem (v i₀)⁻¹ hsingle_v
    rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at h
  exact hei₀

private lemma spin4k2Minus_eq_top (k : ℕ)
    {W : Submodule ℂ (Fin (2 ^ (2 * k)) → ℂ)}
    (hW : ∀ g : Spin4k2DiracGroup k, ∀ u ∈ W, (spin4k2DiracHalfSpinMinus k).ρ g *ᵥ u ∈ W)
    {i₀ : Fin (2 ^ (2 * k))} (hei₀ : Pi.single i₀ (1 : ℂ) ∈ W) : W = ⊤ := by
  have heq_n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  let x₀ : OddBits4k2 k := (oddBits4k2Equiv k).symm i₀
  have hflip_step : ∀ (x : OddBits4k2 k) (a b : Fin (2 * k + 1)), a ≠ b →
      Pi.single (oddBits4k2Equiv k x) (1 : ℂ) ∈ W →
      Pi.single (oddBits4k2Equiv k ⟨flipBitM a (flipBitM b x.1), by
        rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg, x.2]⟩) (1 : ℂ) ∈ W := by
    intro x a b hab hxW
    let ia : Fin (4 * k + 2) := ⟨2 * a.val, by omega⟩
    let ib : Fin (4 * k + 2) := ⟨2 * b.val, by omega⟩
    have ha_ne_b : ia ≠ ib := fun h ↦ hab (Fin.ext (by
      have := congrArg Fin.val h; dsimp [ia, ib] at this; omega))
    let g : Spin4k2DiracGroup k := cliffSpinExp (spin4k2CliffordSystem k)
      (cliffBiv_mem (spin4k2CliffordSystem k) ha_ne_b) (Real.pi / 2)
    have hg_val : g.1.1 = cliffGammaEven (2 * k + 1) ⟨2 * a.val, by omega⟩ *
        cliffGammaEven (2 * k + 1) ⟨2 * b.val, by omega⟩ := by
      change NormedSpace.exp ((Real.pi / 2) • _) = _
      rw [exp_smul_of_sq_eq_neg_one _ ((spin4k2CliffordSystem k).bivector_skew_and_sq ha_ne_b).2
        (Real.pi / 2)]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, spin4k2CliffordSystem, ia, ib]
    let x' : OddBits4k2 k := ⟨flipBitM a (flipBitM b x.1), by
      rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg, x.2]⟩
    let sgn : ℂ := jwSignM a x'.1 * jwSignM b (flipBitM a x'.1)
    have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by
      have hsq : sgn * sgn = 1 := by
        dsimp [sgn]
        calc (jwSignM a x'.1 * jwSignM b (flipBitM a x'.1)) * (jwSignM a x'.1 *
               jwSignM b (flipBitM a x'.1))
            = (jwSignM a x'.1 * jwSignM a x'.1) * (jwSignM b (flipBitM a x'.1) *
              jwSignM b (flipBitM a x'.1)) := by ring
          _ = 1 := by rw [jwSignM_sq, jwSignM_sq, mul_one]
      rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
    have hact : (spin4k2DiracHalfSpinMinus k).ρ g *ᵥ Pi.single (oddBits4k2Equiv k x) (1 : ℂ) =
        sgn • Pi.single (oddBits4k2Equiv k x') (1 : ℂ) := by
      ext i
      simp only [spin4k2DiracHalfSpinMinus, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, Matrix.of_apply, Equiv.symm_apply_apply, hg_val, cliffGammaEven,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]
      rw [Matrix.mul_apply, Finset.sum_eq_single (flipBitM a ((oddBits4k2Equiv k).symm i).1)]
      · have hca : cliffBitIdxM (⟨2 * a.val, by omega⟩ : Fin (2 * (2 * k + 1))) = a :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        have hcb : cliffBitIdxM (⟨2 * b.val, by omega⟩ : Fin (2 * (2 * k + 1))) = b :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        have hma : (2 * a.val) % 2 = 0 := by omega
        have hmb : (2 * b.val) % 2 = 0 := by omega
        simp only [cliffGammaBitsM, Matrix.of_apply, hca, hcb, ↓reduceIte, cliffPhaseM, hma,
          hmb]
        have hiff : x.1 = flipBitM b (flipBitM a ((oddBits4k2Equiv k).symm i).1) ↔ i =
          oddBits4k2Equiv k x' :=
          ⟨fun h ↦ (oddBits4k2Equiv k).symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Subtype.ext (by
              change ((oddBits4k2Equiv k).symm i).1 = flipBitM a (flipBitM b x.1)
              rw [h, flipBitM_invol, flipBitM_invol])),
           fun h ↦ by subst h; simp [x', flipBitM_invol]⟩
        by_cases hi : i = oddBits4k2Equiv k x'
        · subst hi; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl]; simp [sgn]
        · rw [ite_eq_right (mt hiff.mp hi), ite_eq_right hi, mul_zero]
      · intro y _ hy
        have hca : cliffBitIdxM (⟨2 * a.val, by omega⟩ : Fin (2 * (2 * k + 1))) = a :=
          Fin.ext (by dsimp [cliffBitIdxM]; omega)
        simp only [cliffGammaBitsM, Matrix.of_apply, hca, hy, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmem := hW g _ hxW; rw [hact] at hmem
    have hsc := W.smul_mem sgn⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hsgn_ne, one_smul] at hsc
  have hreach : ∀ (d : ℕ) (y : OddBits4k2 k),
      (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ y.1 j ≠ x₀.1 j).card ≤ d →
      Pi.single (oddBits4k2Equiv k y) (1 : ℂ) ∈ W := by
    intro d; induction d with
    | zero =>
        intro y hy0
        have hyx : y = x₀ := Subtype.ext (funext fun j ↦ by
          by_contra hne
          have hm : j ∈ Finset.univ.filter (fun l : Fin (2 * k + 1) ↦ y.1 l ≠ x₀.1 l) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          have := Finset.card_pos.mpr ⟨j, hm⟩; omega)
        rw [hyx]; simpa [x₀] using hei₀
    | succ d ih =>
        intro y hy
        set D := Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ y.1 j ≠ x₀.1 j)
        have hyD : D.card ≤ d + 1 := hy
        by_cases hD0 : D.card = 0
        · exact ih y (by change D.card ≤ d; omega)
        · have hD_even : Even D.card := by
            have hprod : chiralitySignM y.1 * chiralitySignM x₀.1 = (-1 : ℂ) ^ D.card := by
              unfold chiralitySignM; rw [← Finset.prod_mul_distrib]
              have hterm : ∀ j : Fin (2 * k + 1),
                  (if y.1 j = true then (-1 : ℂ) else 1) * (if x₀.1 j =
                    true then (-1 : ℂ) else 1) =
                  if j ∈ D then (-1 : ℂ) else 1 := fun j ↦ by
                simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
                cases y.1 j <;> cases x₀.1 j <;> simp
              simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
                Finset.prod_const]
              congr 2; ext j; simp
            rw [y.2, x₀.2] at hprod; norm_num at hprod
            rcases Nat.even_or_odd D.card with hev | hodd
            · exact hev
            · rw [hodd.neg_one_pow] at hprod; norm_num at hprod
          have hD2 : 2 ≤ D.card := by rcases hD_even with ⟨m, hm⟩; omega
          obtain ⟨a, haD⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
          obtain ⟨b, hbD⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem haD]; omega : 0 < (D.erase a).card)
          have hba : b ≠ a := (Finset.mem_erase.mp hbD).1
          have hbD' : b ∈ D := (Finset.mem_erase.mp hbD).2
          let y' : OddBits4k2 k := ⟨flipBitM a (flipBitM b y.1), by
            rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg, y.2]⟩
          have hD' : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ y'.1 j ≠ x₀.1 j) =
            (D.erase a).erase b := by
            ext j
            simp only [D, y', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            have ha_ne : y.1 a ≠ x₀.1 a := (Finset.mem_filter.mp haD).2
            have hb_ne : y.1 b ≠ x₀.1 b := (Finset.mem_filter.mp hbD').2
            by_cases hja : j = a
            · subst hja
              simp [flipBitM, hba.symm]; cases hy1 : y.1 j <;> cases hx1 : x₀.1 j <;> simp_all
            · by_cases hjb : j = b
              · subst hjb
                simp [flipBitM, hja]; cases hy1 : y.1 j <;> cases hx1 : x₀.1 j <;> simp_all
              · simp [flipBitM, hja, hjb]
          have hcard_lt : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ y'.1 j ≠ x₀.1 j).card ≤
            d := by
            have : D.card ≤ d + 1 := hy
            rw [hD', Finset.card_erase_of_mem hbD, Finset.card_erase_of_mem haD]; omega
          have hy_back : (⟨flipBitM a (flipBitM b y'.1), by
              rw [chiralitySignM_flipBit, chiralitySignM_flipBit, neg_neg,
                y'.2]⟩ : OddBits4k2 k) = y :=
            Subtype.ext (by
              dsimp [y']; rw [flipBitM_comm hba.symm, flipBitM_invol, flipBitM_invol])
          simpa [hy_back] using hflip_step y' a b hba.symm (ih y' hcard_lt)
  rw [eq_top_iff]; intro u _
  have hu : u = ∑ i : Fin (2 ^ (2 * k)), u i • Pi.single i (1 : ℂ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [hu]
  refine Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) ?_
  rw [show i = oddBits4k2Equiv k ((oddBits4k2Equiv k).symm i) from ((oddBits4k2Equiv
    k).apply_symm_apply i).symm]
  exact hreach (2 * k + 1) _ ((Finset.card_filter_le _ _).trans_eq (by simp))

/-- Subspace irreducibility of `spin4k2DiracHalfSpinPlus k` and `spin4k2DiracHalfSpinMinus k` (`k ≥
  1`). -/
private theorem spin4k2DiracHalfSpin_isSubspaceIrreducible (k : ℕ) :
    IsSubspaceIrreducible (spin4k2DiracHalfSpinPlus k) ∧
    IsSubspaceIrreducible (spin4k2DiracHalfSpinMinus k) := by
  constructor
  · refine ⟨Nat.two_pow_pos (2 * k), fun W hW ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 ^ (2 * k)), v i₀ ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hv0 (funext hnone)
      exact spin4k2Plus_eq_top k hW (spin4k2Plus_single_mem k hW hvW hi₀)
  · refine ⟨Nat.two_pow_pos (2 * k), fun W hW ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 ^ (2 * k)), v i₀ ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hv0 (funext hnone)
      exact spin4k2Minus_eq_top k hW (spin4k2Minus_single_mem k hW hvW hi₀)

/-- Exact center cardinality `Nat.card (Subgroup.center (Spin4k2DiracGroup k)) = 4` (`k ≥ 2`) and
global injectivity of the positive-chirality Weyl representation `S_+`! -/
private lemma spin4k2Dirac_center_and_weyl_injective (k : ℕ) (hk : 2 ≤ k) :
    Nat.card (cliffSpinToSO (spin4k2CliffordSystem k) Nat.one_le_two_pow).ker = 2 ∧
    Nat.card (Subgroup.center (Spin4k2DiracGroup k)) = 4 ∧
    Function.Injective (spin4k2DiracHalfSpinPlus k).ρ := by
  let S := spin4k2CliffordSystem k
  have hd_pos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  obtain ⟨hsurj, hcent⟩ := cliffSpinToSO_surjective_and_center S (by omega) hd_pos
  have hirr := spin4k2DiracHalfSpin_isSubspaceIrreducible k
  -- Step 1: Any `u ∈ ker(cliffSpinToSO)` acts as `cp • 1` on `S_+` and `cm • 1` on `S_-`, and `u
  -- γ_0 uᴴ = γ_0` forces `cp = cm`!
  have hker_card : Nat.card (cliffSpinToSO S hd_pos).ker = 2 := by
    refine cliffSpinToSO_ker_card_two S (by omega) hd_pos fun u hu ↦ ?_
    have huZ : u ∈ Subgroup.center (Spin4k2DiracGroup k) := by
      rw [← hcent, Subgroup.mem_comap, MonoidHom.mem_ker.mp hu]
      exact (Subgroup.center (SONGroup (4 * k + 2))).one_mem
    obtain ⟨cp, hcp⟩ := hirr.1.toIsSchurIrreducible ((spin4k2DiracHalfSpinPlus k).ρ u) fun g ↦ by
      rw [← (spin4k2DiracHalfSpinPlus k).ρ_mul, ← (spin4k2DiracHalfSpinPlus k).ρ_mul,
        Subgroup.mem_center_iff.mp huZ g]
    obtain ⟨cm, hcm⟩ := hirr.2.toIsSchurIrreducible ((spin4k2DiracHalfSpinMinus k).ρ u) fun g ↦ by
      rw [← (spin4k2DiracHalfSpinMinus k).ρ_mul, ← (spin4k2DiracHalfSpinMinus k).ρ_mul,
        Subgroup.mem_center_iff.mp huZ g]
    have hu_diag : u.1.1 = ((cp + cm) / 2) • 1 + ((cp - cm) / 2) • chiralityM (2 * k + 1) := by
      ext a b
      let x := (bitsMEquiv (2 * k + 1)).symm a
      let y := (bitsMEquiv (2 * k + 1)).symm b
      rw [show a = bitsMEquiv (2 * k + 1) x from ((bitsMEquiv (2 * k + 1)).apply_symm_apply a).symm,
          show b = bitsMEquiv (2 * k + 1) y from ((bitsMEquiv (2 * k + 1)).apply_symm_apply b).symm]
      rcases chiralitySignM_eq_one_or_neg_one x with hx | hx <;>
        rcases chiralitySignM_eq_one_or_neg_one y with hy | hy
      · have h := congrFun (congrFun hcp (evenBits4k2Equiv k ⟨x, hx⟩)) (evenBits4k2Equiv k ⟨y, hy⟩)
        simp only [spin4k2DiracHalfSpinPlus, Matrix.of_apply, Equiv.symm_apply_apply,
          Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Equiv.apply_eq_iff_eq, Subtype.mk.injEq] at h
        rw [h]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, chiralityM,
          chiralityBitsM, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, smul_eq_mul, hx]
        split_ifs <;> ring
      · have hd' : chiralitySignM x ≠ chiralitySignM y := by rw [hx, hy]; norm_num
        have hxy : x ≠ y := fun h ↦ hd' (congrArg chiralitySignM h)
        rw [spin4k2Dirac_offdiag_zero k u hd']
        simp [Matrix.one_apply_ne ((bitsMEquiv (2 * k + 1)).injective.ne hxy), chiralityM,
          chiralityBitsM,
          Matrix.diagonal_apply_ne _ ((bitsMEquiv (2 * k + 1)).injective.ne hxy)]
      · have hd' : chiralitySignM x ≠ chiralitySignM y := by rw [hx, hy]; norm_num
        have hxy : x ≠ y := fun h ↦ hd' (congrArg chiralitySignM h)
        rw [spin4k2Dirac_offdiag_zero k u hd']
        simp [Matrix.one_apply_ne ((bitsMEquiv (2 * k + 1)).injective.ne hxy), chiralityM,
          chiralityBitsM,
          Matrix.diagonal_apply_ne _ ((bitsMEquiv (2 * k + 1)).injective.ne hxy)]
      · have h := congrFun (congrFun hcm (oddBits4k2Equiv k ⟨x, hx⟩)) (oddBits4k2Equiv k ⟨y, hy⟩)
        simp only [spin4k2DiracHalfSpinMinus, Matrix.of_apply, Equiv.symm_apply_apply,
          Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Equiv.apply_eq_iff_eq, Subtype.mk.injEq] at h
        rw [h]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, chiralityM,
          chiralityBitsM, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, smul_eq_mul, hx]
        split_ifs <;> ring
    -- `u ∈ ker(cliffSpinToSO)` implies `u * γ_0 * uᴴ = γ_0`!
    have hγ0_fixed : u.1.1 * S.gamma ⟨0, by omega⟩ * u.1.1ᴴ = S.gamma ⟨0, by omega⟩ := by
      have hd_r : (0 : ℝ) < (2 ^ (2 * k + 1) : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
      have hexp_g : ∀ M ∈ Submodule.span ℝ (Set.range S.gamma),
          M = ∑ a : Fin (4 * k + 2), ((1 / ((2 ^ (2 * k + 1) : ℕ) : ℝ)) * frobInner (S.gamma a) M) •
            S.gamma a := by
        intro M hM
        refine Submodule.span_induction ?_ (by simp [frobInner_zero_right])
          (fun A B _ _ hA hB ↦ by
            simp only [frobInner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
            rw [← hA, ← hB])
          (fun r A _ hA ↦ by
            simp only [frobInner_smul_right, mul_left_comm _ r]
            conv_rhs => arg 2; ext a; rw [mul_smul]
            rw [← Finset.smul_sum, ← hA]) hM
        rintro _ ⟨a, rfl⟩
        rw [Finset.sum_eq_single a]
        · rw [S.gamma_frobInner, ite_eq_left rfl, one_div_mul_cancel hd_r.ne', one_smul]
        · intro b _ hba; rw [S.gamma_frobInner, ite_eq_right hba, mul_zero, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      let i0_4k2 : Fin (4 * k + 2) := ⟨0, by omega⟩
      rw [hexp_g _ (cliffSpin_preserves_gammaSpan S u i0_4k2), Finset.sum_eq_single i0_4k2]
      · have h00 := congrArg Complex.re (congrFun (congrFun (congrArg (fun x : SONGroup (4 * k +
          2) ↦ x.1.1) (MonoidHom.mem_ker.mp hu)) i0_4k2) i0_4k2)
        change ((1 / ((2 ^ (2 * k + 1) : ℕ) : ℝ)) * frobInner (S.gamma i0_4k2) (u.1.1 *
          S.gamma i0_4k2 * u.1.1ᴴ)) = 1 at h00
        rw [h00, one_smul]
      · intro a _ ha0
        have ha := congrArg Complex.re (congrFun (congrFun (congrArg (fun x : SONGroup (4 * k + 2) ↦
          x.1.1) (MonoidHom.mem_ker.mp hu)) a) i0_4k2)
        change ((1 / ((2 ^ (2 * k + 1) : ℕ) : ℝ)) * frobInner (S.gamma a) (u.1.1 * S.gamma i0_4k2 *
          u.1.1ᴴ)) =
          ((1 : Matrix (Fin (4 * k + 2)) (Fin (4 * k + 2)) ℂ) a i0_4k2).re at ha
        rw [Matrix.one_apply_ne ha0, Complex.zero_re] at ha
        rw [ha, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hu_comm_γ0 : u.1.1 * S.gamma ⟨0, by omega⟩ = S.gamma ⟨0, by omega⟩ * u.1.1 := by
      have h1 := congrArg (· * u.1.1) hγ0_fixed
      have huH : u.1.1ᴴ * u.1.1 = 1 := (Unitary.mem_iff.mp u.1.2).1
      simpa [Matrix.mul_assoc, huH] using h1
    -- Since `Γ` anticommutes with `γ_0`, `(cp - cm) • (Γ * γ_0) = 0`!
    have hdiff0 : cp = cm := by
      rw [hu_diag, Matrix.add_mul, Matrix.mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one] at hu_comm_γ0
      have hanti0 : chiralityM (2 * k + 1) * S.gamma ⟨0, by omega⟩ =
          -(S.gamma ⟨0, by omega⟩ * chiralityM (2 * k + 1)) := by
        dsimp [S, spin4k2CliffordSystem]; exact chiralityM_anticomm_gamma (2 * k + 1) _
      rw [hanti0, smul_neg] at hu_comm_γ0
      have hsub0 : (cp - cm) • (S.gamma ⟨0, by omega⟩ * chiralityM (2 * k + 1)) = 0 := by
        ext i j
        have hij := congrFun (congrFun hu_comm_γ0 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply,
          smul_eq_mul] at hij ⊢
        linear_combination -hij
      by_contra hne
      have hmat0 : S.gamma ⟨0, by omega⟩ * chiralityM (2 * k + 1) = 0 :=
        (smul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hne)
      have hsq1 : (S.gamma ⟨0, by omega⟩ * chiralityM (2 * k + 1)) *
          (chiralityM (2 * k + 1) * S.gamma ⟨0, by omega⟩) = 1 := by
        calc S.gamma ⟨0, by
               omega⟩ * chiralityM (2 * k + 1) * (chiralityM (2 * k + 1) * S.gamma ⟨0, by omega⟩)
            = S.gamma ⟨0, by
              omega⟩ * (chiralityM (2 * k + 1) * chiralityM (2 * k + 1)) * S.gamma ⟨0, by
                omega⟩ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [chiralityM_mul_self, Matrix.mul_one, S.mul_self]
      rw [hmat0, Matrix.zero_mul] at hsq1
      have h01 := congrFun (congrFun hsq1 ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
      simp at h01
    refine ⟨cp, ?_⟩
    rw [hu_diag, ← hdiff0, sub_self, zero_div, zero_smul, add_zero]
    have hc2 : (cp + cp) / 2 = cp := by ring
    rw [hc2]
  -- Step 2: Lagrange on `Z(Spin4k2DiracGroup k) →* SONGroup (4*k+2)` gives `|Z| = 2 * 2 = 4`!
  have hZ_card : Nat.card (Subgroup.center (Spin4k2DiracGroup k)) = 4 := by
    let f : Subgroup.center (Spin4k2DiracGroup k) →* SONGroup (4 * k + 2) :=
      { toFun := fun z ↦ cliffSpinToSO S hd_pos z.1
        map_one' := map_one _
        map_mul' := fun x y ↦ map_mul _ x.1 y.1 }
    have : f.ker.Normal := f.normal_ker
    have hrange : f.range = Subgroup.center (SONGroup (4 * k + 2)) := by
      ext R
      simp only [f, MonoidHom.mem_range, MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · rintro ⟨⟨u, huZ⟩, rfl⟩
        rw [← hcent] at huZ
        exact huZ
      · intro hR
        obtain ⟨u, rfl⟩ := hsurj R
        exact ⟨⟨u, by rw [← hcent]; exact hR⟩, rfl⟩
    have heq_quot : (Subgroup.center (Spin4k2DiracGroup k) ⧸ f.ker) ≃* f.range :=
      QuotientGroup.quotientKerEquivRange f
    have hker_le_Z : (cliffSpinToSO S hd_pos).ker ≤ Subgroup.center (Spin4k2DiracGroup k) := by
      intro u hu; rw [← hcent, Subgroup.mem_comap, MonoidHom.mem_ker.mp hu]
      exact (Subgroup.center (SONGroup (4 * k + 2))).one_mem
    have heq_K : f.ker ≃ (cliffSpinToSO S hd_pos).ker :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hker_le_Z y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hev : Even (4 * k + 2) := ⟨2 * k + 1, by omega⟩
    have hcard_range : Nat.card f.range = 2 := by
      rw [hrange]
      exact son_center_even (4 * k + 2) (by omega) hev
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [Nat.card_congr heq_quot.toEquiv, Nat.card_congr heq_K, hcard_range, hker_card] at hc
    exact hc
  -- Step 3: Build `L_Dirac` and exhibit cyclic order-4 generator `z₀` whose 4 powers are distinct
  -- on `S_+`!
  let L_Dirac : IsCompactConnectedSimpleLieGroup (Spin4k2DiracGroup k) :=
    { connected := connectedSpace_cliffSpin S
      repDim := 2 ^ (2 * k)
      hrepDim := by
        have : 2 ^ 4 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      carrier :=
        { rep := spin4k2DiracHalfSpinPlus k
          two_le_dim := by
            have : 2 ^ 4 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          subspace_irred := hirr.1 }
      quotientDatum := (CompactSimpleGaugeFamily.spinDodd k hk).toCentralQuotientDatum
      hCenter_finite := by
        let : Finite (Subgroup.center (Spin4k2DiracGroup k)) := Nat.finite_of_card_ne_zero (by
          omega)
        exact Set.toFinite _
      hCenter_card := hZ_card
      hClosedNormal_dichotomy := (cliffSpin_normal_and_adjointSimple S (by omega) hd_pos).1
      hAdjointSimple := (cliffSpin_normal_and_adjointSimple S (by omega) hd_pos).2 }
  -- Construct `z₀ = ∏_{j < 2k+1} exp((π/2) • γ_{2j} γ_{2j+1}) ∈ Spin4k2DiracGroup k`.
  let pairElt : Fin (2 * k + 1) → Spin4k2DiracGroup k := fun j ↦
    have hne : (⟨2 * j.val, by omega⟩ : Fin (4 * k + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    cliffSpinExp S (cliffBiv_mem S hne) (Real.pi / 2)
  have hpair_val : ∀ j : Fin (2 * k + 1),
      (pairElt j).1.1 =
        cliffGammaEven (2 * k + 1) ⟨2 * j.val, by omega⟩ *
        cliffGammaEven (2 * k + 1) ⟨2 * j.val + 1, by omega⟩ := fun j ↦ by
    have hne : (⟨2 * j.val, by omega⟩ : Fin (4 * k + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    change NormedSpace.exp ((Real.pi / 2) • _) = _
    rw [exp_smul_of_sq_eq_neg_one _ (S.bivector_skew_and_sq hne).2 (Real.pi / 2)]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, S, spin4k2CliffordSystem]
  let z0 : Spin4k2DiracGroup k := ((List.finRange (2 * k + 1)).map pairElt).prod
  have hz0_val : z0.1.1 = (((-1 : ℂ) ^ k) * (-Complex.I)) • chiralityM (2 * k + 1) := by
    have hlist : ∀ (L : List (Fin (2 * k + 1))),
        ((L.map pairElt).prod).1.1 =
          Matrix.reindex (bitsMEquiv (2 * k + 1)) (bitsMEquiv (2 * k + 1))
            (Matrix.diagonal fun x : BitsM (2 * k + 1) ↦
              (L.map fun j ↦ (-Complex.I) * (if x j = true then (-1 : ℂ) else 1)).prod) := by
      intro L; induction L with
      | nil =>
          simp only [List.map_nil, List.prod_nil, Matrix.reindex_apply]
          ext i j; simp [Matrix.one_apply]
      | cons j tl ih =>
          simp only [List.map_cons, List.prod_cons]
          change (pairElt j).1.1 * ((tl.map pairElt).prod).1.1 = _
          rw [hpair_val j, ih]
          simp only [cliffGammaEven, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
            cliffGammaBitsM_pair_prod, Matrix.diagonal_mul_diagonal]
    change (((List.finRange (2 * k + 1)).map pairElt).prod).1.1 = _
    rw [hlist]
    ext i j
    simp only [chiralityM, chiralityBitsM, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hxy
    · have hlf : ∀ (L : List (Fin (2 * k + 1))) (f : Fin (2 * k + 1) → ℂ), L.Nodup →
          (L.map f).prod = ∏ j ∈ L.toFinset, f j := fun L f hnd ↦ by
        induction L with
        | nil => simp
        | cons a t ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons, ih hnd.2, List.toFinset_cons,
              Finset.prod_insert (by simpa using hnd.1)]
      rw [hlf _ _ (List.nodup_finRange _),
        show (List.finRange (2 * k + 1)).toFinset = Finset.univ by ext j; simp,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow : (-Complex.I) ^ (2 * k + 1) = (-1 : ℂ) ^ k * (-Complex.I) := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow]; rfl
    · simp
  have hz0_cent : z0 ∈ Subgroup.center (Spin4k2DiracGroup k) := by
    rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; apply Subtype.ext
    change g.1.1 * z0.1.1 = z0.1.1 * g.1.1
    rw [hz0_val, Matrix.mul_smul, Matrix.smul_mul, (spin4k2Dirac_comm_chirality k g).symm]
  have hz0_plus : (spin4k2DiracHalfSpinPlus k).ρ z0 = (((-1 : ℂ) ^ k) * (-Complex.I)) • 1 := by
    ext i j
    simp only [spin4k2DiracHalfSpinPlus, Matrix.of_apply, hz0_val, Matrix.smul_apply, chiralityM,
      chiralityBitsM, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [((evenBits4k2Equiv k).symm i).2]
    · have hne : ((evenBits4k2Equiv k).symm i).1 ≠ ((evenBits4k2Equiv k).symm j).1 :=
        fun h ↦ hij ((evenBits4k2Equiv k).symm.injective (Subtype.ext h))
      simp [hij, hne]
  -- Powers `z0 ^ m` (`m : Fin 4`) give 4 distinct elements in `Z(Spin4k2DiracGroup k)` AND 4
  -- distinct matrices on `S_+`!
  let ω : ℂ := ((-1 : ℂ) ^ k) * (-Complex.I)
  have hω_im : ω.re = 0 ∧ (ω = Complex.I ∨ ω = -Complex.I) := by
    rcases Nat.even_or_odd k with hev | hodd
    · dsimp [ω]; rw [hev.neg_one_pow]; simp
    · dsimp [ω]; rw [hodd.neg_one_pow]; simp
  have hpow_plus : ∀ m : ℕ, (spin4k2DiracHalfSpinPlus k).ρ (z0 ^ m) = (ω ^ m) • 1 := fun m ↦ by
    induction m with
    | zero => simp [(spin4k2DiracHalfSpinPlus k).ρ_one]
    | succ m ih =>
        rw [pow_succ z0 m, (spin4k2DiracHalfSpinPlus k).ρ_mul, ih, hz0_plus,
          Algebra.smul_mul_assoc, Matrix.one_mul, smul_smul, pow_succ ω m]
  have hinj_4 : Function.Injective (fun m : Fin 4 ↦ (spin4k2DiracHalfSpinPlus k).ρ (z0 ^ m.val)) :=
    by
    intro a b hab
    have h00 := congrFun (congrFun hab ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
    dsimp only at h00
    rw [hpow_plus, hpow_plus] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rcases hω_im.2 with hω | hω <;> rw [hω] at h00
    · fin_cases a <;> fin_cases b
      all_goals first | rfl | (exfalso; simp only [pow_succ, pow_zero, Complex.ext_iff,
        Complex.one_re, Complex.one_im] at h00; norm_num at h00)
    · fin_cases a <;> fin_cases b
      all_goals first | rfl | (exfalso; simp only [pow_succ, pow_zero, mul_neg, Complex.ext_iff,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im] at h00; norm_num at h00)
  let fZ : Fin 4 → Subgroup.center (Spin4k2DiracGroup k) :=
    fun m ↦ ⟨z0 ^ m.val, (Subgroup.center _).pow_mem hz0_cent m.val⟩
  have hfZ_inj : Function.Injective fZ := fun a b hab ↦
    hinj_4 (congrArg (fun z : Subgroup.center _ ↦ (spin4k2DiracHalfSpinPlus k).ρ z.1) hab)
  let : Finite (Subgroup.center (Spin4k2DiracGroup k)) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (Subgroup.center (Spin4k2DiracGroup k)) := Fintype.ofFinite _
  have hcard_fintype : Fintype.card (Subgroup.center (Spin4k2DiracGroup k)) =
    Fintype.card (Fin 4) := by
    rw [← Nat.card_eq_fintype_card, hZ_card, Fintype.card_fin]
  have hfZ_surj : Function.Surjective fZ :=
    ((Fintype.bijective_iff_injective_and_card fZ).mpr ⟨hfZ_inj, hcard_fintype.symm⟩).2
  -- Therefore `repKer (spin4k2DiracHalfSpinPlus k) = ⊥`!
  have hker_le : repKer (spin4k2DiracHalfSpinPlus k) ≤ Subgroup.center (Spin4k2DiracGroup k) :=
    (repKer_le_center_of_simple L_Dirac L_Dirac.carrier).1
  refine ⟨hker_card, hZ_card, ?_⟩
  intro g₁ g₂ heq
  have hmem : g₁⁻¹ * g₂ ∈ repKer (spin4k2DiracHalfSpinPlus k) := by
    rw [mem_repKer_iff, (spin4k2DiracHalfSpinPlus k).ρ_mul]
    have h1 : (spin4k2DiracHalfSpinPlus k).ρ g₁⁻¹ * (spin4k2DiracHalfSpinPlus k).ρ g₁ = 1 := by
      rw [← (spin4k2DiracHalfSpinPlus k).ρ_mul, inv_mul_cancel, (spin4k2DiracHalfSpinPlus k).ρ_one]
    rwa [← heq]
  obtain ⟨m, hm⟩ := hfZ_surj ⟨g₁⁻¹ * g₂, hker_le hmem⟩
  have hm_eq : z0 ^ m.val = g₁⁻¹ * g₂ := congrArg Subtype.val hm
  have hρ1 : (spin4k2DiracHalfSpinPlus k).ρ (z0 ^ m.val) =
    (spin4k2DiracHalfSpinPlus k).ρ (z0 ^ (0 : Fin 4).val) := by
    rw [hm_eq, (mem_repKer_iff _ _).mp hmem]; simp [(spin4k2DiracHalfSpinPlus k).ρ_one]
  have hm0 : m = 0 := hinj_4 hρ1
  rw [hm0] at hm_eq
  exact inv_mul_eq_one.mp hm_eq.symm

/-- Concrete chiral Weyl spinor subgroup `spin4k2Subgroup k ≤ U(2^{2k})` (`Spin(4k+2)` acting
  directly
on its faithful `2^{2k}`-dimensional positive-chirality Weyl spinor `S_+`). -/
def spin4k2Subgroup (k : ℕ) : Subgroup (Matrix.unitaryGroup (Fin (2 ^ (2 * k))) ℂ) :=
  (repToUnitaryHom (spin4k2DiracHalfSpinPlus k)).range

/-- The concrete compact simple matrix Lie group `Spin4k2Group k ≤ U(2^{2k})` (`D_{2k+1}`, `k ≥ 2`).
-/
abbrev Spin4k2Group (k : ℕ) : Type := spin4k2Subgroup k

@[ext] lemma spin4k2_ext {k : ℕ} {g h : Spin4k2Group k}
    (heq : (g.1.1 : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ) = h.1.1) : g = h :=
  Subtype.ext (Subtype.ext heq)

instance (priority := 10000) instGroupSpin4k2Group (k : ℕ) : Group (Spin4k2Group k) :=
  Subgroup.toGroup (spin4k2Subgroup k)
instance (priority := 10000) instMonoidSpin4k2Group (k : ℕ) : Monoid (Spin4k2Group k) :=
  (instGroupSpin4k2Group k).toMonoid
instance (priority := 10000) instMulOneClassSpin4k2Group (k : ℕ) : MulOneClass (Spin4k2Group k) :=
  (instMonoidSpin4k2Group k).toMulOneClass

private lemma isCompact_spin4k2Subgroup (k : ℕ) :
    IsCompact (spin4k2Subgroup k : Set (Matrix.unitaryGroup (Fin (2 ^ (2 * k))) ℂ)) :=
  isCompact_range (continuous_repToUnitaryHom (spin4k2DiracHalfSpinPlus k))

private lemma isClosed_spin4k2Subgroup (k : ℕ) :
    IsClosed (spin4k2Subgroup k : Set (Matrix.unitaryGroup (Fin (2 ^ (2 * k))) ℂ)) :=
  (isCompact_spin4k2Subgroup k).isClosed

instance instCompactSpaceSpin4k2Group (k : ℕ) : CompactSpace (Spin4k2Group k) :=
  isCompact_iff_compactSpace.mp (isCompact_spin4k2Subgroup k)
instance instT2SpaceSpin4k2Group (k : ℕ) : T2Space (Spin4k2Group k) := inferInstance
instance instIsTopologicalGroupSpin4k2Group (k : ℕ) : IsTopologicalGroup (Spin4k2Group k) :=
  inferInstance
instance instSecondCountableSpin4k2Group (k : ℕ) : SecondCountableTopology (Spin4k2Group k) :=
  (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal :
    Topology.IsInducing fun g : Spin4k2Group k ↦ (g.1.1 : Matrix _ _ ℂ)).secondCountableTopology
instance instMeasurableSpaceSpin4k2Group (k : ℕ) : MeasurableSpace (Spin4k2Group k) :=
  borel (Spin4k2Group k)
instance instBorelSpaceSpin4k2Group (k : ℕ) : BorelSpace (Spin4k2Group k) := ⟨rfl⟩

private lemma continuous_symm_of_compact_t2 {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (e : X ≃ Y) (he : Continuous e) : Continuous e.symm := by
  rw [continuous_iff_isClosed]
  intro C hC
  have heq : e.symm ⁻¹' C = e '' C := by ext y; simp
  rw [heq]
  exact (hC.isCompact.image he).isClosed

/-- Topological group isomorphism `Spin4k2DiracGroup k ≃* Spin4k2Group k` (`k ≥ 2`). -/
def spin4k2DiracEquivWeyl (k : ℕ) (hk : 2 ≤ k) : Spin4k2DiracGroup k ≃* Spin4k2Group k :=
  let f := (repToUnitaryHom (spin4k2DiracHalfSpinPlus k)).rangeRestrict
  have hf_inj : Function.Injective f := fun _ _ hab ↦
    (spin4k2Dirac_center_and_weyl_injective k hk).2.2 (congrArg (fun x : Spin4k2Group k ↦
      x.1.1) hab)
  MulEquiv.ofBijective f ⟨hf_inj,
    (repToUnitaryHom (spin4k2DiracHalfSpinPlus k)).rangeRestrict_surjective⟩

private lemma continuous_spin4k2DiracEquivWeyl (k : ℕ) (hk : 2 ≤ k) :
    Continuous (spin4k2DiracEquivWeyl k hk) ∧ Continuous (spin4k2DiracEquivWeyl k hk).symm := by
  have hfwd : Continuous (spin4k2DiracEquivWeyl k hk) :=
    (continuous_repToUnitaryHom (spin4k2DiracHalfSpinPlus k)).subtype_mk _
  exact ⟨hfwd, continuous_symm_of_compact_t2 (spin4k2DiracEquivWeyl k hk).toEquiv hfwd⟩

/-- Canonical continuous surjective double cover `spin4k2ToSO k hk : Spin4k2Group k →* SONGroup (4 *
  k + 2)`. -/
def spin4k2ToSO (k : ℕ) (hk : 2 ≤ k) : Spin4k2Group k →* SONGroup (4 * k + 2) :=
  (cliffSpinToSO (spin4k2CliffordSystem k) Nat.one_le_two_pow).comp
    (spin4k2DiracEquivWeyl k hk).symm.toMonoidHom

lemma continuous_spin4k2ToSO (k : ℕ) (hk : 2 ≤ k) : Continuous (spin4k2ToSO k hk) :=
  (continuous_cliffSpinToSO (spin4k2CliffordSystem k) Nat.one_le_two_pow).comp
    (continuous_spin4k2DiracEquivWeyl k hk).2

lemma surjective_spin4k2ToSO (k : ℕ) (hk : 2 ≤ k) : Function.Surjective (spin4k2ToSO k hk) :=
  (cliffSpinToSO_surjective_and_center (spin4k2CliffordSystem k) (by
    omega) Nat.one_le_two_pow).1.comp
    (spin4k2DiracEquivWeyl k hk).symm.surjective

lemma spin4k2ToSO_ker_spec (k : ℕ) (hk : 2 ≤ k) :
    (spin4k2ToSO k hk).ker ≤ Subgroup.center (Spin4k2Group k) ∧
    Nat.card (spin4k2ToSO k hk).ker = 2 := by
  let S := spin4k2CliffordSystem k
  let e := spin4k2DiracEquivWeyl k hk
  obtain ⟨_, hcent⟩ := cliffSpinToSO_surjective_and_center S (by omega) Nat.one_le_two_pow
  refine ⟨?_, ?_⟩
  · intro q hq
    have hpre : e.symm q ∈ (cliffSpinToSO S Nat.one_le_two_pow).ker := hq
    have hZ0 : e.symm q ∈ Subgroup.center (Spin4k2DiracGroup k) := by
      rw [← hcent, Subgroup.mem_comap, MonoidHom.mem_ker.mp hpre]
      exact (Subgroup.center _).one_mem
    rw [Subgroup.mem_center_iff]
    intro r
    simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hZ0 (e.symm r))
  · let ek : (cliffSpinToSO S Nat.one_le_two_pow).ker ≃ (spin4k2ToSO k hk).ker :=
      { toFun := fun u ↦ ⟨e u.1, by
          change cliffSpinToSO S Nat.one_le_two_pow (e.symm (e u.1)) = 1
          rw [e.symm_apply_apply]; exact u.2⟩
        invFun := fun q ↦ ⟨e.symm q.1, q.2⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.1) }
    rw [← Nat.card_congr ek]
    exact (spin4k2Dirac_center_and_weyl_injective k hk).1

/-- For every `k ≥ 2`, `Spin4k2Group k ≤ U(2^{2k})` inhabits `IsCompactConnectedSimpleLieGroup` via
its single faithful irreducible chiral Weyl spinor `S_+`, with cyclic order-`4` center. -/
def spin4k2IsCompactConnectedSimpleLieGroup (k : ℕ) (hk : 2 ≤ k) :
    IsCompactConnectedSimpleLieGroup (Spin4k2Group k) := by
  let S := spin4k2CliffordSystem k
  have hd_pos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  have hirr := spin4k2DiracHalfSpin_isSubspaceIrreducible k
  have hZ := spin4k2Dirac_center_and_weyl_injective k hk
  let L_Dirac : IsCompactConnectedSimpleLieGroup (Spin4k2DiracGroup k) :=
    { connected := connectedSpace_cliffSpin S
      repDim := 2 ^ (2 * k)
      hrepDim := by
        have : 2 ^ 4 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      carrier :=
        { rep := spin4k2DiracHalfSpinPlus k
          two_le_dim := by
            have : 2 ^ 4 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          subspace_irred := hirr.1 }
      quotientDatum := (CompactSimpleGaugeFamily.spinDodd k hk).toCentralQuotientDatum
      hCenter_finite := by
        have : Finite (Subgroup.center (Spin4k2DiracGroup k)) := Nat.finite_of_card_ne_zero (by
          omega)
        exact Set.toFinite _
      hCenter_card := hZ.2.1
      hClosedNormal_dichotomy := (cliffSpin_normal_and_adjointSimple S (by omega) hd_pos).1
      hAdjointSimple := (cliffSpin_normal_and_adjointSimple S (by omega) hd_pos).2 }
  exact transportSimpleLieGroupOfMulEquiv L_Dirac (spin4k2DiracEquivWeyl k hk)
    (continuous_spin4k2DiracEquivWeyl k hk).1 (continuous_spin4k2DiracEquivWeyl k hk).2

/-- Concrete faithful `2^{2k}`-dimensional chiral Weyl gauge carrier on `Spin4k2Group k` (`k ≥ 2`).
-/
def spin4k2FaithfulGaugeCarrier (k : ℕ) (hk : 2 ≤ k) :
    FaithfulGaugeCarrier (Spin4k2Group k) (2 ^ (2 * k)) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (spin4k2IsCompactConnectedSimpleLieGroup k hk) (by
    intro g₁ g₂ hρ
    have hval : ∀ q : Spin4k2Group k,
        (spin4k2IsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ q = q.1.1 := fun q ↦ by
      change (spin4k2DiracHalfSpinPlus k).ρ ((spin4k2DiracEquivWeyl k hk).symm q) = q.1.1
      change (repToUnitaryHom (spin4k2DiracHalfSpinPlus k)
        ((spin4k2DiracEquivWeyl k hk).symm q)).1 = q.1.1
      have heq := (spin4k2DiracEquivWeyl k hk).apply_symm_apply q
      exact congrArg (fun x : Spin4k2Group k ↦ x.1.1) heq
    rw [hval g₁, hval g₂] at hρ
    exact spin4k2_ext hρ)

/-- Irreducible `2^{2k}`-dimensional chiral Weyl gauge carrier on `Spin4k2Group k` (`CS4`). -/
def spin4k2WeylCarrier (k : ℕ) (hk : 2 ≤ k) :
    CompactNonAbelianGaugeCarrier (Spin4k2Group k) (2 ^ (2 * k)) :=
  (spin4k2IsCompactConnectedSimpleLieGroup k hk).carrier

/-- Exact cyclic center order `|Z(Spin(4k + 2))| = 4` on `Spin4k2Group k` (`CS4`). -/
theorem spin4k2_center_card (k : ℕ) (hk : 2 ≤ k) :
    Nat.card (Subgroup.center (Spin4k2Group k)) = 4 :=
  (spin4k2IsCompactConnectedSimpleLieGroup k hk).hCenter_card


/-!
## Section 5: Compact Symplectic Groups `Sp(r)` & Projective Symplectic Quotients `PSp(r)` (`r ≥ 1`,
Series `C_r`)

Whereas `SU(N)` preserves a complex Hermitian inner product `uᴴ u = I` and `SO(N)` preserves a real
symmetric inner product `uᵀ u = I` (with `det u = 1`), the **compact symplectic group** `Sp(r) ≤
U(2r)`
(Cartan series `C_r`) consists of unitary `2r × 2r` complex matrices that also preserve the
canonical
antisymmetric bilinear pairing `J_r = [[0, I_r], [-I_r, 0]]` (`uᵀ J_r u = J_r`). Equivalently,
identifying `ℂ^{2r} ≅ ℍ^r` with `r`-tuples of quaternions, `Sp(r)` is the group of `r × r`
quaternionic
unitary transformations: at `r = 1`, unit quaternions form the `3`-sphere `Sp(1) ≃* SU(2)`.

In a quantum gauge theory with gauge group `Sp(r)`, fundamental matter multiplets carry `2r`
internal
color components paired into `r` symplectic doublets `(inl i, inr i)` (`i : Fin r`). The
antisymmetric
tensor `J_r` pairs two fundamental fields into a gauge singlet, while the central element `-I_{2r} ∈
Sp(r)`
negates every fundamental field (`|Z(Sp(r))| = 2`). Gauge bosons (gluons of `Sp(r)`) transform in
the
`r(2r + 1)`-dimensional adjoint representation, which is isomorphic over `ℂ` to the symmetric square
`Sym²(ℂ^{2r}) = {S ∈ M_{2r}(ℂ) | Sᵀ = S}` under `S ↦ u S uᵀ` (since `J_r X ∈ Sym²` for `X ∈ 𝔰𝔭(r)`).
Because `(-I_{2r}) S (-I_{2r})ᵀ = S`, the symmetric square annihilates `{±I_{2r}}` and descends
faithfully and irreducibly to the centerless **projective symplectic group** `PSp(r) = Sp(r) /
{±I_{2r}}`!

In this section we prove:
1. Global topological connectedness `ConnectedSpace (SpGroup r)` for every `r : ℕ` by inductive
   symplectic column alignment (`embedSU2InSpPair` + `embedSUNInSp` + `embedSpSucc`);
2. Exact tangent Lie algebra identity `lieTangent (spSubgroup r) = spLieAlgebra r` and Lie ideal
   simplicity `spLieAlgebra_ideal_dichotomy` (`r ≥ 1`), yielding
   `spIsCompactConnectedSimpleLieGroup`
   via `closedMatrixSubgroup_normal_dichotomy` and `closedMatrixSubgroup_adjoint_isSimpleGroup`;
3. Concrete construction of `PSpGroup r = SpGroup r ⧸ repKer (spSymRep r)` via the `r(2r +
   1)`-dimensional
   complex symmetric-matrix representation `spSymRep r`, proving `IsSubspaceIrreducible`, `|ker| =
   2`,
   `pspIsCompactConnectedSimpleLieGroup`, and `pspFaithfulGaugeCarrier`.
-/

/-- Continuous group embedding `SUNGroup r →* SpGroup r` sending `u ↦ diag(u, conj u)` in `sympEquiv
  r` blocks. -/
def embedSUNInSp (r : ℕ) : SUNGroup r →* SpGroup r where
  toFun u :=
    let M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
      Matrix.reindex (sympEquiv r) (sympEquiv r) (Matrix.fromBlocks u.1.1 0 0 (u.1.1.map conj))
    have huR : u.1.1 * u.1.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.1.2
    have huL : u.1.1ᴴ * u.1.1 = 1 := (Unitary.mem_iff.mp u.1.2).1
    have hconjH : (u.1.1.map conj)ᴴ = u.1.1ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hconj_uR : u.1.1.map conj * (u.1.1.map conj)ᴴ = 1 := by
      rw [hconjH]
      have hm : (u.1.1 * u.1.1ᴴ).map conj = (1 : Matrix (Fin r) (Fin r) ℂ).map conj :=
        congrArg (Matrix.map · conj) huR
      ext i j
      have hij := congrFun (congrFun hm i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.one_apply] using hij
    have hconj_uL : u.1.1ᵀ * u.1.1.map conj = 1 := by
      have hm : (u.1.1ᴴ * u.1.1).map conj = (1 : Matrix (Fin r) (Fin r) ℂ).map conj :=
        congrArg (Matrix.map · conj) huL
      ext i j
      have hij := congrFun (congrFun hm i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.one_apply] using hij
    have hMu : M * Mᴴ = 1 := by
      simp only [M, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.fromBlocks_conjTranspose, conjTranspose_zero, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        huR, hconj_uR, Matrix.fromBlocks_one]
      ext i j; simp [Matrix.one_apply]
    have hMsp : Mᵀ * sympJ r * M = sympJ r := by
      have hconjT : (u.1.1.map conj)ᵀ = u.1.1ᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      simp only [M, sympJ, Matrix.reindex_apply, Matrix.transpose_submatrix,
        Matrix.fromBlocks_transpose, Matrix.transpose_zero, hconjT,
        Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.mul_neg, neg_mul, add_zero, zero_add, hconj_uL, huL]
      ext i j
      simp only [Matrix.submatrix_apply]
      cases (sympEquiv r).symm i <;> cases (sympEquiv r).symm j <;> simp
    ⟨⟨M, Matrix.mem_unitaryGroup_iff.mpr hMu⟩, hMsp⟩
  map_one' := by
    apply sp_ext
    have h1 : (1 : Matrix (Fin r) (Fin r) ℂ).map conj = 1 := by ext i j; simp [Matrix.one_apply]
    change Matrix.reindex (sympEquiv r) (sympEquiv r)
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 ((1 : Matrix (Fin r) (Fin r) ℂ).map
        conj)) = 1
    rw [h1, Matrix.fromBlocks_one]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  map_mul' u v := by
    apply sp_ext
    have hm : (u.1.1 * v.1.1).map conj = u.1.1.map conj * v.1.1.map conj := by
      ext i j; simp [Matrix.mul_apply]
    change Matrix.reindex (sympEquiv r) (sympEquiv r)
      (Matrix.fromBlocks (u.1.1 * v.1.1) 0 0 ((u.1.1 * v.1.1).map conj)) =
      Matrix.reindex (sympEquiv r) (sympEquiv r) (Matrix.fromBlocks u.1.1 0 0 (u.1.1.map conj)) *
      Matrix.reindex (sympEquiv r) (sympEquiv r) (Matrix.fromBlocks v.1.1 0 0 (v.1.1.map conj))
    rw [hm]
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

private lemma continuous_embedSUNInSp (r : ℕ) : Continuous (embedSUNInSp r) := by
  have hind : Topology.IsInducing (fun g : SpGroup r ↦ (g.1.1 : Matrix (Fin (2 * r)) (Fin (2 *
    r)) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun u : SUNGroup r ↦
    Matrix.fromBlocks u.1.1 0 0 (u.1.1.map conj) ((sympEquiv r).symm i) ((sympEquiv r).symm j))
  have hcu : Continuous (fun u : SUNGroup r ↦ (u.1.1 : Matrix (Fin r) (Fin r) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  cases (sympEquiv r).symm i <;> cases (sympEquiv r).symm j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.map_apply]
  · exact (continuous_apply _).comp ((continuous_apply _).comp hcu)
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_conj.comp ((continuous_apply _).comp ((continuous_apply _).comp hcu))

private lemma continuous_embedSU2InSpPair (r : ℕ) (i : Fin r) :
    Continuous (embedSU2InSpPair r i) := by
  have hind : Topology.IsInducing (fun g : SpGroup r ↦ (g.1.1 : Matrix (Fin (2 * r)) (Fin (2 *
    r)) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  change Continuous (fun u : SU2Group ↦
    embedMat2x2 (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inr i)) _ u.1.1 p q)
  have hcu : Continuous (fun u : SU2Group ↦ (u.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  simp only [embedMat2x2_apply]
  split_ifs
  · exact (continuous_apply 0).comp ((continuous_apply 0).comp hcu)
  · exact (continuous_apply 1).comp ((continuous_apply 0).comp hcu)
  · exact continuous_const
  · exact (continuous_apply 0).comp ((continuous_apply 1).comp hcu)
  · exact (continuous_apply 1).comp ((continuous_apply 1).comp hcu)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- Splitting equivalence `Fin 2 ⊕ Fin (2 * r) ≃ Fin (2 * (r + 1))` isolating the `0`-th symplectic
doublet `(inl 0, inr 0)` in the left summand and the remaining `r` doublets in the right summand. -/
def spSuccSplit (r : ℕ) : Fin 2 ⊕ Fin (2 * r) ≃ Fin (2 * (r + 1)) where
  toFun
    | Sum.inl 0 => sympEquiv (r + 1) (Sum.inl 0)
    | Sum.inl ⟨1, _⟩ => sympEquiv (r + 1) (Sum.inr 0)
    | Sum.inr x =>
        match (sympEquiv r).symm x with
        | Sum.inl k => sympEquiv (r + 1) (Sum.inl k.succ)
        | Sum.inr k => sympEquiv (r + 1) (Sum.inr k.succ)
  invFun y :=
    match (sympEquiv (r + 1)).symm y with
    | Sum.inl j => if hj : j = 0 then Sum.inl 0 else Sum.inr (sympEquiv r (Sum.inl (j.pred hj)))
    | Sum.inr j => if hj : j = 0 then Sum.inl 1 else Sum.inr (sympEquiv r (Sum.inr (j.pred hj)))
  left_inv s := by
    cases s with
    | inl b => fin_cases b <;> simp [Equiv.symm_apply_apply]
    | inr x =>
        dsimp only
        cases hx : (sympEquiv r).symm x with
        | inl k =>
            dsimp only
            simp only [Equiv.symm_apply_apply, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
            exact congrArg Sum.inr ((sympEquiv r).symm.injective (by
              rw [Equiv.symm_apply_apply, hx]))
        | inr k =>
            dsimp only
            simp only [Equiv.symm_apply_apply, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
            exact congrArg Sum.inr ((sympEquiv r).symm.injective (by
              rw [Equiv.symm_apply_apply, hx]))
  right_inv y := by
    dsimp only
    cases hy : (sympEquiv (r + 1)).symm y with
    | inl j =>
        dsimp only
        by_cases hj : j = 0
        · subst hj
          have h1 : (if hj : (0 : Fin (r + 1)) = 0 then Sum.inl (0 : Fin 2)
              else Sum.inr (sympEquiv r (Sum.inl ((0 : Fin (r + 1)).pred hj)))) = Sum.inl ⟨0, by
                decide⟩ := rfl
          rw [h1]; dsimp only
          exact (sympEquiv (r + 1)).symm.injective (by rw [Equiv.symm_apply_apply, hy])
        · simp only [hj, ↓reduceDIte]
          simp only [Equiv.symm_apply_apply, Fin.succ_pred]
          exact (sympEquiv (r + 1)).symm.injective (by rw [Equiv.symm_apply_apply, hy])
    | inr j =>
        dsimp only
        by_cases hj : j = 0
        · subst hj
          have h1 : (if hj : (0 : Fin (r + 1)) = 0 then Sum.inl (1 : Fin 2)
              else Sum.inr (sympEquiv r (Sum.inr ((0 : Fin (r + 1)).pred hj)))) = Sum.inl ⟨1, by
                decide⟩ := rfl
          rw [h1]; dsimp only
          exact (sympEquiv (r + 1)).symm.injective (by rw [Equiv.symm_apply_apply, hy])
        · simp only [hj, ↓reduceDIte]
          simp only [Equiv.symm_apply_apply, Fin.succ_pred]
          exact (sympEquiv (r + 1)).symm.injective (by rw [Equiv.symm_apply_apply, hy])

private lemma sympJ_succ_eq_reindex (r : ℕ) :
    sympJ (r + 1) = Matrix.reindex (spSuccSplit r) (spSuccSplit r)
      (Matrix.fromBlocks (sympJ 1) 0 0 (sympJ r)) := by
  have hJ1 : sympJ 1 = !![(0 : ℂ), 1; -1, 0] := by
    have h0 : (sympEquiv 1).symm 0 = Sum.inl 0 :=
      (sympEquiv 1).injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext rfl)
    have h1 : (sympEquiv 1).symm 1 = Sum.inr 0 :=
      (sympEquiv 1).injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext rfl)
    ext a b; fin_cases a <;> fin_cases b <;> simp [sympJ, Fin.zero_eta, Fin.mk_one, h0, h1]
  apply (Matrix.reindex (spSuccSplit r).symm (spSuccSplit r).symm).injective
  ext s t
  simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
    Matrix.submatrix_id_id]
  change sympJ (r + 1) (spSuccSplit r s) (spSuccSplit r t) =
    Matrix.fromBlocks (sympJ 1) 0 0 (sympJ r) s t
  cases s with
  | inl a =>
      cases t with
      | inl b =>
          rw [hJ1]
          fin_cases a <;> fin_cases b <;> simp [spSuccSplit, sympJ, Equiv.symm_apply_apply]
      | inr y =>
          dsimp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          fin_cases a <;>
          · dsimp [spSuccSplit]
            cases hy : (sympEquiv r).symm y <;>
              simp [sympJ, Equiv.symm_apply_apply, (Fin.succ_ne_zero _).symm]
  | inr x =>
      cases t with
      | inl b =>
          dsimp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          fin_cases b <;>
          · dsimp [spSuccSplit]
            cases hx : (sympEquiv r).symm x <;>
              simp [sympJ, Equiv.symm_apply_apply, Fin.succ_ne_zero]
      | inr y =>
          dsimp only [Matrix.fromBlocks_apply₂₂, spSuccSplit]
          cases hx : (sympEquiv r).symm x <;> cases hy : (sympEquiv r).symm y <;>
            simp [sympJ, hx, hy, Equiv.symm_apply_apply, Matrix.one_apply, Fin.succ_inj]

/-- Block-successor group homomorphism `embedSpSucc r : SpGroup r →* SpGroup (r + 1)` acting as `1`
on the `0`-th symplectic doublet and as `h` on the remaining `r` doublets. -/
def embedSpSucc (r : ℕ) : SpGroup r →* SpGroup (r + 1) where
  toFun h :=
    let M := Matrix.reindex (spSuccSplit r) (spSuccSplit r)
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 h.1.1)
    have hMu : M * Mᴴ = 1 := by
      have hh : h.1.1 * h.1.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h.1.2
      simp only [M, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
        Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
        hh, Matrix.fromBlocks_one]
      ext i j; simp [Matrix.one_apply]
    have hMsp : Mᵀ * sympJ (r + 1) * M = sympJ (r + 1) := by
      rw [sympJ_succ_eq_reindex r]
      simp only [M, Matrix.reindex_apply, Matrix.transpose_submatrix,
        Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      have hhsp : h.1.1ᵀ * sympJ r * h.1.1 = sympJ r := h.2
      simp [hhsp]
    ⟨⟨M, Matrix.mem_unitaryGroup_iff.mpr hMu⟩, hMsp⟩
  map_one' := by
    apply sp_ext
    change Matrix.reindex (spSuccSplit r) (spSuccSplit r)
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (1 : Matrix (Fin (2 * r)) (Fin (2 *
        r)) ℂ)) = 1
    rw [Matrix.fromBlocks_one]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  map_mul' a b := by
    apply sp_ext
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

private lemma continuous_embedSpSucc (r : ℕ) : Continuous (embedSpSucc r) := by
  have hind : Topology.IsInducing (fun g : SpGroup (r + 1) ↦ (g.1.1 : Matrix (Fin (2 * (r +
    1))) (Fin (2 * (r + 1))) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun h : SpGroup r ↦
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 h.1.1
      ((spSuccSplit r).symm i) ((spSuccSplit r).symm j))
  have hch : Continuous (fun h : SpGroup r ↦ (h.1.1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  cases (spSuccSplit r).symm i <;> cases (spSuccSplit r).symm j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply]
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply _).comp ((continuous_apply _).comp hch)

private lemma connectedSpace_of_subsingleton {X : Type*} [TopologicalSpace X]
    [Nonempty X] [Subsingleton X] : ConnectedSpace X :=
  { isPreconnected_univ := Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
    toNonempty := inferInstance }

private lemma exists_su2_row1_annihilate (x y : ℂ) :
    ∃ u : SU2Group, u.1.1 1 0 * x + u.1.1 1 1 * y = 0 := by
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨1, by simp [hxy.1, hxy.2]⟩
  · have hpos : 0 < Complex.normSq x + Complex.normSq y := by
      by_contra hle
      have hnx := Complex.normSq_nonneg x
      have hny := Complex.normSq_nonneg y
      have h0 : Complex.normSq x + Complex.normSq y = 0 :=
        le_antisymm (not_lt.mp hle) (add_nonneg hnx hny)
      exact hxy ⟨Complex.normSq_eq_zero.mp (by linarith),
                 Complex.normSq_eq_zero.mp (by linarith)⟩
    have hs2 : Real.sqrt (Complex.normSq x + Complex.normSq y) *
        Real.sqrt (Complex.normSq x + Complex.normSq y) = Complex.normSq x + Complex.normSq y :=
      Real.mul_self_sqrt hpos.le
    set sc : ℂ := (Real.sqrt (Complex.normSq x + Complex.normSq y) : ℂ)
    have hns : Complex.normSq (star x / sc) + Complex.normSq (-y / sc) = 1 := by
      rw [map_div₀, map_div₀, Complex.star_def, Complex.normSq_conj, Complex.normSq_neg, ← add_div]
      have hsc : Complex.normSq sc = Complex.normSq x + Complex.normSq y := by
        dsimp [sc]; rw [Complex.normSq_ofReal, hs2]
      rw [hsc, div_self hpos.ne']
    refine ⟨su2OfPair (star x / sc) (-y / sc) hns, ?_⟩
    have h10 : (su2OfPair (star x / sc) (-y / sc) hns).1.1 1 0 = -y / sc := by
      rw [su2OfPair_val]; rfl
    have h11 : (su2OfPair (star x / sc) (-y / sc) hns).1.1 1 1 = star (star x / sc) := by
      rw [su2OfPair_val]; rfl
    rw [h10, h11]
    have hstar_sc : star sc = sc := by
      rw [Complex.star_def]
      exact Complex.conj_ofReal _
    rw [star_div₀, star_star, hstar_sc]
    ring

/-- Global topological connectedness `ConnectedSpace (SpGroup r)` for every `r : ℕ`. -/
theorem connectedSpace_spGroup (r : ℕ) : ConnectedSpace (SpGroup r) := by
  induction r with
  | zero =>
      have : Subsingleton (SpGroup 0) :=
        ⟨fun a b ↦ sp_ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩
      have : Nonempty (SpGroup 0) := ⟨1⟩
      exact connectedSpace_of_subsingleton
  | succ r ih =>
      let C1 : Subgroup (SpGroup (r + 1)) :=
        { carrier := connectedComponent (1 : SpGroup (r + 1))
          one_mem' := mem_connectedComponent
          mul_mem' := fun {a b} ha hb ↦ by
            have hmul : IsPreconnected ((fun x : SpGroup (r + 1) ↦ a *
              x) '' connectedComponent 1) :=
              isPreconnected_connectedComponent.image _ (continuous_const.mul
                continuous_id).continuousOn
            have hsub := hmul.subset_connectedComponent ⟨1, mem_connectedComponent, mul_one a⟩
            have hab : a * b ∈ connectedComponent a := hsub ⟨b, hb, rfl⟩
            rwa [← connectedComponent_eq ha] at hab
          inv_mem' := fun {a} ha ↦ by
            have hinv : IsPreconnected ((fun x : SpGroup (r + 1) ↦ x⁻¹) '' connectedComponent 1) :=
              isPreconnected_connectedComponent.image _ continuous_inv.continuousOn
            exact hinv.subset_connectedComponent ⟨1, mem_connectedComponent, inv_one⟩ ⟨a, ha, rfl⟩ }
      have hpair_mem : ∀ (j : Fin (r + 1)) (u : SU2Group), embedSU2InSpPair (r + 1) j u ∈ C1 :=
        fun j u ↦ by
        have : ConnectedSpace SU2Group := su2IsCompactConnectedSimpleLieGroup.connected
        have hconn : IsPreconnected (Set.range (embedSU2InSpPair (r + 1) j)) :=
          (isConnected_range (continuous_embedSU2InSpPair (r + 1) j)).isPreconnected
        have h1 : (1 : SpGroup (r + 1)) ∈ Set.range (embedSU2InSpPair (r + 1) j) :=
          ⟨1, sp_ext (by simp [embedSU2InSpPair, embedMat2x2_one])⟩
        exact hconn.subset_connectedComponent h1 ⟨u, rfl⟩
      have hsun_conn : ConnectedSpace (SUNGroup (r + 1)) := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
        · have : Subsingleton (SUNGroup 1) := ⟨fun a b ↦ (sun1_eq_one a).trans (sun1_eq_one b).symm⟩
          have : Nonempty (SUNGroup 1) := ⟨1⟩
          exact connectedSpace_of_subsingleton
        · exact (sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega)).connected
      have hsun_mem : ∀ u : SUNGroup (r + 1), embedSUNInSp (r + 1) u ∈ C1 := fun u ↦ by
        have : ConnectedSpace (SUNGroup (r + 1)) := hsun_conn
        have hconn : IsPreconnected (Set.range (embedSUNInSp (r + 1))) :=
          (isConnected_range (continuous_embedSUNInSp (r + 1))).isPreconnected
        exact hconn.subset_connectedComponent ⟨1, map_one _⟩ ⟨u, rfl⟩
      have hsucc_mem : ∀ h : SpGroup r, embedSpSucc r h ∈ C1 := fun h ↦ by
        have : ConnectedSpace (SpGroup r) := ih
        have hconn : IsPreconnected (Set.range (embedSpSucc r)) :=
          (isConnected_range (continuous_embedSpSucc r)).isPreconnected
        exact hconn.subset_connectedComponent ⟨1, map_one _⟩ ⟨h, rfl⟩
      -- Show every `g : SpGroup (r + 1)` lies in `C1`!
      suffices hall : ∀ g : SpGroup (r + 1), g ∈ C1 by
        refine connectedSpace_iff_connectedComponent.mpr ⟨1, Set.eq_univ_iff_forall.mpr hall⟩
      intro g
      have hsp_mul : ∀ x y : SpGroup (r + 1), (x * y).1.1 = x.1.1 * y.1.1 := fun _ _ ↦ rfl
      let a₀ : Fin (2 * (r + 1)) := sympEquiv (r + 1) (Sum.inl 0)
      let b₀ : Fin (2 * (r + 1)) := sympEquiv (r + 1) (Sum.inr 0)
      -- Step 1: Zero out `inr j` for all `j : Fin (r + 1)` on `v = g.1.1 *ᵥ Pi.single a₀ 1`.
      have hzero_inr : ∀ m : ℕ, m ≤ r + 1 →
          ∃ p : SpGroup (r + 1), p ∈ C1 ∧
            ∀ j : Fin (r + 1), j.val < m →
              ((p * g).1.1 *ᵥ Pi.single a₀ (1 : ℂ)) (sympEquiv (r + 1) (Sum.inr j)) = 0 := by
        intro m; induction m with
        | zero => intro _; exact ⟨1, C1.one_mem, fun j hj ↦ by omega⟩
        | succ m ihm =>
            intro hm
            obtain ⟨p₀, hp₀C, hp₀⟩ := ihm (by omega)
            let j₀ : Fin (r + 1) := ⟨m, by omega⟩
            let w : Fin (2 * (r + 1)) → ℂ := (p₀ * g).1.1 *ᵥ Pi.single a₀ 1
            obtain ⟨u, hu⟩ := exists_su2_row1_annihilate
              (w (sympEquiv (r + 1) (Sum.inl j₀)))
              (w (sympEquiv (r + 1) (Sum.inr j₀)))
            let q := embedSU2InSpPair (r + 1) j₀ u
            refine ⟨q * p₀, C1.mul_mem (hpair_mem j₀ u) hp₀C, fun j hj ↦ ?_⟩
            have hmulv : ((q * p₀) * g).1.1 *ᵥ Pi.single a₀ 1 = q.1.1 *ᵥ w := by
              rw [hsp_mul (q * p₀) g, hsp_mul q p₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
                ← hsp_mul p₀ g]
            rw [hmulv, embedSU2InSpPair_mulVec_apply]
            have hne_inl : sympEquiv (r + 1) (Sum.inr j) ≠ sympEquiv (r + 1) (Sum.inl j₀) :=
              (sympEquiv (r + 1)).injective.ne Sum.inr_ne_inl
            rw [ite_eq_right hne_inl]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · have hne_inr : sympEquiv (r + 1) (Sum.inr j) ≠ sympEquiv (r + 1) (Sum.inr j₀) :=
                (sympEquiv (r + 1)).injective.ne (fun h ↦ by
                  have := congrArg Fin.val (Sum.inr.inj h); dsimp [j₀] at this; omega)
              rw [ite_eq_right hne_inr]; exact hp₀ j hlt
            · have hj_eq : j = j₀ := Fin.ext heq
              subst hj_eq; rw [ite_eq_left rfl]; exact hu
      obtain ⟨p₁, hp₁C, hp₁_inr⟩ := hzero_inr (r + 1) le_rfl
      -- Step 2: Zero out `inl 1 .. inl r` via `embedSUNInSp (r + 1)`.
      let w₁ : Fin (2 * (r + 1)) → ℂ := (p₁ * g).1.1 *ᵥ Pi.single a₀ 1
      let v_inl : Fin (r + 1) → ℂ := fun j ↦ w₁ (sympEquiv (r + 1) (Sum.inl j))
      obtain ⟨P_su, _, z, hP_su⟩ := exists_sun_mulVec_eq_single_zero v_inl
      let p₂ : SpGroup (r + 1) := embedSUNInSp (r + 1) P_su * p₁
      have hp₂C : p₂ ∈ C1 := C1.mul_mem (hsun_mem P_su) hp₁C
      let w₂ : Fin (2 * (r + 1)) → ℂ := (p₂ * g).1.1 *ᵥ Pi.single a₀ 1
      have hw₂_eq : w₂ = z • Pi.single a₀ 1 := by
        have hmul2 : w₂ = (embedSUNInSp (r + 1) P_su).1.1 *ᵥ w₁ := by
          dsimp only [w₂, p₂, w₁]
          rw [hsp_mul, hsp_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← hsp_mul p₁ g]
        ext x
        rw [hmul2]
        have hentry : ∀ y k, (embedSUNInSp (r + 1) P_su).1.1 y k =
            Matrix.fromBlocks P_su.1.1 0 0 (P_su.1.1.map conj)
              ((sympEquiv (r + 1)).symm y) ((sympEquiv (r + 1)).symm k) := fun _ _ ↦ rfl
        simp_rw [Matrix.mulVec, dotProduct, hentry]
        rw [← (sympEquiv (r + 1)).sum_comp, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply]
        have hinr0 : ∀ j : Fin (r + 1), w₁ (sympEquiv (r + 1) (Sum.inr j)) = 0 :=
          fun j ↦ hp₁_inr j j.isLt
        cases hx : (sympEquiv (r + 1)).symm x with
        | inl j =>
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, add_zero]
            have hval := congrFun hP_su j
            simp only [Matrix.mulVec, dotProduct, v_inl] at hval
            rw [hval]
            by_cases hj0 : j = 0
            · subst hj0
              have hxa : x = a₀ :=
                (sympEquiv (r + 1)).symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
              subst hxa; simp
            · have hxa : x ≠ a₀ := fun heq ↦ hj0 (Sum.inl.inj (hx.symm.trans
                (by rw [heq]; exact Equiv.symm_apply_apply (sympEquiv (r + 1)) (Sum.inl 0))))
              simp [hj0, hxa]
        | inr j =>
            have hxa : x ≠ a₀ := fun heq ↦ Sum.inr_ne_inl (hx.symm.trans
              (by rw [heq]; exact Equiv.symm_apply_apply (sympEquiv (r + 1)) (Sum.inl 0)))
            simp [hinr0, hxa]
      -- Step 3: Normalize phase `z` (`Complex.normSq z = 1`) via `embedSU2InSpPair (r + 1) 0`.
      have hz_norm : Complex.normSq z = 1 := by
        have hu : ((p₂ * g).1.1)ᴴ * (p₂ * g).1.1 = 1 := (Unitary.mem_iff.mp (p₂ * g).1.2).1
        have hnorm : ∑ x : Fin (2 * (r + 1)), Complex.normSq (w₂ x) = 1 := by
          have h00 := congrArg Complex.re (congrFun (congrFun hu a₀) a₀)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
            Complex.re_sum, Complex.one_re] at h00
          have hc : ∀ c : ℂ, (star c * c).re = Complex.normSq c := fun c ↦ by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          simp_rw [hc] at h00
          have hw_col : ∀ x, w₂ x = (p₂ * g).1.1 x a₀ := fun x ↦ by
            dsimp [w₂]; rw [Matrix.mulVec_single_one]; rfl
          simp_rw [hw_col]; exact h00
        rw [hw₂_eq] at hnorm
        rw [Finset.sum_eq_single a₀] at hnorm
        · simpa using hnorm
        · intro x _ hxa; simp [hxa]
        · intro hm; exact absurd (Finset.mem_univ a₀) hm
      let u_ph : SU2Group := su2OfPair (star z) 0 (by simpa [Complex.normSq_conj] using hz_norm)
      let p₃ : SpGroup (r + 1) := embedSU2InSpPair (r + 1) 0 u_ph * p₂
      have hp₃C : p₃ ∈ C1 := C1.mul_mem (hpair_mem 0 u_ph) hp₂C
      let h : SpGroup (r + 1) := p₃ * g
      have hh_col_a : h.1.1 *ᵥ Pi.single a₀ 1 = Pi.single a₀ 1 := by
        have hm : h.1.1 *ᵥ Pi.single a₀ 1 = (embedSU2InSpPair (r + 1) 0 u_ph).1.1 *ᵥ w₂ := by
          dsimp only [h, p₃, w₂]
          rw [hsp_mul, hsp_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← hsp_mul p₂ g]
        rw [hm, hw₂_eq]
        ext x
        rw [embedSU2InSpPair_mulVec_apply,
          show sympEquiv (r + 1) (Sum.inl 0) = a₀ from rfl,
          show sympEquiv (r + 1) (Sum.inr 0) = b₀ from rfl]
        have hab0 : a₀ ≠ b₀ := (sympEquiv (r + 1)).injective.ne Sum.inl_ne_inr
        have hzz : conj z * z = 1 := by
          rw [mul_comm, Complex.mul_conj]; exact_mod_cast hz_norm
        by_cases hxa : x = a₀
        · subst x
          simp [hab0.symm, u_ph, su2OfPair, hzz]
        · by_cases hxb : x = b₀
          · subst x; simp [hxa, u_ph, su2OfPair]
          · simp [hxa, hxb]
      -- Step 4: Symplectic equation + `h *ᵥ e_{a₀} = e_{a₀}` forces `h *ᵥ e_{b₀} = e_{b₀}` and `h =
      -- embedSpSucc r h_sub`!
      have hh_col_b : h.1.1 *ᵥ Pi.single b₀ 1 = Pi.single b₀ 1 := by
        have hU : h.1.1 * h.1.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h.1.2
        have hU2 : h.1.1ᴴ * h.1.1 = 1 := (Unitary.mem_iff.mp h.1.2).1
        have hsp : h.1.1ᵀ * sympJ (r + 1) * h.1.1 = sympJ (r + 1) := h.2
        -- Conjugate transpose / complex conjugate of `hᵀ J h = J`: `J h = (hᵀ)⁻¹ J = (h.map conj)
        -- J`!
        have hconj_L : h.1.1.map conj * h.1.1ᵀ = 1 := by
          have hm := congrArg (Matrix.map · conj) hU
          ext i j; have hij := congrFun (congrFun hm i) j
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
            Matrix.one_apply] using hij
        have hJh : sympJ (r + 1) * h.1.1 = h.1.1.map conj * sympJ (r + 1) := by
          calc sympJ (r + 1) * h.1.1
              = (h.1.1.map conj * h.1.1ᵀ) * sympJ (r + 1) * h.1.1 := by rw [hconj_L, Matrix.one_mul]
            _ = h.1.1.map conj * (h.1.1ᵀ * sympJ (r + 1) * h.1.1) := by simp only [Matrix.mul_assoc]
            _ = h.1.1.map conj * sympJ (r + 1) := by rw [hsp]
        -- Take complex conjugate of `J * h = h.map conj * J` (since `J` is real!): `J * h.map conj
        -- = h * J`!
        have hJ_real : (sympJ (r + 1)).map conj = sympJ (r + 1) := by
          ext i j; simp only [sympJ, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
          cases (sympEquiv (r + 1)).symm i <;> cases (sympEquiv (r + 1)).symm j <;>
            simp [Matrix.one_apply]
        have hhJ : h.1.1 * sympJ (r + 1) = sympJ (r + 1) * h.1.1.map conj := by
          have hm := congrArg (Matrix.map · conj) hJh
          have hmul_c : ∀ A B : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℂ,
              (A * B).map conj = A.map conj * B.map conj := fun A B ↦ by
                ext i j; simp [Matrix.mul_apply]
          have hcc : (h.1.1.map conj).map conj = h.1.1 := by ext i j; simp
          rw [hmul_c, hmul_c, hJ_real, hcc] at hm
          exact hm.symm
        have hJe_a : sympJ (r + 1) *ᵥ Pi.single a₀ (1 : ℂ) = -Pi.single b₀ (1 : ℂ) := by
          ext x
          rw [Matrix.mulVec_single_one]
          change sympJ (r + 1) x a₀ = _
          simp only [sympJ, a₀, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          cases hx : (sympEquiv (r + 1)).symm x with
          | inl j =>
              have hxb : x ≠ b₀ := fun heq ↦ Sum.inl_ne_inr (hx.symm.trans
                (by rw [heq]; exact Equiv.symm_apply_apply (sympEquiv (r + 1)) (Sum.inr 0)))
              simp [hxb]
          | inr j =>
              by_cases hj0 : j = 0
              · subst hj0
                have hxb : x = b₀ :=
                  (sympEquiv (r + 1)).symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
                subst hxb; simp
              · have hxb : x ≠ b₀ := fun heq ↦ hj0 (Sum.inr.inj (hx.symm.trans
                  (by rw [heq]; exact Equiv.symm_apply_apply (sympEquiv (r + 1)) (Sum.inr 0))))
                simp [hj0, hxb]
        have hconj_col_a : h.1.1.map conj *ᵥ Pi.single a₀ (1 : ℂ) = Pi.single a₀ (1 : ℂ) := by
          ext x
          have hx := congrFun hh_col_a x
          rw [Matrix.mulVec_single_one] at hx ⊢
          change conj (h.1.1 x a₀) = _
          change h.1.1 x a₀ = _ at hx
          rw [hx]; by_cases hxa : x = a₀ <;> simp [hxa]
        have happ := congrArg (fun M ↦ M *ᵥ Pi.single a₀ (1 : ℂ)) hhJ
        simp only [← Matrix.mulVec_mulVec, hJe_a, hconj_col_a, Matrix.mulVec_neg] at happ
        exact neg_inj.mp happ
      -- Extract `h_sub : SpGroup r` with `h = embedSpSucc r h_sub`!
      let M_blk := Matrix.reindex (spSuccSplit r).symm (spSuccSplit r).symm h.1.1
      have hcol_inl : ∀ (c : Fin 2) (s : Fin 2 ⊕ Fin (2 * r)),
          M_blk s (Sum.inl c) = if s = Sum.inl c then 1 else 0 := fun c s ↦ by
        fin_cases c
        · have hx := congrFun hh_col_a (spSuccSplit r s)
          rw [Matrix.mulVec_single_one] at hx
          change h.1.1 (spSuccSplit r s) (spSuccSplit r (Sum.inl 0)) =
            (Pi.single (M := fun _ : Fin (2 * (r + 1)) ↦ ℂ) (spSuccSplit r (Sum.inl 0)) 1)
              (spSuccSplit r s) at hx
          simpa [M_blk, Matrix.reindex_apply, Pi.single_apply,
            (spSuccSplit r).apply_eq_iff_eq] using hx
        · have hx := congrFun hh_col_b (spSuccSplit r s)
          rw [Matrix.mulVec_single_one] at hx
          change h.1.1 (spSuccSplit r s) (spSuccSplit r (Sum.inl 1)) =
            (Pi.single (M := fun _ : Fin (2 * (r + 1)) ↦ ℂ) (spSuccSplit r (Sum.inl 1)) 1)
              (spSuccSplit r s) at hx
          simpa [M_blk, Matrix.reindex_apply, Pi.single_apply,
            (spSuccSplit r).apply_eq_iff_eq] using hx
      have hM_unit : M_blk * M_blkᴴ = 1 := by
        have hU : h.1.1 * h.1.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h.1.2
        simp only [M_blk, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, hU]
        ext s t; simp [Matrix.one_apply]
      have hrow_inl : ∀ (c : Fin 2) (y : Fin (2 * r)), M_blk (Sum.inl c) (Sum.inr y) = 0 :=
        fun c y ↦ by
        have hdiag := congrArg Complex.re (congrFun (congrFun hM_unit (Sum.inl c)) (Sum.inl c))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
          Matrix.one_apply_eq, Complex.add_re, Complex.re_sum, Complex.one_re] at hdiag
        have hc_re : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z ↦ by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        simp_rw [hc_re] at hdiag
        have hlhs : ∑ d : Fin 2, Complex.normSq (M_blk (Sum.inl c) (Sum.inl d)) = 1 := by
          rw [Finset.sum_eq_single c]
          · rw [hcol_inl c (Sum.inl c)]; simp
          · intro d _ hdc; rw [hcol_inl d (Sum.inl c)]; simp [Ne.symm hdc]
          · intro hm; exact absurd (Finset.mem_univ c) hm
        rw [hlhs] at hdiag
        have hsum0 : ∑ z : Fin (2 * r), Complex.normSq (M_blk (Sum.inl c) (Sum.inr z)) = 0 := by
          linarith
        have hsingle := Finset.single_le_sum (f := fun z : Fin (2 * r) ↦
          Complex.normSq (M_blk (Sum.inl c) (Sum.inr z)))
          (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ y)
        exact Complex.normSq_eq_zero.mp (le_antisymm (hsingle.trans_eq hsum0) (Complex.normSq_nonneg
          _))
      let H_sub : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
        Matrix.of fun x y ↦ M_blk (Sum.inr x) (Sum.inr y)
      have hM_blocks : M_blk = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 H_sub := by
        ext s t
        cases s with
        | inl c =>
            cases t with
            | inl d => rw [hcol_inl d (Sum.inl c)]; simp [Matrix.one_apply]
            | inr y => rw [hrow_inl c y]; rfl
        | inr x =>
            cases t with
            | inl d => rw [hcol_inl d (Sum.inr x)]; simp
            | inr y => rfl
      have hH_unit : H_sub * H_subᴴ = 1 := by
        rw [hM_blocks] at hM_unit
        ext x y
        have hij := congrFun (congrFun hM_unit (Sum.inr x)) (Sum.inr y)
        simpa [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.one_apply] using hij
      have hH_sp : H_subᵀ * sympJ r * H_sub = sympJ r := by
        have hsp : h.1.1ᵀ * sympJ (r + 1) * h.1.1 = sympJ (r + 1) := h.2
        have hh_re : h.1.1 = Matrix.reindex (spSuccSplit r) (spSuccSplit r)
            (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 H_sub) := by
          rw [← hM_blocks]; simp [M_blk]
        rw [hh_re, sympJ_succ_eq_reindex r] at hsp
        ext x y
        have hij := congrFun (congrFun hsp (spSuccSplit r (Sum.inr x))) (spSuccSplit r (Sum.inr y))
        simpa [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] using hij
      let h_sub : SpGroup r := ⟨⟨H_sub, Matrix.mem_unitaryGroup_iff.mpr hH_unit⟩, hH_sp⟩
      have hh_eq : h = embedSpSucc r h_sub := by
        apply sp_ext
        change h.1.1 = Matrix.reindex (spSuccSplit r) (spSuccSplit r) (Matrix.fromBlocks 1 0 0
          H_sub)
        rw [← hM_blocks]; simp [M_blk]
      have hhC : h ∈ C1 := hh_eq ▸ hsucc_mem h_sub
      have hg_eq : g = p₃⁻¹ * h := by dsimp [h]; group
      rw [hg_eq]
      exact C1.mul_mem (C1.inv_mem hp₃C) hhC

/-- Exact equality `lieTangent (spSubgroup r) (isClosed_spSubgroup r) = spLieAlgebra r`. -/
private lemma lieTangent_spSubgroup_eq (r : ℕ) :
    lieTangent (spSubgroup r) (isClosed_spSubgroup r) = spLieAlgebra r := by
  ext X
  constructor
  · rintro ⟨hX, hexp⟩
    exact spLieAlgebra_maximal X hX fun t ↦ ⟨⟨expUnitary (t • X) (skew_real_smul t hX), hexp t⟩,
      rfl⟩
  · intro hX
    refine ⟨hX.1, fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := exp_mem_spSubgroup hX t
    have heq : expUnitary (t • X) (skew_real_smul t hX.1) = g.1 := Subtype.ext hg.symm
    exact heq ▸ g.2

/-- Elementary generators of `spLieAlgebra r` in `sympEquiv r` block coordinates:
- `spGenH r j`: Cartan `+i` at `(inl j, inl j)`, `-i` at `(inr j, inr j)`;
- `spGenX r j`, `spGenY r j`: pair `𝔰𝔲(2)` generators on `(inl j, inr j)`;
- `spGenU r j k`, `spGenV r j k`: cross-pair `A/D` generators (`j ≠ k`);
- `spGenP r j k`, `spGenQ r j k`: cross-pair symmetric `B/C` generators (`j ≠ k`). -/
private def spGenH (r : ℕ) (j : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks
      (Matrix.diagonal fun a ↦ if a = j then Complex.I else 0) 0 0
      (Matrix.diagonal fun a ↦ if a = j then -Complex.I else 0))

private def spGenX (r : ℕ) (j : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks 0
      (Matrix.of fun a b ↦ if a = j ∧ b = j then 1 else 0)
      (Matrix.of fun a b ↦ if a = j ∧ b = j then -1 else 0) 0)

private def spGenY (r : ℕ) (j : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks 0
      (Matrix.of fun a b ↦ if a = j ∧ b = j then Complex.I else 0)
      (Matrix.of fun a b ↦ if a = j ∧ b = j then Complex.I else 0) 0)

private def spGenU (r : ℕ) (j k : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks
      (Matrix.of fun a b ↦ if a = j ∧ b = k then 1 else if a = k ∧ b = j then -1 else 0) 0 0
      (Matrix.of fun a b ↦ if a = j ∧ b = k then 1 else if a = k ∧ b = j then -1 else 0))

private def spGenV (r : ℕ) (j k : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks
      (Matrix.of fun a b ↦ if a = j ∧ b = k then Complex.I else if a = k ∧ b =
        j then Complex.I else 0) 0 0
      (Matrix.of fun a b ↦ if a = j ∧ b = k then -Complex.I else if a = k ∧ b =
        j then -Complex.I else 0))

private def spGenP (r : ℕ) (j k : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks 0
      (Matrix.of fun a b ↦ if (a = j ∧ b = k) ∨ (a = k ∧ b = j) then 1 else 0)
      (Matrix.of fun a b ↦ if (a = j ∧ b = k) ∨ (a = k ∧ b = j) then -1 else 0) 0)

private def spGenQ (r : ℕ) (j k : Fin r) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.reindex (sympEquiv r) (sympEquiv r)
    (Matrix.fromBlocks 0
      (Matrix.of fun a b ↦ if (a = j ∧ b = k) ∨ (a = k ∧ b = j) then Complex.I else 0)
      (Matrix.of fun a b ↦ if (a = j ∧ b = k) ∨ (a = k ∧ b = j) then Complex.I else 0) 0)

private lemma mem_spLieAlgebra_of_blocks {r : ℕ} (A B C D : Matrix (Fin r) (Fin r) ℂ)
    (hA : Aᴴ = -A) (hD : D = A.map conj) (hB : Bᵀ = B) (hC : C = -Bᴴ) :
    Matrix.reindex (sympEquiv r) (sympEquiv r) (Matrix.fromBlocks A B C D) ∈ spLieAlgebra r := by
  have hDH : Dᴴ = -D := by
    rw [hD]; ext i j
    have hij := congrFun (congrFun hA i) j
    have h1 := congrArg conj hij
    simpa [Matrix.conjTranspose_apply] using h1
  have hDT : Dᵀ = Aᴴ := by
    rw [hD]; ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hCT : Cᵀ = -B.map conj := by
    rw [hC]; ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hBconj : B.map conj = Bᴴ := by
    ext i j
    have hij := congrFun (congrFun hB i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrArg conj hij.symm
  have hAT : Aᵀ = -D := by
    have h1 := congrArg Matrix.transpose hA
    have h2 := congrArg Matrix.transpose hDT
    rw [Matrix.transpose_neg] at h1
    rw [Matrix.transpose_transpose] at h2
    rw [h2, h1, neg_neg]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.fromBlocks_conjTranspose, hA, hDH, hC, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.neg_apply, Matrix.submatrix_apply]
    cases (sympEquiv r).symm i <;> cases (sympEquiv r).symm j <;> simp
  · simp only [sympJ, Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.fromBlocks_transpose, hAT, hDT, hB, hCT, hBconj, ← hC, hA,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, neg_mul, add_zero, zero_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.zero_apply]
    cases (sympEquiv r).symm i <;> cases (sympEquiv r).symm j <;> simp

private lemma spGen_mem (r : ℕ) :
    (∀ j, spGenH r j ∈ spLieAlgebra r) ∧
    (∀ j, spGenX r j ∈ spLieAlgebra r) ∧
    (∀ j, spGenY r j ∈ spLieAlgebra r) ∧
    (∀ j k, j ≠ k → spGenU r j k ∈ spLieAlgebra r) ∧
    (∀ j k, j ≠ k → spGenV r j k ∈ spLieAlgebra r) ∧
    (∀ j k, j ≠ k → spGenP r j k ∈ spLieAlgebra r) ∧
    (∀ j k, j ≠ k → spGenQ r j k ∈ spLieAlgebra r) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j k hjk ↦ ?_,
    fun j k _ ↦ ?_, fun j k _ ↦ ?_⟩
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ ?_ ?_ rfl (by simp)
    · ext a b
      by_cases h : a = b
      · subst h; simp; split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
    · ext a b
      by_cases h : a = b
      · subst h; simp; split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ h]
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ (by simp) (by ext a b; simp) ?_ ?_
    · ext a b; simp [and_comm]
    · ext a b; simp [Matrix.conjTranspose_apply, and_comm]; split_ifs <;> simp
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ (by simp) (by ext a b; simp) ?_ ?_
    · ext a b; simp [and_comm]
    · ext a b; simp [Matrix.conjTranspose_apply, and_comm]; split_ifs <;> simp
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ ?_ ?_ rfl (by simp)
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply, Complex.star_def]
      by_cases h1 : b = j ∧ a = k
      · rcases h1 with ⟨rfl, rfl⟩; simp [hjk, hjk.symm]
      · by_cases h2 : b = k ∧ a = j
        · rcases h2 with ⟨rfl, rfl⟩; simp [hjk, hjk.symm]
        · have h1' : ¬(a = k ∧ b = j) := fun ⟨ha, hb⟩ ↦ h1 ⟨hb, ha⟩
          have h2' : ¬(a = j ∧ b = k) := fun ⟨ha, hb⟩ ↦ h2 ⟨hb, ha⟩
          simp [h1, h2, h1', h2']
    · ext a b; simp; split_ifs <;> simp
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ ?_ ?_ rfl (by simp)
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply, Complex.star_def]
      by_cases h1 : b = j ∧ a = k
      · rcases h1 with ⟨rfl, rfl⟩; simp [hjk, hjk.symm]
      · by_cases h2 : b = k ∧ a = j
        · rcases h2 with ⟨rfl, rfl⟩; simp [hjk, hjk.symm]
        · have h1' : ¬(a = k ∧ b = j) := fun ⟨ha, hb⟩ ↦ h1 ⟨hb, ha⟩
          have h2' : ¬(a = j ∧ b = k) := fun ⟨ha, hb⟩ ↦ h2 ⟨hb, ha⟩
          simp [h1, h2, h1', h2']
    · ext a b; simp; split_ifs <;> simp
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ (by simp) (by ext a b; simp) ?_ ?_
    · ext a b; simp [Matrix.transpose_apply, and_comm, or_comm]
    · ext a b; simp [Matrix.conjTranspose_apply, and_comm, or_comm]; split_ifs <;> simp
  · refine mem_spLieAlgebra_of_blocks _ _ _ _ (by simp) (by ext a b; simp) ?_ ?_
    · ext a b; simp [Matrix.transpose_apply, and_comm, or_comm]
    · ext a b; simp [Matrix.conjTranspose_apply, and_comm, or_comm]; split_ifs <;> simp

/-- Lie-algebra ideal simplicity of `spLieAlgebra r` for all `r : ℕ`: every real subspace `I ≤
  spLieAlgebra r`
closed under `[spLieAlgebra r, I] ⊆ I` satisfies `I = ⊥ ∨ I = spLieAlgebra r`. -/
private theorem spLieAlgebra_ideal_dichotomy (r : ℕ)
    (I : Submodule ℝ (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ))
    (hI_le : I ≤ spLieAlgebra r)
    (hI_ideal : ∀ X ∈ spLieAlgebra r, ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ I = spLieAlgebra r := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    rcases spGen_mem r with ⟨hHm, hXm, hYm, hUm, hVm, hPm, hQm⟩
    -- Block helper: extract the 4 `r × r` blocks of `M ∈ spLieAlgebra r`.
    have hM_blocks : ∀ {M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ}, M ∈ spLieAlgebra r →
        let A : Matrix (Fin r) (Fin r) ℂ := fun a b ↦
          M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inl b))
        let B : Matrix (Fin r) (Fin r) ℂ := fun a b ↦
          M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inr b))
        Aᴴ = -A ∧ Bᵀ = B ∧
        (∀ a b, M (sympEquiv r (Sum.inr a)) (sympEquiv r (Sum.inr b)) = conj (A a b)) ∧
        (∀ a b, M (sympEquiv r (Sum.inr a)) (sympEquiv r (Sum.inl b)) = -conj (B a b)) := by
      intro M hM A B
      have hskew : Mᴴ = -M := hM.1
      have hJ : sympJ r * Mᵀ * sympJ r = M := spLieAlgebra_J_conj hM
      have hAH : Aᴴ = -A := by
        ext a b
        have h := congrFun (congrFun hskew (sympEquiv r (Sum.inl a))) (sympEquiv r (Sum.inl b))
        change star (M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inl a))) =
          -M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inl b))
        simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using h
      have hJ_eval : ∀ s t : Fin r ⊕ Fin r,
          (sympJ r * Mᵀ * sympJ r) (sympEquiv r s) (sympEquiv r t) =
            match s, t with
            | Sum.inl a, Sum.inl b => -M (sympEquiv r (Sum.inr b)) (sympEquiv r (Sum.inr a))
            | Sum.inl a, Sum.inr b => M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inr a))
            | Sum.inr a, Sum.inl b => M (sympEquiv r (Sum.inr b)) (sympEquiv r (Sum.inl a))
            | Sum.inr a, Sum.inr b => -M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inl a)) := by
        intro s t
        rw [Matrix.mul_apply, ← (sympEquiv r).sum_comp, Fintype.sum_sum_type]
        simp_rw [Matrix.mul_apply, ← (sympEquiv r).sum_comp, Fintype.sum_sum_type]
        cases s <;> cases t <;>
        · simp only [sympJ, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
          simp [Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, mul_neg, neg_mul,
            ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_neg_distrib]
      have hBT : Bᵀ = B := by
        ext a b
        have h := congrFun (congrFun hJ (sympEquiv r (Sum.inl a))) (sympEquiv r (Sum.inr b))
        rw [hJ_eval] at h
        exact h
      have hD : ∀ a b, M (sympEquiv r (Sum.inr a)) (sympEquiv r (Sum.inr b)) = conj (A a b) :=
        fun a b ↦ by
        have h1 := congrFun (congrFun hJ (sympEquiv r (Sum.inr a))) (sympEquiv r (Sum.inr b))
        rw [hJ_eval] at h1
        have h2 := congrFun (congrFun hAH b) a
        change star (M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inl b))) =
          -M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inl a)) at h2
        rw [Complex.star_def] at h2
        dsimp [A]
        linear_combination -h1 - h2
      have hC : ∀ a b, M (sympEquiv r (Sum.inr a)) (sympEquiv r (Sum.inl b)) = -conj (B a b) :=
        fun a b ↦ by
        have h := congrFun (congrFun hskew (sympEquiv r (Sum.inr a))) (sympEquiv r (Sum.inl b))
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Matrix.neg_apply] at h
        have hba : B b a = B a b := congrFun (congrFun hBT a) b
        dsimp [B] at hba ⊢
        rw [hba] at h
        linear_combination h
      exact ⟨hAH, hBT, hD, hC⟩
    -- Commutator with `spGenH r j` in entry form:
    let dj (j : Fin r) (x : Fin (2 * r)) : ℂ :=
      match (sympEquiv r).symm x with
      | Sum.inl a => if a = j then Complex.I else 0
      | Sum.inr a => if a = j then -Complex.I else 0
    have hH_diag : ∀ j : Fin r, spGenH r j = Matrix.diagonal (dj j) := fun j ↦ by
      ext x y
      simp only [spGenH, dj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
      cases hx : (sympEquiv r).symm x with
      | inl a =>
          cases hy : (sympEquiv r).symm y with
          | inl b =>
              simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
              have hiff : a = b ↔ x = y :=
                ⟨fun h ↦ (sympEquiv r).symm.injective (hx.trans (h ▸ hy.symm)),
                 fun h ↦ Sum.inl.inj (hx.symm.trans (h ▸ hy))⟩
              by_cases hxy : x = y
              · have hab : a = b := hiff.mpr hxy
                rw [ite_eq_left hab, ite_eq_left hxy]
              · rw [ite_eq_right (mt hiff.mp hxy), ite_eq_right hxy]
          | inr b =>
              have hxy : x ≠ y := fun h ↦ Sum.inl_ne_inr (hx.symm.trans (h ▸ hy))
              simp [hxy]
      | inr a =>
          cases hy : (sympEquiv r).symm y with
          | inl b =>
              have hxy : x ≠ y := fun h ↦ Sum.inr_ne_inl (hx.symm.trans (h ▸ hy))
              simp [hxy]
          | inr b =>
              simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
              have hiff : a = b ↔ x = y :=
                ⟨fun h ↦ (sympEquiv r).symm.injective (hx.trans (h ▸ hy.symm)),
                 fun h ↦ Sum.inr.inj (hx.symm.trans (h ▸ hy))⟩
              by_cases hxy : x = y
              · have hab : a = b := hiff.mpr hxy
                rw [ite_eq_left hab, ite_eq_left hxy]
              · rw [ite_eq_right (mt hiff.mp hxy), ite_eq_right hxy]
    have hadH_entry : ∀ (j : Fin r) (M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (x y : Fin (2 * r)),
        (spGenH r j * M - M * spGenH r j) x y = (dj j x - dj j y) * M x y := fun j M x y ↦ by
      rw [hH_diag j, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    -- Step A: If `M ∈ I` has `M (inl j) (inr j) ≠ 0`, then `spGenH r j ∈ I`!
    have hHj_of_Bjj : ∀ (j : Fin r) {M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ},
        M ∈ I → M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j)) ≠ 0 →
        spGenH r j ∈ I := by
      intro j M hMI hBjj
      let W₁ := spGenH r j * (spGenH r j * M - M * spGenH r j) -
        (spGenH r j * M - M * spGenH r j) * spGenH r j
      have hW₁I : W₁ ∈ I := hI_ideal _ (hHm j) _ (hI_ideal _ (hHm j) _ hMI)
      let W₂ := (spGenH r j * (spGenH r j * W₁ - W₁ * spGenH r j) -
        (spGenH r j * W₁ - W₁ * spGenH r j) * spGenH r j) + W₁
      have hW₂I : W₂ ∈ I := I.add_mem (hI_ideal _ (hHm j) _ (hI_ideal _ (hHm j) _ hW₁I)) hW₁I
      have hW₂_entry : ∀ x y : Fin (2 * r), W₂ x y =
          if (x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
             (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j)) then
            (12 : ℂ) * M x y
          else 0 := by
        intro x y
        dsimp only [W₂, W₁]
        rw [Matrix.add_apply, hadH_entry, hadH_entry, hadH_entry, hadH_entry]
        have hsq : ((dj j x - dj j y) * ((dj j x - dj j y) *
              ((dj j x - dj j y) * ((dj j x - dj j y) * M x y)))) +
            (dj j x - dj j y) * ((dj j x - dj j y) * M x y) =
            ((dj j x - dj j y) ^ 4 + (dj j x - dj j y) ^ 2) * M x y := by ring
        rw [hsq]
        cases hx : (sympEquiv r).symm x with
        | inl a =>
            cases hy : (sympEquiv r).symm y with
            | inl b =>
                have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                    (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                  rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                  · exact Sum.inl_ne_inr (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _))
                  · exact Sum.inl_ne_inr (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                rw [ite_eq_right hnot]
                dsimp [dj]; rw [hx, hy]
                by_cases ha : a = j <;> by_cases hb : b = j <;>
                  (simp only [ha, hb, ↓reduceIte]; try (apply Complex.ext <;> simp [pow_succ,
                    pow_zero]))
            | inr b =>
                dsimp [dj]; rw [hx, hy]
                by_cases ha : a = j <;> by_cases hb : b = j
                · subst a; subst b
                  have hx_eq : x = sympEquiv r (Sum.inl j) :=
                    (sympEquiv r).symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
                  have hy_eq : y = sympEquiv r (Sum.inr j) :=
                    (sympEquiv r).symm.injective (hy.trans (Equiv.symm_apply_apply _ _).symm)
                  rw [ite_eq_left (Or.inl ⟨hx_eq, hy_eq⟩)]
                  have h12a : (Complex.I - -Complex.I) ^ 4 + (Complex.I - -Complex.I) ^ 2 = 12 := by
                    apply Complex.ext <;> simp [pow_succ, pow_zero]
                    norm_num
                  simp only [↓reduceIte, h12a]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                    · exact hb (Sum.inr.inj (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _)))
                    · exact Sum.inl_ne_inr (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                  rw [ite_eq_right hnot]
                  simp only [ha, hb, ↓reduceIte]
                  apply Complex.ext <;> simp [pow_succ, pow_zero]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact ha (Sum.inl.inj (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _)))
                    · exact Sum.inl_ne_inr (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                  rw [ite_eq_right hnot]
                  simp only [ha, hb, ↓reduceIte]
                  apply Complex.ext <;> simp [pow_succ, pow_zero]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact ha (Sum.inl.inj (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _)))
                    · exact Sum.inl_ne_inr (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                  rw [ite_eq_right hnot]; simp [ha, hb]
        | inr a =>
            cases hy : (sympEquiv r).symm y with
            | inl b =>
                dsimp [dj]; rw [hx, hy]
                by_cases ha : a = j <;> by_cases hb : b = j
                · subst a; subst b
                  have hx_eq : x = sympEquiv r (Sum.inr j) :=
                    (sympEquiv r).symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
                  have hy_eq : y = sympEquiv r (Sum.inl j) :=
                    (sympEquiv r).symm.injective (hy.trans (Equiv.symm_apply_apply _ _).symm)
                  rw [ite_eq_left (Or.inr ⟨hx_eq, hy_eq⟩)]
                  have h12b : (-Complex.I - Complex.I) ^ 4 + (-Complex.I - Complex.I) ^ 2 = 12 := by
                    apply Complex.ext <;> simp [pow_succ, pow_zero]
                    norm_num
                  simp only [↓reduceIte, h12b]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                    · exact Sum.inr_ne_inl (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                    · exact hb (Sum.inl.inj (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _)))
                  rw [ite_eq_right hnot]
                  simp only [ha, hb, ↓reduceIte]
                  apply Complex.ext <;> simp [pow_succ, pow_zero]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact Sum.inr_ne_inl (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                    · exact ha (Sum.inr.inj (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _)) )
                  rw [ite_eq_right hnot]
                  simp only [ha, hb, ↓reduceIte]
                  apply Complex.ext <;> simp [pow_succ, pow_zero]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact Sum.inr_ne_inl (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                    · exact ha (Sum.inr.inj (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _)))
                  rw [ite_eq_right hnot]; simp [ha, hb]
            | inr b =>
                have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                    (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact Sum.inr_ne_inl (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                  · exact Sum.inr_ne_inl (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _))
                rw [ite_eq_right hnot]
                dsimp [dj]; rw [hx, hy]
                by_cases ha : a = j <;> by_cases hb : b = j <;>
                  (simp only [ha, hb, ↓reduceIte]; try (apply Complex.ext <;> simp [pow_succ,
                    pow_zero]))
      -- Express `W₂ = a • spGenX r j + b • spGenY r j`!
      have hM_sp := hM_blocks (hI_le hMI)
      let α : ℝ := 12 * (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).re
      let β : ℝ := 12 * (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).im
      have hαβ_pos : 0 < α ^ 2 + β ^ 2 := by
        have hns := Complex.normSq_pos.mpr hBjj
        rw [Complex.normSq_apply] at hns
        dsimp [α, β]; nlinarith
      have hW₂_decomp : W₂ = α • spGenX r j + β • spGenY r j := by
        ext x y
        rw [hW₂_entry x y]
        simp only [Matrix.add_apply, Matrix.smul_apply, spGenX, spGenY, Matrix.reindex_apply,
          Matrix.submatrix_apply, Complex.real_smul]
        cases hx : (sympEquiv r).symm x with
        | inl a =>
            cases hy : (sympEquiv r).symm y with
            | inl b =>
                have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                    (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                  rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                  · exact Sum.inl_ne_inr (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _))
                  · exact Sum.inl_ne_inr (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                rw [ite_eq_right hnot]; simp
            | inr b =>
                by_cases hab : a = j ∧ b = j
                · obtain ⟨ha, hb⟩ := hab; subst a; subst b
                  have hx_eq : x = sympEquiv r (Sum.inl j) :=
                    (sympEquiv r).symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
                  have hy_eq : y = sympEquiv r (Sum.inr j) :=
                    (sympEquiv r).symm.injective (hy.trans (Equiv.symm_apply_apply _ _).symm)
                  rw [ite_eq_left (Or.inl ⟨hx_eq, hy_eq⟩), hx_eq, hy_eq]
                  simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, and_self, ↓reduceIte,
                    mul_one]
                  apply Complex.ext <;> simp [α, β]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
                    · exact hab ⟨Sum.inl.inj (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _)),
                                 Sum.inr.inj (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _))⟩
                    · exact Sum.inl_ne_inr (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                  rw [ite_eq_right hnot]; simp [hab]
        | inr a =>
            cases hy : (sympEquiv r).symm y with
            | inl b =>
                by_cases hab : a = j ∧ b = j
                · obtain ⟨ha, hb⟩ := hab; subst a; subst b
                  have hx_eq : x = sympEquiv r (Sum.inr j) :=
                    (sympEquiv r).symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
                  have hy_eq : y = sympEquiv r (Sum.inl j) :=
                    (sympEquiv r).symm.injective (hy.trans (Equiv.symm_apply_apply _ _).symm)
                  rw [ite_eq_left (Or.inr ⟨hx_eq, hy_eq⟩), hx_eq, hy_eq, hM_sp.2.2.2 j j]
                  simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, and_self, ↓reduceIte]
                  apply Complex.ext <;> simp [α, β]
                · have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                      (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                    rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
                    · exact Sum.inr_ne_inl (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                    · exact hab ⟨Sum.inr.inj (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _)),
                                 Sum.inl.inj (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _))⟩
                  rw [ite_eq_right hnot]; simp [hab]
            | inr b =>
                have hnot : ¬((x = sympEquiv r (Sum.inl j) ∧ y = sympEquiv r (Sum.inr j)) ∨
                    (x = sympEquiv r (Sum.inr j) ∧ y = sympEquiv r (Sum.inl j))) := by
                  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact Sum.inr_ne_inl (hx.symm.trans (h1 ▸ Equiv.symm_apply_apply _ _))
                  · exact Sum.inr_ne_inl (hy.symm.trans (h2 ▸ Equiv.symm_apply_apply _ _))
                rw [ite_eq_right hnot]; simp
      have hHX : spGenH r j * spGenX r j - spGenX r j * spGenH r j = (2 : ℝ) • spGenY r j := by
        ext x y
        rw [hadH_entry]; simp only [spGenX, spGenY, Matrix.smul_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Complex.real_smul, dj]
        cases (sympEquiv r).symm x <;> cases (sympEquiv r).symm y <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Matrix.of_apply]
        · simp
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · simp
      have hHY : spGenH r j * spGenY r j - spGenY r j * spGenH r j = (-2 : ℝ) • spGenX r j := by
        ext x y
        rw [hadH_entry]; simp only [spGenX, spGenY, Matrix.smul_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Complex.real_smul, dj]
        cases (sympEquiv r).symm x <;> cases (sympEquiv r).symm y <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Matrix.of_apply]
        · simp
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · simp
      have hXY : spGenX r j * spGenY r j - spGenY r j * spGenX r j = (2 : ℝ) • spGenH r j := by
        simp only [spGenX, spGenY, spGenH, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Complex.real_smul]
        cases (sympEquiv r).symm x with
        | inl a =>
            cases (sympEquiv r).symm y with
            | inl b =>
                simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.of_apply,
                  Matrix.diagonal_apply]
                rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                · by_cases ha : a = j <;> by_cases hb : b = j
                  · subst ha; subst hb
                    apply Complex.ext
                    · simp
                    · simp; ring
                  · subst ha; simp [hb, Ne.symm hb]
                  · subst hb; simp [ha]
                  · by_cases hab : a = b <;> simp [ha, hb, hab]
                · intro c _ hcj; simp [hcj]
                · intro hm; exact absurd (Finset.mem_univ j) hm
                · intro c _ hcj; simp [hcj]
                · intro hm; exact absurd (Finset.mem_univ j) hm
            | inr b => simp
        | inr a =>
            cases (sympEquiv r).symm y with
            | inl b => simp
            | inr b =>
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.of_apply,
                  Matrix.diagonal_apply]
                rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                · by_cases ha : a = j <;> by_cases hb : b = j
                  · subst ha; subst hb
                    apply Complex.ext
                    · simp
                    · simp; ring
                  · subst ha; simp [hb, Ne.symm hb]
                  · subst hb; simp [ha]
                  · by_cases hab : a = b <;> simp [ha, hb, hab]
                · intro c _ hcj; simp [hcj]
                · intro hm; exact absurd (Finset.mem_univ j) hm
                · intro c _ hcj; simp [hcj]
                · intro hm; exact absurd (Finset.mem_univ j) hm
      let C_X := (2 * α) • W₂ - β • (spGenH r j * W₂ - W₂ * spGenH r j)
      have hCX_I : C_X ∈ I :=
        I.sub_mem (I.smul_mem (2 * α) hW₂I) (I.smul_mem β (hI_ideal _ (hHm j) _ hW₂I))
      have hCX_eq : C_X = (2 * (α ^ 2 + β ^ 2)) • spGenX r j := by
        dsimp [C_X]; rw [hW₂_decomp]
        have hbr : spGenH r j * (α • spGenX r j + β • spGenY r j) -
            (α • spGenX r j + β • spGenY r j) * spGenH r j =
            (2 * α) • spGenY r j + (-2 * β) • spGenX r j := by
          rw [Matrix.mul_add, Matrix.add_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
          have h1 : α • (spGenH r j * spGenX r j) + β • (spGenH r j * spGenY r j) -
              (α • (spGenX r j * spGenH r j) + β • (spGenY r j * spGenH r j)) =
              α • (spGenH r j * spGenX r j - spGenX r j * spGenH r j) +
              β • (spGenH r j * spGenY r j - spGenY r j * spGenH r j) := by
            rw [smul_sub, smul_sub]; abel
          rw [h1, hHX, hHY, smul_smul, smul_smul]; congr 2 <;> ring
        rw [hbr, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        ext x y; simp [Complex.real_smul]; ring
      rw [hCX_eq] at hCX_I
      have hXj_I : spGenX r j ∈ I := by
        have h := I.smul_mem (2 * (α ^ 2 + β ^ 2))⁻¹ hCX_I
        rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h
      have hYj_I : spGenY r j ∈ I := by
        have h := I.smul_mem (1 / 2 : ℝ) (hI_ideal _ (hHm j) _ hXj_I)
        rwa [hHX, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
      have hHj_I : spGenH r j ∈ I := by
        have h := I.smul_mem (1 / 2 : ℝ) (hI_ideal _ (hXm j) _ hYj_I)
        rwa [hXY, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
      exact hHj_I
    -- Step B: Obtain SOME `j₀ : Fin r` with `spGenH r j₀ ∈ I` from `I ≠ ⊥`!
    obtain ⟨Z, hZI, hZ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hZ_sp := hM_blocks (hI_le hZI)
    have hex_Hj : ∃ j₀ : Fin r, spGenH r j₀ ∈ I := by
      by_cases h1 : ∃ j : Fin r, Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j)) ≠ 0
      · rcases h1 with ⟨j, hj⟩; exact ⟨j, hHj_of_Bjj j hZI hj⟩
      · push Not at h1
        by_cases h2 : ∃ j k : Fin r,
          j ≠ k ∧ Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) ≠ 0
        · rcases h2 with ⟨j, k, hjk, hBjk⟩
          let Z' := spGenU r j k * Z - Z * spGenU r j k
          have hZ'I : Z' ∈ I := hI_ideal _ (hUm j k hjk) _ hZI
          refine ⟨k, hHj_of_Bjj k hZ'I ?_⟩
          -- Compute `Z' (inl k) (inr k) = -2 * Z (inl j) (inr k)`!
          have heval : Z' (sympEquiv r (Sum.inl k)) (sympEquiv r (Sum.inr k)) =
              (-2 : ℂ) * Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) := by
            change (spGenU r j k * Z) _ _ - (Z * spGenU r j k) _ _ = _
            rw [Matrix.mul_apply, Matrix.mul_apply,
              ← (sympEquiv r).sum_comp, ← (sympEquiv r).sum_comp,
              Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp only [spGenU, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
                Finset.sum_const_zero,
              add_zero, zero_add, Matrix.of_apply]
            rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
            · have hsym : Z (sympEquiv r (Sum.inl k)) (sympEquiv r (Sum.inr j)) =
                  Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) :=
                congrFun (congrFun hZ_sp.2.1 j) k
              rw [hsym]
              simp [hjk.symm]
              ring
            · intro a _ haj; simp [haj, hjk.symm]
            · intro hm; exact absurd (Finset.mem_univ j) hm
            · intro a _ haj; simp [hjk.symm, haj]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          rw [heval]
          exact mul_ne_zero (by norm_num) hBjk
        · push Not at h2
          have hB_zero : ∀ a b : Fin r, Z (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inr b)) = 0 :=
            fun a b ↦ by
            by_cases hab : a = b
            · subst hab; exact h1 a
            · exact h2 a b hab
          have hC_zero : ∀ a b : Fin r, Z (sympEquiv r (Sum.inr a)) (sympEquiv r (Sum.inl b)) = 0 :=
            fun a b ↦ by
            have hc := hZ_sp.2.2.2 a b
            dsimp only at hc
            rw [hc, hB_zero a b, map_zero, neg_zero]
          by_cases h3 : ∃ j k : Fin r,
            j ≠ k ∧ Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl k)) ≠ 0
          · rcases h3 with ⟨j, k, hjk, hAjk⟩
            let Z₁ := spGenX r k * Z - Z * spGenX r k
            have hZ₁I : Z₁ ∈ I := hI_ideal _ (hXm k) _ hZI
            have hZ₁_jk : Z₁ (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) ≠ 0 := by
              have heval : Z₁ (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) =
                  -Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl k)) := by
                change (spGenX r k * Z) _ _ - (Z * spGenX r k) _ _ = _
                rw [Matrix.mul_apply, Matrix.mul_apply,
                  ← (sympEquiv r).sum_comp, ← (sympEquiv r).sum_comp,
                  Fintype.sum_sum_type, Fintype.sum_sum_type]
                simp only [spGenX, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Equiv.symm_apply_apply,
                  Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                  Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
                    Finset.sum_const_zero,
                  add_zero, zero_add, Matrix.of_apply]
                rw [Finset.sum_eq_zero fun a _ ↦ by simp [hjk], Finset.sum_eq_single k]
                · simp
                · intro a _ hak; simp [hak]
                · intro hm; exact absurd (Finset.mem_univ k) hm
              rw [heval, neg_ne_zero]; exact hAjk
            let Z₂ := spGenU r j k * Z₁ - Z₁ * spGenU r j k
            have hZ₂I : Z₂ ∈ I := hI_ideal _ (hUm j k hjk) _ hZ₁I
            have hZ₁_sp := hM_blocks (hI_le hZ₁I)
            refine ⟨k, hHj_of_Bjj k hZ₂I ?_⟩
            have heval2 : Z₂ (sympEquiv r (Sum.inl k)) (sympEquiv r (Sum.inr k)) =
                (-2 : ℂ) * Z₁ (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) := by
              change (spGenU r j k * Z₁) _ _ - (Z₁ * spGenU r j k) _ _ = _
              rw [Matrix.mul_apply, Matrix.mul_apply,
                ← (sympEquiv r).sum_comp, ← (sympEquiv r).sum_comp,
                Fintype.sum_sum_type, Fintype.sum_sum_type]
              simp only [spGenU, Matrix.reindex_apply, Matrix.submatrix_apply,
                Equiv.symm_apply_apply,
                Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
                  Finset.sum_const_zero,
                add_zero, zero_add, Matrix.of_apply]
              rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
              · have hsym : Z₁ (sympEquiv r (Sum.inl k)) (sympEquiv r (Sum.inr j)) =
                    Z₁ (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr k)) :=
                  congrFun (congrFun hZ₁_sp.2.1 j) k
                rw [hsym]
                simp [hjk.symm]
                ring
              · intro a _ haj; simp [haj, hjk.symm]
              · intro hm; exact absurd (Finset.mem_univ j) hm
              · intro a _ haj; simp [hjk.symm, haj]
              · intro hm; exact absurd (Finset.mem_univ j) hm
            rw [heval2]; exact mul_ne_zero (by norm_num) hZ₁_jk
          · push Not at h3
            -- Diagonal `Z ≠ 0`: some `Z (inl j) (inl j) ≠ 0`!
            have hex_jj : ∃ j : Fin r, Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j)) ≠ 0 :=
              by
              by_contra hnone; push Not at hnone; apply hZ0
              ext x y
              rw [show x = sympEquiv r ((sympEquiv r).symm x) from ((sympEquiv r).apply_symm_apply
                x).symm,
                  show y = sympEquiv r ((sympEquiv r).symm y) from ((sympEquiv r).apply_symm_apply
                    y).symm]
              cases (sympEquiv r).symm x with
              | inl a =>
                  cases (sympEquiv r).symm y with
                  | inl b =>
                      by_cases hab : a = b
                      · subst hab; exact hnone a
                      · exact h3 a b hab
                  | inr b => exact hB_zero a b
              | inr a =>
                  cases (sympEquiv r).symm y with
                  | inl b => exact hC_zero a b
                  | inr b =>
                      have hd := hZ_sp.2.2.1 a b
                      dsimp only at hd
                      rw [hd]
                      by_cases hab : a = b
                      · subst hab; simp [hnone a]
                      · simp [h3 a b hab]
            rcases hex_jj with ⟨j, hAjj⟩
            let Z' := spGenX r j * Z - Z * spGenX r j
            have hZ'I : Z' ∈ I := hI_ideal _ (hXm j) _ hZI
            refine ⟨j, hHj_of_Bjj j hZ'I ?_⟩
            have hAjj_skew : conj (Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))) =
                -Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j)) := by
              have h := congrFun (congrFun hZ_sp.1 j) j
              change star (Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))) =
                -Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j)) at h
              rwa [Complex.star_def] at h
            have heval : Z' (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j)) =
                (-2 : ℂ) * Z (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j)) := by
              change (spGenX r j * Z) _ _ - (Z * spGenX r j) _ _ = _
              rw [Matrix.mul_apply, Matrix.mul_apply,
                ← (sympEquiv r).sum_comp, ← (sympEquiv r).sum_comp,
                Fintype.sum_sum_type, Fintype.sum_sum_type]
              simp only [spGenX, Matrix.reindex_apply, Matrix.submatrix_apply,
                Equiv.symm_apply_apply,
                Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
                  Finset.sum_const_zero,
                add_zero, zero_add, Matrix.of_apply]
              rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
              · have hd := hZ_sp.2.2.1 j j
                dsimp only at hd
                rw [hd, hAjj_skew]
                simp
                ring
              · intro a _ haj; simp [haj]
              · intro hm; exact absurd (Finset.mem_univ j) hm
              · intro a _ haj; simp [haj]
              · intro hm; exact absurd (Finset.mem_univ j) hm
            rw [heval]; exact mul_ne_zero (by norm_num) hAjj
    rcases hex_Hj with ⟨j₀, hHj₀⟩
    -- Step C: Propagate `spGenH r j₀ ∈ I` to ALL `spGenH r k ∈ I` and ALL elementary generators!
    have hU_V_of_H : ∀ (j k : Fin r), j ≠ k → spGenH r j ∈ I →
        spGenU r j k ∈ I ∧ spGenV r j k ∈ I ∧ spGenP r j k ∈ I ∧ spGenQ r j k ∈ I ∧
          spGenH r k ∈ I := by
      intro j k hjk hHj
      have hHU : spGenH r j * spGenU r j k - spGenU r j k * spGenH r j = spGenV r j k := by
        ext x y
        rw [hadH_entry]
        simp only [spGenU, spGenV, Matrix.reindex_apply, Matrix.submatrix_apply, dj]
        cases (sympEquiv r).symm x with
        | inl a =>
            cases (sympEquiv r).symm y with
            | inl b =>
                simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm]
            | inr b => simp
        | inr a =>
            cases (sympEquiv r).symm y with
            | inl b => simp
            | inr b =>
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm]
      have hHV : spGenH r j * spGenV r j k - spGenV r j k * spGenH r j = -spGenU r j k := by
        ext x y
        rw [hadH_entry]
        simp only [spGenU, spGenV, Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          dj]
        cases (sympEquiv r).symm x with
        | inl a =>
            cases (sympEquiv r).symm y with
            | inl b =>
                simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm, Complex.I_mul_I]
            | inr b => simp
        | inr a =>
            cases (sympEquiv r).symm y with
            | inl b => simp
            | inr b =>
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm, Complex.I_mul_I]
      have hHP : spGenH r j * spGenP r j k - spGenP r j k * spGenH r j = spGenQ r j k := by
        ext x y
        rw [hadH_entry]
        simp only [spGenP, spGenQ, Matrix.reindex_apply, Matrix.submatrix_apply, dj]
        cases (sympEquiv r).symm x with
        | inl a =>
            cases (sympEquiv r).symm y with
            | inl b => simp
            | inr b =>
                simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm]
        | inr a =>
            cases (sympEquiv r).symm y with
            | inl b =>
                simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm]
            | inr b => simp
      have hHQ : spGenH r j * spGenQ r j k - spGenQ r j k * spGenH r j = -spGenP r j k := by
        ext x y
        rw [hadH_entry]
        simp only [spGenP, spGenQ, Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          dj]
        cases (sympEquiv r).symm x with
        | inl a =>
            cases (sympEquiv r).symm y with
            | inl b => simp
            | inr b =>
                simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm, Complex.I_mul_I]
        | inr a =>
            cases (sympEquiv r).symm y with
            | inl b =>
                simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
                by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;>
                  by_cases h4 : b = k
                all_goals try (exfalso; exact hjk (h1.symm.trans h3))
                all_goals try (exfalso; exact hjk (h2.symm.trans h4))
                all_goals simp [h1, h2, h3, h4, hjk, hjk.symm, Complex.I_mul_I]
            | inr b => simp
      have hVj_I : spGenV r j k ∈ I := by
        have h := hI_ideal _ (hUm j k hjk) _ hHj
        have hneg : -(spGenU r j k * spGenH r j - spGenH r j * spGenU r j k) = spGenV r j k := by
          rw [← hHU]; abel
        exact hneg ▸ I.neg_mem h
      have hUj_I : spGenU r j k ∈ I := by
        have h := hI_ideal _ (hVm j k hjk) _ hHj
        have heq : spGenV r j k * spGenH r j - spGenH r j * spGenV r j k = spGenU r j k := by
          have h1 := congrArg Neg.neg hHV
          simpa [neg_sub] using h1
        exact heq ▸ h
      have hQj_I : spGenQ r j k ∈ I := by
        have h := hI_ideal _ (hPm j k hjk) _ hHj
        have heq : -(spGenP r j k * spGenH r j - spGenH r j * spGenP r j k) = spGenQ r j k := by
          rw [← hHP]; abel
        exact heq ▸ I.neg_mem h
      have hPj_I : spGenP r j k ∈ I := by
        have h := hI_ideal _ (hQm j k hjk) _ hHj
        have heq : spGenQ r j k * spGenH r j - spGenH r j * spGenQ r j k = spGenP r j k := by
          have h1 := congrArg Neg.neg hHQ
          simpa [neg_sub] using h1
        exact heq ▸ h
      -- `[spGenU r j k, spGenV r j k] = (2 : ℝ) • (spGenH r j - spGenH r k)`!
      have hUV : spGenU r j k * spGenV r j k - spGenV r j k * spGenU r j k =
          (2 : ℝ) • (spGenH r j - spGenH r k) := by
        simp only [spGenU, spGenV, spGenH, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Complex.real_smul]
        cases (sympEquiv r).symm x with
        | inl a =>
            cases (sympEquiv r).symm y with
            | inl b =>
                simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.of_apply,
                  Matrix.diagonal_apply]
                by_cases hab : a = b
                · subst hab
                  by_cases haj : a = j
                  · subst haj
                    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
                    · simp [hjk, hjk.symm]; ring
                    · intro c _ hck; simp [hck, hjk]
                    · intro hm; exact absurd (Finset.mem_univ k) hm
                    · intro c _ hck; simp [hck, hjk]
                    · intro hm; exact absurd (Finset.mem_univ k) hm
                  · by_cases hak : a = k
                    · subst hak
                      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                      · simp [hjk, hjk.symm]; ring
                      · intro c _ hcj; simp [hcj, hjk.symm]
                      · intro hm; exact absurd (Finset.mem_univ j) hm
                      · intro c _ hcj; simp [hcj, hjk.symm]
                      · intro hm; exact absurd (Finset.mem_univ j) hm
                    · have h0a : ∀ c, (if a = j ∧ c = k then (1 : ℂ) else if a = k ∧ c =
                        j then -1 else 0) = 0 :=
                        fun c ↦ by simp [haj, hak]
                      have h0b : ∀ c, (if a = j ∧ c = k then Complex.I else if a = k ∧ c =
                        j then Complex.I else 0) = 0 :=
                        fun c ↦ by simp [haj, hak]
                      simp [haj, hak]
                · simp only [hab, ↓reduceIte, sub_self, mul_zero]
                  have h0 : ∀ c : Fin r,
                      (if a = j ∧ c = k then (1 : ℂ) else if a = k ∧ c = j then -1 else 0) *
                      (if c = j ∧ b = k then Complex.I else if c = k ∧ b =
                        j then Complex.I else 0) = 0 := fun c ↦ by
                    by_cases hc1 : a = j ∧ c = k
                    · rcases hc1 with ⟨rfl, rfl⟩; simp [hjk.symm, Ne.symm hab]
                    · by_cases hc2 : a = k ∧ c = j
                      · rcases hc2 with ⟨rfl, rfl⟩; simp [hjk, Ne.symm hab]
                      · simp [hc1, hc2]
                  have h0' : ∀ c : Fin r,
                      (if a = j ∧ c = k then Complex.I else if a = k ∧ c =
                        j then Complex.I else 0) *
                      (if c = j ∧ b = k then (1 : ℂ) else if c = k ∧ b = j then -1 else 0) = 0 :=
                        fun c ↦ by
                    by_cases hc1 : a = j ∧ c = k
                    · rcases hc1 with ⟨rfl, rfl⟩; simp [hjk.symm, Ne.symm hab]
                    · by_cases hc2 : a = k ∧ c = j
                      · rcases hc2 with ⟨rfl, rfl⟩; simp [hjk, Ne.symm hab]
                      · simp [hc1, hc2]
                  simp [h0, h0']
            | inr b => simp
        | inr a =>
            cases (sympEquiv r).symm y with
            | inl b => simp
            | inr b =>
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.of_apply,
                  Matrix.diagonal_apply]
                by_cases hab : a = b
                · subst hab
                  by_cases haj : a = j
                  · subst haj
                    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
                    · simp [hjk, hjk.symm]; ring
                    · intro c _ hck; simp [hck, hjk]
                    · intro hm; exact absurd (Finset.mem_univ k) hm
                    · intro c _ hck; simp [hck, hjk]
                    · intro hm; exact absurd (Finset.mem_univ k) hm
                  · by_cases hak : a = k
                    · subst hak
                      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                      · simp [hjk, hjk.symm]; ring
                      · intro c _ hcj; simp [hcj, hjk.symm]
                      · intro hm; exact absurd (Finset.mem_univ j) hm
                      · intro c _ hcj; simp [hcj, hjk.symm]
                      · intro hm; exact absurd (Finset.mem_univ j) hm
                    · have h0a : ∀ c, (if a = j ∧ c = k then (1 : ℂ) else if a = k ∧ c =
                        j then -1 else 0) = 0 :=
                        fun c ↦ by simp [haj, hak]
                      have h0b : ∀ c, (if a = j ∧ c = k then -Complex.I else if a = k ∧ c =
                        j then -Complex.I else 0) = 0 :=
                        fun c ↦ by simp [haj, hak]
                      simp [haj, hak]
                · simp only [hab, ↓reduceIte, sub_self, mul_zero]
                  have h0 : ∀ c : Fin r,
                      (if a = j ∧ c = k then (1 : ℂ) else if a = k ∧ c = j then -1 else 0) *
                      (if c = j ∧ b = k then -Complex.I else if c = k ∧ b =
                        j then -Complex.I else 0) = 0 := fun c ↦ by
                    by_cases hc1 : a = j ∧ c = k
                    · rcases hc1 with ⟨rfl, rfl⟩; simp [hjk.symm, Ne.symm hab]
                    · by_cases hc2 : a = k ∧ c = j
                      · rcases hc2 with ⟨rfl, rfl⟩; simp [hjk, Ne.symm hab]
                      · simp [hc1, hc2]
                  have h0' : ∀ c : Fin r,
                      (if a = j ∧ c = k then -Complex.I else if a = k ∧ c =
                        j then -Complex.I else 0) *
                      (if c = j ∧ b = k then (1 : ℂ) else if c = k ∧ b = j then -1 else 0) = 0 :=
                        fun c ↦ by
                    by_cases hc1 : a = j ∧ c = k
                    · rcases hc1 with ⟨rfl, rfl⟩; simp [hjk.symm, Ne.symm hab]
                    · by_cases hc2 : a = k ∧ c = j
                      · rcases hc2 with ⟨rfl, rfl⟩; simp [hjk, Ne.symm hab]
                      · simp [hc1, hc2]
                  simp [h0, h0']
      have hsub_Hk : spGenH r j - spGenH r k ∈ I := by
        have h := I.smul_mem (1 / 2 : ℝ) (hI_ideal _ (hUm j k hjk) _ hVj_I)
        rwa [hUV, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
      have hHk_I : spGenH r k ∈ I := by
        have heq : spGenH r k = spGenH r j - (spGenH r j - spGenH r k) := by abel
        rw [heq]; exact I.sub_mem hHj hsub_Hk
      exact ⟨hUj_I, hVj_I, hPj_I, hQj_I, hHk_I⟩
    have hall_H : ∀ j : Fin r, spGenH r j ∈ I := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; exact hHj₀
      · exact (hU_V_of_H j₀ j (Ne.symm hj) hHj₀).2.2.2.2
    have hall_XY : ∀ j : Fin r, spGenX r j ∈ I ∧ spGenY r j ∈ I := fun j ↦ by
      have hHX : spGenH r j * spGenX r j - spGenX r j * spGenH r j = (2 : ℝ) • spGenY r j := by
        ext x y
        rw [hadH_entry]; simp only [spGenX, spGenY, Matrix.smul_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Complex.real_smul, dj]
        cases (sympEquiv r).symm x <;> cases (sympEquiv r).symm y <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Matrix.of_apply]
        · simp
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · simp
      have hHY : spGenH r j * spGenY r j - spGenY r j * spGenH r j = (-2 : ℝ) • spGenX r j := by
        ext x y
        rw [hadH_entry]; simp only [spGenX, spGenY, Matrix.smul_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Complex.real_smul, dj]
        cases (sympEquiv r).symm x <;> cases (sympEquiv r).symm y <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Matrix.of_apply]
        · simp
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · rename_i a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
            (norm_num [ha, hb]; try ((apply Complex.ext <;> simp); ring))
        · simp
      have hYj : spGenY r j ∈ I := by
        have h := I.smul_mem (-1 / 2 : ℝ) (hI_ideal _ (hXm j) _ (hall_H j))
        have heq : spGenX r j * spGenH r j - spGenH r j * spGenX r j = (-2 : ℝ) • spGenY r j := by
          have h1 := congrArg Neg.neg hHX; simpa [neg_sub, neg_smul] using h1
        rwa [heq, smul_smul, show (-1 / 2 : ℝ) * (-2) = 1 by norm_num, one_smul] at h
      have hXj : spGenX r j ∈ I := by
        have h := I.smul_mem (1 / 2 : ℝ) (hI_ideal _ (hYm j) _ (hall_H j))
        have heq : spGenY r j * spGenH r j - spGenH r j * spGenY r j = (2 : ℝ) • spGenX r j := by
          have h1 := congrArg Neg.neg hHY; simpa [neg_sub, neg_smul] using h1
        rwa [heq, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
      exact ⟨hXj, hYj⟩
    -- Every `M ∈ spLieAlgebra r` expands in `{spGenH, spGenX, spGenY, spGenU, spGenV, spGenP,
    -- spGenQ}`!
    refine le_antisymm hI_le fun M hM ↦ ?_
    have hMb := hM_blocks hM
    let pairs := (Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 < p.2
    let S_diag := ∑ j : Fin r,
      ((M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))).im • spGenH r j +
       (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).re • spGenX r j +
       (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).im • spGenY r j)
    let S_off := ∑ p ∈ pairs,
      ((M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inl p.2))).re • spGenU r p.1 p.2 +
       (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inl p.2))).im • spGenV r p.1 p.2 +
       (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inr p.2))).re • spGenP r p.1 p.2 +
       (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inr p.2))).im • spGenQ r p.1 p.2)
    have hS_mem : S_diag + S_off ∈ I := by
      refine I.add_mem (I.sum_mem fun j _ ↦ ?_) (I.sum_mem fun p hp ↦ ?_)
      · exact I.add_mem (I.add_mem (I.smul_mem _ (hall_H j)) (I.smul_mem _ (hall_XY j).1))
          (I.smul_mem _ (hall_XY j).2)
      · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hUVPQ := hU_V_of_H p.1 p.2 (ne_of_lt hlt) (hall_H p.1)
        exact I.add_mem (I.add_mem (I.add_mem (I.smul_mem _ hUVPQ.1) (I.smul_mem _ hUVPQ.2.1))
          (I.smul_mem _ hUVPQ.2.2.1)) (I.smul_mem _ hUVPQ.2.2.2.1)
    suffices hM_eq : M = S_diag + S_off from hM_eq ▸ hS_mem
    ext x y
    rw [show x = sympEquiv r ((sympEquiv r).symm x) from ((sympEquiv r).apply_symm_apply x).symm,
        show y = sympEquiv r ((sympEquiv r).symm y) from ((sympEquiv r).apply_symm_apply y).symm]
    -- Evaluate `(S_diag + S_off)` on each of the 4 block combinations `(inl/inr a, inl/inr b)`!
    have hA_re0 : ∀ a : Fin r, (M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inl a))).re = 0 :=
      fun a ↦ by
      have h := congrArg Complex.re (congrFun (congrFun hM.1 (sympEquiv r (Sum.inl a))) (sympEquiv r
        (Sum.inl a)))
      simp [Matrix.conjTranspose_apply] at h; linarith
    have hA_swap : ∀ a b : Fin r, M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inl a)) =
        -conj (M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inl b))) := fun a b ↦ by
      have h : star (M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inl b))) =
          -M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inl a)) :=
        congrFun (congrFun hM.1 (sympEquiv r (Sum.inl b))) (sympEquiv r (Sum.inl a))
      rw [Complex.star_def] at h
      linear_combination h
    have hB_swap : ∀ a b : Fin r, M (sympEquiv r (Sum.inl b)) (sympEquiv r (Sum.inr a)) =
        M (sympEquiv r (Sum.inl a)) (sympEquiv r (Sum.inr b)) := fun a b ↦
      congrFun (congrFun hMb.2.1 a) b
    cases (sympEquiv r).symm x with
    | inl a =>
        cases (sympEquiv r).symm y with
        | inl b =>
            simp only [S_diag, S_off, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
              spGenH, spGenX, spGenY, spGenU, spGenV, spGenP, spGenQ, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.zero_apply, smul_zero, add_zero, Matrix.diagonal_apply, Matrix.of_apply]
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · have hdiag0 : ∑ j : Fin r,
                (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))).im •
                  (if a = b then if a = j then Complex.I else 0 else 0) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_lt hlt]
              rw [hdiag0, zero_add, Finset.sum_eq_single (a, b)]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have h1 : ¬(a = p.1 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1.symm h2.symm)
                have h2 : ¬(a = p.2 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ lt_asymm hlt (h1 ▸ h2 ▸ hp_lt)
                simp [h1, h2]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hlt⟩) hm
            · have hoff0 : ∑ p ∈ pairs,
                  ((M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inl p.2))).re •
                    (if a = p.1 ∧ a = p.2 then (1 : ℂ) else if a = p.2 ∧ a = p.1 then -1 else 0) +
                   (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inl p.2))).im •
                    (if a = p.1 ∧ a = p.2 then Complex.I else if a = p.2 ∧ a =
                      p.1 then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun p hp ↦ by
                  have hne := ne_of_lt (Finset.mem_filter.mp hp).2
                  have h1 : ¬(a = p.1 ∧ a = p.2) := fun ⟨e1, e2⟩ ↦ hne (e1.symm.trans e2)
                  have h2 : ¬(a = p.2 ∧ a = p.1) := fun ⟨e1, e2⟩ ↦ hne (e2.symm.trans e1)
                  simp [h1, h2]
              rw [hoff0, add_zero, Finset.sum_eq_single a]
              · apply Complex.ext <;> simp [Complex.real_smul, hA_re0 a]
              · intro j _ hja; simp [Ne.symm hja]
              · intro hm; exact absurd (Finset.mem_univ a) hm
            · have hdiag0 : ∑ j : Fin r,
                (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))).im •
                  (if a = b then if a = j then Complex.I else 0 else 0) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_gt hgt]
              rw [hdiag0, zero_add, hA_swap b a, Finset.sum_eq_single (b, a)]
              · apply Complex.ext <;> simp [Complex.real_smul, ne_of_gt hgt, ne_of_lt hgt]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have h1 : ¬(a = p.1 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ lt_asymm hgt (h1 ▸ h2 ▸ hp_lt)
                have h2 : ¬(a = p.2 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h2.symm h1.symm)
                simp [h1, h2]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hgt⟩) hm
        | inr b =>
            simp only [S_diag, S_off, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
              spGenH, spGenX, spGenY, spGenU, spGenV, spGenP, spGenQ, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply, smul_zero, zero_add, Matrix.of_apply]
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · have hdiag0 : ∑ j : Fin r,
                  ((M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).re • (if a = j ∧ b =
                    j then (1 : ℂ) else 0) +
                   (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).im • (if a = j ∧ b =
                     j then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  have hne : ¬(a = j ∧ b = j) := fun ⟨e1, e2⟩ ↦ (ne_of_lt hlt) (e1.trans e2.symm)
                  simp [hne]
              rw [hdiag0, zero_add, Finset.sum_eq_single (a, b)]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have hnot : ¬((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
                  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
                  · exact hpne (Prod.ext e1.symm e2.symm)
                  · exact lt_asymm hlt (e1 ▸ e2 ▸ hp_lt)
                simp [hnot]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hlt⟩) hm
            · have hoff0 : ∑ p ∈ pairs,
                  ((M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inr p.2))).re •
                    (if (a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1) then (1 : ℂ) else 0) +
                   (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inr p.2))).im •
                    (if (a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1) then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun p hp ↦ by
                  have hne := ne_of_lt (Finset.mem_filter.mp hp).2
                  have hnot : ¬((a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1)) := by
                    rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;> exact hne (by omega)
                  simp [hnot]
              rw [hoff0, add_zero, Finset.sum_eq_single a]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro j _ hja; simp [Ne.symm hja]
              · intro hm; exact absurd (Finset.mem_univ a) hm
            · have hdiag0 : ∑ j : Fin r,
                  ((M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).re • (if a = j ∧ b =
                    j then (1 : ℂ) else 0) +
                   (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).im • (if a = j ∧ b =
                     j then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  have hne : ¬(a = j ∧ b = j) := fun ⟨e1, e2⟩ ↦ (ne_of_gt hgt) (e1.trans e2.symm)
                  simp [hne]
              rw [hdiag0, zero_add, hB_swap b a, Finset.sum_eq_single (b, a)]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have hnot : ¬((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
                  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
                  · exact lt_asymm hgt (e1 ▸ e2 ▸ hp_lt)
                  · exact hpne (Prod.ext e2.symm e1.symm)
                simp [hnot]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hgt⟩) hm
    | inr a =>
        cases (sympEquiv r).symm y with
        | inl b =>
            rw [hMb.2.2.2 a b]
            simp only [S_diag, S_off, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
              spGenH, spGenX, spGenY, spGenU, spGenV, spGenP, spGenQ, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply, smul_zero, zero_add, Matrix.of_apply]
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · have hdiag0 : ∑ j : Fin r,
                  ((M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).re • (if a = j ∧ b =
                    j then (-1 : ℂ) else 0) +
                   (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).im • (if a = j ∧ b =
                     j then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  have hne : ¬(a = j ∧ b = j) := fun ⟨e1, e2⟩ ↦ (ne_of_lt hlt) (e1.trans e2.symm)
                  simp [hne]
              rw [hdiag0, zero_add, Finset.sum_eq_single (a, b)]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have hnot : ¬((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
                  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
                  · exact hpne (Prod.ext e1.symm e2.symm)
                  · exact lt_asymm hlt (e1 ▸ e2 ▸ hp_lt)
                simp [hnot]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hlt⟩) hm
            · have hoff0 : ∑ p ∈ pairs,
                  ((M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inr p.2))).re •
                    (if (a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1) then (-1 : ℂ) else 0) +
                   (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inr p.2))).im •
                    (if (a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1) then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun p hp ↦ by
                  have hne := ne_of_lt (Finset.mem_filter.mp hp).2
                  have hnot : ¬((a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1)) := by
                    rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;> exact hne (by omega)
                  simp [hnot]
              rw [hoff0, add_zero, Finset.sum_eq_single a]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro j _ hja; simp [Ne.symm hja]
              · intro hm; exact absurd (Finset.mem_univ a) hm
            · have hdiag0 : ∑ j : Fin r,
                  ((M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).re • (if a = j ∧ b =
                    j then (-1 : ℂ) else 0) +
                   (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr j))).im • (if a = j ∧ b =
                     j then Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  have hne : ¬(a = j ∧ b = j) := fun ⟨e1, e2⟩ ↦ (ne_of_gt hgt) (e1.trans e2.symm)
                  simp [hne]
              rw [hdiag0, zero_add, hB_swap b a, Finset.sum_eq_single (b, a)]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have hnot : ¬((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
                  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
                  · exact lt_asymm hgt (e1 ▸ e2 ▸ hp_lt)
                  · exact hpne (Prod.ext e2.symm e1.symm)
                simp [hnot]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hgt⟩) hm
        | inr b =>
            rw [hMb.2.2.1 a b]
            simp only [S_diag, S_off, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
              spGenH, spGenX, spGenY, spGenU, spGenV, spGenP, spGenQ, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply, smul_zero, add_zero, Matrix.diagonal_apply, Matrix.of_apply]
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · have hdiag0 : ∑ j : Fin r,
                (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))).im •
                  (if a = b then if a = j then -Complex.I else 0 else 0) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_lt hlt]
              rw [hdiag0, zero_add, Finset.sum_eq_single (a, b)]
              · apply Complex.ext <;> simp [Complex.real_smul]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have h1 : ¬(a = p.1 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1.symm h2.symm)
                have h2 : ¬(a = p.2 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ lt_asymm hlt (h1 ▸ h2 ▸ hp_lt)
                simp [h1, h2]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hlt⟩) hm
            · have hoff0 : ∑ p ∈ pairs,
                  ((M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inl p.2))).re •
                    (if a = p.1 ∧ a = p.2 then (1 : ℂ) else if a = p.2 ∧ a = p.1 then -1 else 0) +
                   (M (sympEquiv r (Sum.inl p.1)) (sympEquiv r (Sum.inl p.2))).im •
                    (if a = p.1 ∧ a = p.2 then -Complex.I else if a = p.2 ∧ a =
                      p.1 then -Complex.I else 0)) = 0 :=
                Finset.sum_eq_zero fun p hp ↦ by
                  have hne := ne_of_lt (Finset.mem_filter.mp hp).2
                  have h1 : ¬(a = p.1 ∧ a = p.2) := fun ⟨e1, e2⟩ ↦ hne (e1.symm.trans e2)
                  have h2 : ¬(a = p.2 ∧ a = p.1) := fun ⟨e1, e2⟩ ↦ hne (e2.symm.trans e1)
                  simp [h1, h2]
              rw [hoff0, add_zero, Finset.sum_eq_single a]
              · apply Complex.ext <;> simp [Complex.real_smul, hA_re0 a]
              · intro j _ hja; simp [Ne.symm hja]
              · intro hm; exact absurd (Finset.mem_univ a) hm
            · have hdiag0 : ∑ j : Fin r,
                (M (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl j))).im •
                  (if a = b then if a = j then -Complex.I else 0 else 0) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_gt hgt]
              rw [hdiag0, zero_add, hA_swap b a, map_neg, RingHomCompTriple.comp_apply,
                Finset.sum_eq_single (b, a)]
              · apply Complex.ext <;> simp [Complex.real_smul, ne_of_gt hgt, ne_of_lt hgt]
              · intro p hp hpne
                have hp_lt := (Finset.mem_filter.mp hp).2
                have h1 : ¬(a = p.1 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ lt_asymm hgt (h1 ▸ h2 ▸ hp_lt)
                have h2 : ¬(a = p.2 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h2.symm h1.symm)
                simp [h1, h2]
              · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hgt⟩) hm

/-- For every `r ≥ 1`, `SpGroup r` (`Sp(r) ≤ U(2r)`, Cartan series `C_r`) inhabits
`IsCompactConnectedSimpleLieGroup` with `quotientDatum = (CompactSimpleGaugeFamily.sp r
hr).toCentralQuotientDatum`. -/
def spIsCompactConnectedSimpleLieGroup (r : ℕ) (hr : 1 ≤ r) :
    IsCompactConnectedSimpleLieGroup (SpGroup r) := by
  have : ConnectedSpace (spSubgroup r) := connectedSpace_spGroup r
  have hsimple : ∀ (I : Submodule ℝ (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)),
      I ≤ lieTangent (spSubgroup r) (isClosed_spSubgroup r) →
      (∀ X ∈ lieTangent (spSubgroup r) (isClosed_spSubgroup r), ∀ Y ∈ I, X * Y - Y * X ∈ I) →
      I = ⊥ ∨ I = lieTangent (spSubgroup r) (isClosed_spSubgroup r) := by
    rw [lieTangent_spSubgroup_eq r]
    exact spLieAlgebra_ideal_dichotomy r
  exact
    { connected := connectedSpace_spGroup r
      repDim := 2 * r
      hrepDim := by omega
      carrier := spGaugeCarrier r hr
      quotientDatum := (CompactSimpleGaugeFamily.sp r hr).toCentralQuotientDatum
      hCenter_finite := by
        have hc := sp_center_card r hr
        have : Finite (Subgroup.center (SpGroup r)) := Nat.finite_of_card_ne_zero (by omega)
        exact Set.toFinite _
      hCenter_card := sp_center_card r hr
      hClosedNormal_dichotomy := fun N hN _ ↦
        closedMatrixSubgroup_normal_dichotomy (spSubgroup r) (isClosed_spSubgroup r) hsimple N hN
      hAdjointSimple :=
        closedMatrixSubgroup_adjoint_isSimpleGroup (spSubgroup r) (isClosed_spSubgroup r)
          (spGaugeCarrier r hr).not_mul_comm hsimple }

/-- Closed normal subgroup dichotomy for `SpGroup r` (`r ≥ 1`, `CS5`). -/
theorem sp_normal_dichotomy (r : ℕ) (hr : 1 ≤ r)
    (N : Subgroup (SpGroup r)) (hN : N.Normal) (hN_cl : IsClosed (N : Set (SpGroup r))) :
    N = ⊤ ∨ N ≤ Subgroup.center (SpGroup r) :=
  (spIsCompactConnectedSimpleLieGroup r hr).hClosedNormal_dichotomy N hN hN_cl

/-! ### 5b. Projective Symplectic Groups `PSpGroup r = Sp(r) ⧸ {±I_{2r}}` via `Sym²(ℂ^{2r})` -/

/-- Upper-triangular pair index `{p : Fin n × Fin n // p.1.val ≤ p.2.val}` parameterizing
  `Sym²(ℂ^n)`. -/
abbrev SymIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1.val ≤ p.2.val}

/-- Strictly upper-triangular pair index `{p : Fin n × Fin n // p.1.val < p.2.val}` parameterizing
  `Λ²(ℂ^n)`. -/
abbrev SkewIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1.val < p.2.val}

private lemma card_skewIdx_and_symIdx (n : ℕ) :
    2 * Fintype.card (SkewIdx n) + n = n * n ∧
    Fintype.card (SkewIdx n) = n * (n - 1) / 2 ∧
    Fintype.card (SymIdx n) = n * (n + 1) / 2 := by
  let ePart : SkewIdx n ⊕ SkewIdx n ⊕ Fin n ≃ Fin n × Fin n :=
    { toFun
        | Sum.inl p => p.1
        | Sum.inr (Sum.inl p) => (p.1.2, p.1.1)
        | Sum.inr (Sum.inr i) => (i, i)
      invFun q :=
        if hlt : q.1.val < q.2.val then Sum.inl ⟨q, hlt⟩
        else if hgt : q.2.val < q.1.val then Sum.inr (Sum.inl ⟨(q.2, q.1), hgt⟩)
        else Sum.inr (Sum.inr q.1)
      left_inv s := by
        rcases s with ⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩ | i
        · simp [h]
        · have hnot : ¬(b.val < a.val) := Nat.not_lt.mpr h.le
          simp [hnot, h]
        · simp
      right_inv q := by
        rcases q with ⟨a, b⟩
        dsimp only
        by_cases hlt : a.val < b.val
        · simp [hlt]
        · by_cases hgt : b.val < a.val
          · simp [hlt, hgt]
          · have hab : a = b := Fin.ext (by omega)
            subst hab; simp }
  have hsum : 2 * Fintype.card (SkewIdx n) + n = n * n := by
    have h1 := Fintype.card_congr ePart
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h1
    omega
  have hskew : Fintype.card (SkewIdx n) = n * (n - 1) / 2 := by
    cases n with
    | zero => omega
    | succ m =>
        have hm : 2 * Fintype.card (SkewIdx (m + 1)) = (m + 1) * m := by
          have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          omega
        change Fintype.card (SkewIdx (m + 1)) = (m + 1) * m / 2
        rw [← hm, Nat.mul_div_right _ (by decide : 0 < 2)]
  let eSym : SkewIdx n ⊕ Fin n ≃ SymIdx n :=
    { toFun
        | Sum.inl p => ⟨p.1, p.2.le⟩
        | Sum.inr i => ⟨(i, i), le_rfl⟩
      invFun p :=
        if h : p.1.1.val < p.1.2.val then Sum.inl ⟨p.1, h⟩ else Sum.inr p.1.1
      left_inv s := by
        rcases s with ⟨p, h⟩ | i
        · simp [h]
        · simp
      right_inv p := by
        rcases p with ⟨⟨a, b⟩, hab⟩
        dsimp only at hab ⊢
        by_cases hlt : a.val < b.val
        · simp [hlt]
        · have heq : a = b := Fin.ext (by omega)
          subst heq; simp }
  have hsym : Fintype.card (SymIdx n) = n * (n + 1) / 2 := by
    have h2 := Fintype.card_congr eSym
    rw [Fintype.card_sum, Fintype.card_fin] at h2
    have h2m : 2 * Fintype.card (SymIdx n) = n * (n + 1) := by
      have : n * (n + 1) = n * n + n := by ring
      omega
    rw [← h2m, Nat.mul_div_right _ (by decide : 0 < 2)]
  exact ⟨hsum, hskew, hsym⟩

def symIdxEquivSp (r : ℕ) : SymIdx (2 * r) ≃ Fin (r * (2 * r + 1)) :=
  Fintype.equivFinOfCardEq (by
    rw [(card_skewIdx_and_symIdx (2 * r)).2.2]
    have hmul : (2 * r) * (2 * r + 1) = 2 * (r * (2 * r + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)])

/-- Orthonormal basis matrices of `{S : M_{2r}(ℂ) | Sᵀ = S}` indexed by `SymIdx (2 * r)`. -/
def symBasisSp {r : ℕ} (p : SymIdx (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  if p.1.1 = p.1.2 then
    Matrix.of fun x y ↦ if x = p.1.1 ∧ y = p.1.1 then 1 else 0
  else
    ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.of fun x y ↦ if (x = p.1.1 ∧ y = p.1.2) ∨ (x = p.1.2 ∧ y = p.1.1) then 1 else 0

/-- Coordinate extraction `{S | Sᵀ = S} → (SymIdx (2 * r) → ℂ)` dual to `symBasisSp`. -/
def symCoordsSp {r : ℕ} (S : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (p : SymIdx (2 * r)) : ℂ :=
  if p.1.1 = p.1.2 then S p.1.1 p.1.1
  else ((Real.sqrt 2 : ℝ) : ℂ) * S p.1.1 p.1.2

private lemma symBasisSp_expansion {r : ℕ} {S : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ} (hS : Sᵀ =
  S) :
    S = ∑ p : SymIdx (2 * r), symCoordsSp S p • symBasisSp p := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    have hr : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr (by
      norm_num)).ne'
    exact_mod_cast hr
  ext x y
  rw [Matrix.sum_apply]
  rcases le_total x.val y.val with hxy | hyx
  · let p₀ : SymIdx (2 * r) := ⟨(x, y), hxy⟩
    rw [Finset.sum_eq_single p₀]
    · unfold symCoordsSp symBasisSp
      dsimp only [p₀]
      by_cases heq : x = y
      · subst heq; simp
      · rw [ite_eq_right heq, ite_eq_right heq]
        simp only [Matrix.smul_apply, Matrix.of_apply, and_self, true_or, ↓reduceIte,
          smul_eq_mul, mul_one]
        calc S x y = (((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * S x y := by
               rw [hs2, one_mul]
          _ = _ := by ring
    · intro p _ hpne
      unfold symCoordsSp symBasisSp
      by_cases hd : p.1.1 = p.1.2
      · rw [ite_eq_left hd, ite_eq_left hd]
        have hnot : ¬(x = p.1.1 ∧ y = p.1.1) := fun ⟨e1, e2⟩ ↦
          hpne (Subtype.ext (Prod.ext e1.symm (hd.symm.trans e2.symm)))
        simp [hnot]
      · rw [ite_eq_right hd, ite_eq_right hd]
        have hnot : ¬((x = p.1.1 ∧ y = p.1.2) ∨ (x = p.1.2 ∧ y = p.1.1)) := by
          rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
          · exact hpne (Subtype.ext (Prod.ext e1.symm e2.symm))
          · have hle : p.1.1.val ≤ p.1.2.val := p.2
            rw [← e2, ← e1] at hle
            have hxeq : x = y := Fin.ext (le_antisymm hxy hle)
            exact hd ((e1.symm.trans (hxeq.trans e2)).symm)
        simp only [Matrix.smul_apply, Matrix.of_apply, hnot, ↓reduceIte, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  · let p₀ : SymIdx (2 * r) := ⟨(y, x), hyx⟩
    have hSxy : S x y = S y x := congrFun (congrFun hS y) x
    rw [hSxy, Finset.sum_eq_single p₀]
    · unfold symCoordsSp symBasisSp
      dsimp only [p₀]
      by_cases heq : y = x
      · subst heq; simp
      · rw [ite_eq_right heq, ite_eq_right heq]
        simp only [Matrix.smul_apply, Matrix.of_apply, and_self, or_true, ↓reduceIte,
          smul_eq_mul, mul_one]
        calc S y x = (((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * S y x := by
               rw [hs2, one_mul]
          _ = _ := by ring
    · intro p _ hpne
      unfold symCoordsSp symBasisSp
      by_cases hd : p.1.1 = p.1.2
      · rw [ite_eq_left hd, ite_eq_left hd]
        have hnot : ¬(x = p.1.1 ∧ y = p.1.1) := fun ⟨e1, e2⟩ ↦
          hpne (Subtype.ext (Prod.ext e2.symm (hd.symm.trans e1.symm)))
        simp [hnot]
      · rw [ite_eq_right hd, ite_eq_right hd]
        have hnot : ¬((x = p.1.1 ∧ y = p.1.2) ∨ (x = p.1.2 ∧ y = p.1.1)) := by
          rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
          · have hle : p.1.1.val ≤ p.1.2.val := p.2
            rw [← e1, ← e2] at hle
            have hyeq : y = x := Fin.ext (le_antisymm hyx hle)
            exact hd (e1.symm.trans (hyeq.symm.trans e2))
          · exact hpne (Subtype.ext (Prod.ext e2.symm e1.symm))
        simp only [Matrix.smul_apply, Matrix.of_apply, hnot, ↓reduceIte, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ p₀) hm

private lemma symCoordsSp_basis {r : ℕ} (p q : SymIdx (2 * r)) :
    symCoordsSp (symBasisSp q) p = if p = q then 1 else 0 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    have hr : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr (by
      norm_num)).ne'
    exact_mod_cast hr
  unfold symCoordsSp symBasisSp
  by_cases hp : p.1.1 = p.1.2 <;> by_cases hq : q.1.1 = q.1.2
  · rw [ite_eq_left hp, ite_eq_left hq]
    simp only [Matrix.of_apply, and_self]
    by_cases heq : p.1.1 = q.1.1
    · have hpq : p = q := Subtype.ext (Prod.ext heq (hp.symm.trans (heq.trans hq)))
      simp [hpq]
    · have hpq : p ≠ q := fun h ↦ heq (congrArg (fun z : SymIdx _ ↦ z.1.1) h)
      simp [heq, hpq]
  · rw [ite_eq_left hp, ite_eq_right hq]
    have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
    have hnot : ¬((p.1.1 = q.1.1 ∧ p.1.1 = q.1.2) ∨ (p.1.1 = q.1.2 ∧ p.1.1 = q.1.1)) := by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact hq (e1.symm.trans e2)
      · exact hq (e2.symm.trans e1)
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hpq, hnot, ↓reduceIte, mul_zero]
  · rw [ite_eq_right hp, ite_eq_left hq]
    have hpq : p ≠ q := fun h ↦ hp (h ▸ hq)
    have hnot : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.1) := fun ⟨e1, e2⟩ ↦ hp (e1.trans e2.symm)
    simp only [Matrix.of_apply, hpq, hnot, ↓reduceIte, mul_zero]
  · rw [ite_eq_right hp, ite_eq_right hq]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, true_or, ↓reduceIte, mul_one]
      exact hs2
    · have hnot : ¬((p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1)) := by
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact hpq (Subtype.ext (Prod.ext e1 e2))
        · have h1 : p.1.1.val ≤ p.1.2.val := p.2
          have h2 : q.1.1.val ≤ q.1.2.val := q.2
          rw [e1, e2] at h1
          exact hq (Fin.ext (le_antisymm h2 h1))
      simp [hpq, hnot]

private lemma symCoordsSp_parseval {r : ℕ} {A B : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ p : SymIdx (2 * r), star (symCoordsSp A p) * symCoordsSp B p = Matrix.trace (Aᴴ * B) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have htr : Matrix.trace (Aᴴ * B) = ∑ x : Fin (2 * r), ∑ y : Fin (2 * r), star (A x y) * B x y :=
    by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [htr, ← Fintype.sum_prod_type']
  let ePart : SkewIdx (2 * r) ⊕ SkewIdx (2 * r) ⊕ Fin (2 * r) ≃ Fin (2 * r) × Fin (2 * r) :=
    { toFun
        | Sum.inl p => p.1
        | Sum.inr (Sum.inl p) => (p.1.2, p.1.1)
        | Sum.inr (Sum.inr i) => (i, i)
      invFun q :=
        if hlt : q.1.val < q.2.val then Sum.inl ⟨q, hlt⟩
        else if hgt : q.2.val < q.1.val then Sum.inr (Sum.inl ⟨(q.2, q.1), hgt⟩)
        else Sum.inr (Sum.inr q.1)
      left_inv s := by
        rcases s with ⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩ | i
        · simp [h]
        · have hnot : ¬(b.val < a.val) := Nat.not_lt.mpr h.le; simp [hnot, h]
        · simp
      right_inv q := by
        rcases q with ⟨a, b⟩; dsimp only
        by_cases hlt : a.val < b.val
        · simp [hlt]
        · by_cases hgt : b.val < a.val
          · simp [hlt, hgt]
          · have hab : a = b := Fin.ext (by omega); subst hab; simp }
  let eSym : SkewIdx (2 * r) ⊕ Fin (2 * r) ≃ SymIdx (2 * r) :=
    { toFun
        | Sum.inl p => ⟨p.1, p.2.le⟩
        | Sum.inr i => ⟨(i, i), le_rfl⟩
      invFun p := if h : p.1.1.val < p.1.2.val then Sum.inl ⟨p.1, h⟩ else Sum.inr p.1.1
      left_inv s := by
        rcases s with ⟨p, h⟩ | i
        · simp [h]
        · simp
      right_inv p := by
        rcases p with ⟨⟨a, b⟩, hab⟩
        dsimp only at hab ⊢
        by_cases hlt : a.val < b.val
        · simp [hlt]
        · have heq : a = b := Fin.ext (by omega); subst heq; simp }
  rw [← eSym.sum_comp, ← ePart.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hdiag : ∑ x : Fin (2 * r), star (symCoordsSp A (eSym (Sum.inr x))) *
    symCoordsSp B (eSym (Sum.inr x)) =
      ∑ x : Fin (2 * r), star (A (ePart (Sum.inr (Sum.inr x))).1 (ePart (Sum.inr (Sum.inr x))).2) *
        B (ePart (Sum.inr (Sum.inr x))).1 (ePart (Sum.inr (Sum.inr x))).2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_; simp [eSym, ePart, symCoordsSp]
  have hoff : ∑ p : SkewIdx (2 * r), star (symCoordsSp A (eSym (Sum.inl p))) *
    symCoordsSp B (eSym (Sum.inl p)) =
      (∑ p : SkewIdx (2 * r), star (A (ePart (Sum.inl p)).1 (ePart (Sum.inl p)).2) *
        B (ePart (Sum.inl p)).1 (ePart (Sum.inl p)).2) +
      (∑ p : SkewIdx (2 * r),
        star (A (ePart (Sum.inr (Sum.inl p))).1 (ePart (Sum.inr (Sum.inl p))).2) *
        B (ePart (Sum.inr (Sum.inl p))).1 (ePart (Sum.inr (Sum.inl p))).2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hne : p.1.1 ≠ p.1.2 := fun h ↦ (ne_of_lt p.2) (congrArg Fin.val h)
    have hAsym : A p.1.2 p.1.1 = A p.1.1 p.1.2 := congrFun (congrFun hA p.1.1) p.1.2
    have hBsym : B p.1.2 p.1.1 = B p.1.1 p.1.2 := congrFun (congrFun hB p.1.1) p.1.2
    dsimp [eSym, ePart, symCoordsSp]
    rw [ite_eq_right hne, ite_eq_right hne, hAsym, hBsym]
    simp only [map_mul, Complex.conj_ofReal]
    calc (((Real.sqrt 2 : ℝ) : ℂ) * conj (A p.1.1 p.1.2)) * (((Real.sqrt 2 : ℝ) : ℂ) *
           B p.1.1 p.1.2)
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * (conj (A p.1.1 p.1.2) *
          B p.1.1 p.1.2) := by ring
      _ = 2 * (conj (A p.1.1 p.1.2) * B p.1.1 p.1.2) := by rw [hs2]
      _ = _ := by ring
  rw [hdiag, hoff, add_assoc]

/-- Symmetric-square continuous unitary representation `spSymRep r : ContUnitaryRep (SpGroup r) (r *
  (2 * r + 1))`
acting on `{S : M_{2r}(ℂ) | Sᵀ = S}` via `S ↦ u * S * uᵀ`. -/
def spSymRep (r : ℕ) : ContUnitaryRep (SpGroup r) (r * (2 * r + 1)) where
  ρ u := Matrix.of fun i j ↦
    symCoordsSp (u.1.1 * symBasisSp ((symIdxEquivSp r).symm j) * u.1.1ᵀ) ((symIdxEquivSp r).symm i)
  ρ_one := by
    ext i j; simp only [Matrix.of_apply]
    change symCoordsSp (1 * symBasisSp _ * (1 : Matrix _ _ ℂ)ᵀ) _ = _
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, symCoordsSp_basis]
    simp [Matrix.one_apply]
  ρ_mul u v := by
    have hsym_b : ∀ p : SymIdx (2 * r), (symBasisSp p)ᵀ = symBasisSp p := fun p ↦ by
      dsimp [symBasisSp]; split_ifs with h
      · ext x y; simp [Matrix.transpose_apply, and_comm]
      · ext x y; simp [Matrix.transpose_apply, and_comm, or_comm]
    have hlin_add : ∀ (A B : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (p : SymIdx (2 * r)),
        symCoordsSp (A + B) p = symCoordsSp A p + symCoordsSp B p := fun A B p ↦ by
      dsimp [symCoordsSp]; split_ifs <;> simp [mul_add]
    have hlin_smul : ∀ (c : ℂ) (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (p : SymIdx (2 * r)),
        symCoordsSp (c • A) p = c * symCoordsSp A p := fun c A p ↦ by
      dsimp [symCoordsSp]; split_ifs <;> simp [mul_left_comm]
    have hlin_sum : ∀ (f : SymIdx (2 * r) → Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (p : SymIdx (2 *
      r)),
        symCoordsSp (∑ k : SymIdx (2 * r), f k) p = ∑ k : SymIdx (2 * r), symCoordsSp (f k) p :=
          fun f p ↦ by
      classical
      have hs : ∀ s : Finset (SymIdx (2 * r)), symCoordsSp (∑ k ∈ s, f k) p = ∑ k ∈ s,
        symCoordsSp (f k) p := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => dsimp [symCoordsSp]; split_ifs <;> simp
        | insert a s ha ih => rw [Finset.sum_insert ha, hlin_add, ih, Finset.sum_insert ha]
      exact hs Finset.univ
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    let Mv := v.1.1 * symBasisSp ((symIdxEquivSp r).symm j) * v.1.1ᵀ
    have hMv_sym : Mvᵀ = Mv := by
      dsimp [Mv]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hsym_b, Matrix.mul_assoc]
    have hexp := symBasisSp_expansion hMv_sym
    have huv : (u * v).1.1 * symBasisSp ((symIdxEquivSp r).symm j) * (u * v).1.1ᵀ =
        u.1.1 * Mv * u.1.1ᵀ := by
      change (u.1.1 * v.1.1) * _ * (u.1.1 * v.1.1)ᵀ = _
      rw [Matrix.transpose_mul]; simp only [Mv, Matrix.mul_assoc]
    rw [huv, hexp, Matrix.mul_sum, Matrix.sum_mul,
      hlin_sum (fun p ↦ u.1.1 * (symCoordsSp Mv p • symBasisSp p) * u.1.1ᵀ),
      ← (symIdxEquivSp r).symm.sum_comp (fun p ↦
        symCoordsSp (u.1.1 * (symCoordsSp Mv p • symBasisSp p) *
          u.1.1ᵀ) ((symIdxEquivSp r).symm i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hlin_smul, mul_comm]
  ρ_unitary u := by
    have hsym_b : ∀ p : SymIdx (2 * r), (symBasisSp p)ᵀ = symBasisSp p := fun p ↦ by
      dsimp [symBasisSp]; split_ifs with h
      · ext x y; simp [Matrix.transpose_apply, and_comm]
      · ext x y; simp [Matrix.transpose_apply, and_comm, or_comm]
    -- Show `(ρ u)ᴴ * (ρ u) = 1`, then invoke finite-dimensional right inverse!
    let M : Matrix (Fin (r * (2 * r + 1))) (Fin (r * (2 * r + 1))) ℂ :=
      Matrix.of fun i j ↦
        symCoordsSp (u.1.1 * symBasisSp ((symIdxEquivSp r).symm j) *
          u.1.1ᵀ) ((symIdxEquivSp r).symm i)
    suffices hL : Mᴴ * M = 1 from mul_eq_one_comm.mp hL
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [(symIdxEquivSp r).symm.sum_comp (fun p ↦
      star (symCoordsSp (u.1.1 * symBasisSp ((symIdxEquivSp r).symm i) * u.1.1ᵀ) p) *
      symCoordsSp (u.1.1 * symBasisSp ((symIdxEquivSp r).symm j) * u.1.1ᵀ) p)]
    let A := u.1.1 * symBasisSp ((symIdxEquivSp r).symm i) * u.1.1ᵀ
    let B := u.1.1 * symBasisSp ((symIdxEquivSp r).symm j) * u.1.1ᵀ
    have hA_sym : Aᵀ = A := by
      dsimp [A]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_b,
        Matrix.mul_assoc]
    have hB_sym : Bᵀ = B := by
      dsimp [B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_b,
        Matrix.mul_assoc]
    change ∑ p : SymIdx (2 * r), star (symCoordsSp A p) * symCoordsSp B p = _
    rw [symCoordsSp_parseval hA_sym hB_sym]
    -- `trace (Aᴴ * B) = trace ((symBasisSp _)ᴴ * symBasisSp _)`!
    have huL : u.1.1ᴴ * u.1.1 = 1 := (Unitary.mem_iff.mp u.1.2).1
    have huT : u.1.1ᵀ * (u.1.1ᵀ)ᴴ = 1 := by
      have hm := congrArg Matrix.transpose huL
      ext x y; have hxy := congrFun (congrFun hm x) y
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.one_apply,
        mul_comm, eq_comm] using hxy
    have htr_inv : Matrix.trace (Aᴴ * B) =
        Matrix.trace ((symBasisSp ((symIdxEquivSp r).symm i))ᴴ *
          symBasisSp ((symIdxEquivSp r).symm j)) := by
      dsimp [A, B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc Matrix.trace (((u.1.1ᵀ)ᴴ * ((symBasisSp ((symIdxEquivSp r).symm i))ᴴ * u.1.1ᴴ)) *
              (u.1.1 * symBasisSp ((symIdxEquivSp r).symm j) * u.1.1ᵀ))
          = Matrix.trace ((u.1.1ᵀ)ᴴ * (symBasisSp ((symIdxEquivSp r).symm i))ᴴ * (u.1.1ᴴ * u.1.1) *
              symBasisSp ((symIdxEquivSp r).symm j) * u.1.1ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((u.1.1ᵀ)ᴴ * ((symBasisSp ((symIdxEquivSp r).symm i))ᴴ *
              symBasisSp ((symIdxEquivSp r).symm j) * u.1.1ᵀ)) := by
                rw [huL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((symBasisSp ((symIdxEquivSp r).symm i))ᴴ *
              symBasisSp ((symIdxEquivSp r).symm j)) * (u.1.1ᵀ * (u.1.1ᵀ)ᴴ)) := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [huT, Matrix.mul_one]
    rw [htr_inv, ← symCoordsSp_parseval (hsym_b _) (hsym_b _)]
    rw [Finset.sum_eq_single ((symIdxEquivSp r).symm i)]
    · rw [symCoordsSp_basis, ite_eq_left rfl, star_one, one_mul, symCoordsSp_basis]
      simp [(symIdxEquivSp r).symm.injective.eq_iff]
    · intro p _ hpi; rw [symCoordsSp_basis, ite_eq_right hpi, star_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ρ_cont i j := by
    have hcu : Continuous (fun u : SpGroup r ↦ (u.1.1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hcT : Continuous (fun u : SpGroup r ↦ u.1.1ᵀ) :=
      continuous_pi fun x ↦ continuous_pi fun y ↦
        (continuous_apply x).comp ((continuous_apply y).comp hcu)
    have hact : Continuous (fun u : SpGroup r ↦ u.1.1 * symBasisSp ((symIdxEquivSp r).symm j) *
      u.1.1ᵀ) :=
      (hcu.mul continuous_const).mul hcT
    dsimp [symCoordsSp]
    split_ifs
    · exact (continuous_apply _).comp ((continuous_apply _).comp hact)
    · exact continuous_const.mul ((continuous_apply _).comp ((continuous_apply _).comp hact))

private abbrev spDiagUnit {r : ℕ} (x : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.of fun p q ↦ if p = x ∧ q = x then 1 else 0

private abbrev spSymPair {r : ℕ} (x y : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.of fun p q ↦ if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then 1 else 0

private lemma spSym_align_offDiag {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    {S₀ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ} (hS₀_in : inMW S₀)
    (hd : ∀ x : Fin (2 * r), S₀ x x = 0) {x y : Fin (2 * r)} (hxy_ne : S₀ x y ≠ 0)
    (hij : (match (sympEquiv r).symm x with | Sum.inl i => i | Sum.inr i => i) ≠
      (match (sympEquiv r).symm y with | Sum.inl i => i | Sum.inr i => i)) :
    ∃ S' : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ, inMW S' ∧
      S' (sympEquiv r (Sum.inl (match (sympEquiv r).symm x with | Sum.inl i => i | Sum.inr i => i)))
        (sympEquiv r (Sum.inl
          (match (sympEquiv r).symm x with | Sum.inl i => i | Sum.inr i => i))) = 0 ∧
      S' (sympEquiv r (Sum.inl (match (sympEquiv r).symm y with | Sum.inl i => i | Sum.inr i => i)))
        (sympEquiv r (Sum.inl
          (match (sympEquiv r).symm y with | Sum.inl i => i | Sum.inr i => i))) = 0 ∧
      S' (sympEquiv r (Sum.inl (match (sympEquiv r).symm x with | Sum.inl i => i | Sum.inr i => i)))
        (sympEquiv r (Sum.inl
          (match (sympEquiv r).symm y with | Sum.inl i => i | Sum.inr i => i))) ≠ 0 := by
  let uSwap : SU2Group := su2OfPair 0 1 (by simp)
  let iₓ : Fin r := match (sympEquiv r).symm x with | Sum.inl i => i | Sum.inr i => i
  let iᵧ : Fin r := match (sympEquiv r).symm y with | Sum.inl i => i | Sum.inr i => i
  let gx : SpGroup r := match (sympEquiv r).symm x with
    | Sum.inl _ => 1
    | Sum.inr i => embedSU2InSpPair r i uSwap
  let gy : SpGroup r := match (sympEquiv r).symm y with
    | Sum.inl _ => 1
    | Sum.inr i => embedSU2InSpPair r i uSwap
  let S' := (gy * gx).1.1 * S₀ * (gy * gx).1.1ᵀ
  have hS'_in : inMW S' := hm_act (gy * gx) hS₀_in
  -- Evaluate `S' (inl iₓ) (inl iᵧ) = ± S₀ x y ≠ 0` AND `S'` diagonal on `{inl iₓ, inl iᵧ}`!
  have hgx_row : ∀ (i : Fin r) (z : Fin (2 * r)),
      (match (sympEquiv r).symm z with | Sum.inl j => j | Sum.inr j => j) = i →
      (∀ q, (if (sympEquiv r).symm z =
        Sum.inl i then (1 : SpGroup r) else embedSU2InSpPair r i uSwap).1.1
          (sympEquiv r (Sum.inl i)) q =
        if q = z then (if (sympEquiv r).symm z = Sum.inl i then 1 else -1) else 0) := by
    intro i z hzi q
    cases hzs : (sympEquiv r).symm z with
    | inl j =>
        rw [hzs] at hzi; subst hzi
        have hzeq : z = sympEquiv r (Sum.inl j) :=
          (sympEquiv r).symm.injective (hzs.trans (Equiv.symm_apply_apply _ _).symm)
        subst hzeq; simp [Matrix.one_apply, eq_comm]
    | inr j =>
        rw [hzs] at hzi; subst hzi
        have hzeq : z = sympEquiv r (Sum.inr j) :=
          (sympEquiv r).symm.injective (hzs.trans (Equiv.symm_apply_apply _ _).symm)
        subst hzeq
        simp only [reduceCtorEq, ↓reduceIte, embedSU2InSpPair,
          embedMat2x2_apply, uSwap, su2OfPair]
        by_cases hq1 : q = sympEquiv r (Sum.inl j)
        · subst hq1; simp [(sympEquiv r).injective.ne Sum.inl_ne_inr]
        · by_cases hq2 : q = sympEquiv r (Sum.inr j)
          · subst hq2; simp
          · simp [hq1, hq2]
  -- Note `gy` fixes `inl iₓ` (since `iₓ ≠ iᵧ`) and `gx` fixes `y` (since `y` is in pair `iᵧ
  -- ≠ iₓ`)!
  have hgy_ix : ∀ q, gy.1.1 (sympEquiv r (Sum.inl iₓ)) q = if q =
    sympEquiv r (Sum.inl iₓ) then 1 else 0 := by
    intro q; dsimp [gy]
    cases hys : (sympEquiv r).symm y with
    | inl j => simp [Matrix.one_apply, eq_comm]
    | inr j =>
        have hj_eq : j = iᵧ := by dsimp [iᵧ]; rw [hys]
        subst hj_eq
        dsimp [embedSU2InSpPair]; rw [embedMat2x2_apply]
        have hne1 : sympEquiv r (Sum.inl iₓ) ≠ sympEquiv r (Sum.inl iᵧ) :=
          (sympEquiv r).injective.ne (fun h ↦ hij (Sum.inl.inj h))
        have hne2 : sympEquiv r (Sum.inl iₓ) ≠ sympEquiv r (Sum.inr iᵧ) :=
          (sympEquiv r).injective.ne Sum.inl_ne_inr
        simp [hne1, hne2, eq_comm]
  have hgx_q_iy : ∀ q, gx.1.1 y q = if q = y then 1 else 0 := by
    intro q; dsimp [gx]
    cases hxs : (sympEquiv r).symm x with
    | inl j => simp [Matrix.one_apply, eq_comm]
    | inr j =>
        have hj_eq : j = iₓ := by dsimp [iₓ]; rw [hxs]
        subst hj_eq
        dsimp [embedSU2InSpPair]; rw [embedMat2x2_apply]
        have hy1 : y ≠ sympEquiv r (Sum.inl iₓ) := fun h ↦ hij (by
          rw [h, Equiv.symm_apply_apply])
        have hy2 : y ≠ sympEquiv r (Sum.inr iₓ) := fun h ↦ hij (by
          rw [h, Equiv.symm_apply_apply])
        simp [hy1, hy2, eq_comm]
  have hprod_ix : ∀ q, (gy * gx).1.1 (sympEquiv r (Sum.inl iₓ)) q =
      if q = x then (if (sympEquiv r).symm x = Sum.inl iₓ then 1 else -1) else 0 := by
    intro q
    change (gy.1.1 * gx.1.1) _ q = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl iₓ))]
    · rw [hgy_ix, ite_eq_left rfl, one_mul]
      have hgx_eq : gx = if (sympEquiv r).symm x =
        Sum.inl iₓ then 1 else embedSU2InSpPair r iₓ uSwap := by
        cases hxs : (sympEquiv r).symm x <;> simp [gx, iₓ, hxs]
      rw [hgx_eq]; exact hgx_row iₓ x rfl q
    · intro k _ hk; rw [hgy_ix, ite_eq_right hk, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hprod_iy : ∀ q, (gy * gx).1.1 (sympEquiv r (Sum.inl iᵧ)) q =
      if q = y then (if (sympEquiv r).symm y = Sum.inl iᵧ then 1 else -1) else 0 := by
    intro q
    change (gy.1.1 * gx.1.1) _ q = _
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · have hgy_eq : gy = if (sympEquiv r).symm y =
        Sum.inl iᵧ then 1 else embedSU2InSpPair r iᵧ uSwap := by
        cases hys : (sympEquiv r).symm y <;> simp [gy, iᵧ, hys]
      rw [hgy_eq, hgx_row iᵧ y rfl y, ite_eq_left rfl, hgx_q_iy q]
      split_ifs <;> simp
    · intro k _ hky
      have hgy_eq : gy = if (sympEquiv r).symm y =
        Sum.inl iᵧ then 1 else embedSU2InSpPair r iᵧ uSwap := by
        cases hys : (sympEquiv r).symm y <;> simp [gy, iᵧ, hys]
      rw [hgy_eq, hgx_row iᵧ y rfl k, ite_eq_right hky, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hS'_xx : S' (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inl iₓ)) = 0 := by
    change ((gy * gx).1.1 * S₀ * (gy * gx).1.1ᵀ) _ _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.transpose_apply, hprod_ix x, ite_eq_left rfl, Matrix.mul_apply,
        Finset.sum_eq_single x]
      · rw [hprod_ix x, hd x]; simp
      · intro k _ hk; rw [hprod_ix k, ite_eq_right hk, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; rw [Matrix.transpose_apply, hprod_ix k, ite_eq_right hk, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hS'_yy : S' (sympEquiv r (Sum.inl iᵧ)) (sympEquiv r (Sum.inl iᵧ)) = 0 := by
    change ((gy * gx).1.1 * S₀ * (gy * gx).1.1ᵀ) _ _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [Matrix.transpose_apply, hprod_iy y, ite_eq_left rfl, Matrix.mul_apply,
        Finset.sum_eq_single y]
      · rw [hprod_iy y, hd y]; simp
      · intro k _ hk; rw [hprod_iy k, ite_eq_right hk, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; rw [Matrix.transpose_apply, hprod_iy k, ite_eq_right hk, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hS'_xy : S' (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inl iᵧ)) ≠ 0 := by
    have heval : S' (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inl iᵧ)) =
        (if (sympEquiv r).symm x = Sum.inl iₓ then (1 : ℂ) else -1) *
        S₀ x y *
        (if (sympEquiv r).symm y = Sum.inl iᵧ then (1 : ℂ) else -1) := by
      change ((gy * gx).1.1 * S₀ * (gy * gx).1.1ᵀ) _ _ = _
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.transpose_apply, hprod_iy y, ite_eq_left rfl, Matrix.mul_apply,
          Finset.sum_eq_single x]
        · rw [hprod_ix x, ite_eq_left rfl]
        · intro k _ hk; rw [hprod_ix k, ite_eq_right hk, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; rw [Matrix.transpose_apply, hprod_iy k, ite_eq_right hk, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [heval]
    refine mul_ne_zero (mul_ne_zero (by
      split_ifs <;> norm_num) hxy_ne) (by split_ifs <;> norm_num)
  exact ⟨S', hS'_in, hS'_xx, hS'_yy, hS'_xy⟩

private lemma spSym_rot_diffPair {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_sym : ∀ {S}, inMW S → Sᵀ = S)
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    {iₓ iᵧ : Fin r} (hij : iₓ ≠ iᵧ)
    {S' : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ} (hS'_in : inMW S')
    (hS'_xx : S' (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inl iₓ)) = 0)
    (hS'_yy : S' (sympEquiv r (Sum.inl iᵧ)) (sympEquiv r (Sum.inl iᵧ)) = 0)
    (hS'_xy : S' (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inl iᵧ)) ≠ 0) :
    ∃ (i₁ : Fin r) (S₁ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ),
      inMW S₁ ∧ S₁ (sympEquiv r (Sum.inl i₁)) (sympEquiv r (Sum.inl i₁)) ≠ 0 := by
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  let uRot : SU2Group := su2OfPair (s2inv : ℂ) (s2inv : ℂ) (by
    rw [Complex.normSq_ofReal]; linarith [hs2_sq])
  let i_min : Fin r := if iₓ < iᵧ then iₓ else iᵧ
  let i_max : Fin r := if iₓ < iᵧ then iᵧ else iₓ
  have hlt_mm : i_min < i_max := by
    dsimp [i_min, i_max]; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hij)
  let g_su : SpGroup r := embedSUNInSp r (embedSU2InSUN i_min i_max hlt_mm uRot)
  refine ⟨i_min, g_su.1.1 * S' * g_su.1.1ᵀ, hm_act g_su hS'_in, ?_⟩
  have hrow_su : ∀ q, g_su.1.1 (sympEquiv r (Sum.inl i_min)) q =
      if q = sympEquiv r (Sum.inl i_min) then (s2inv : ℂ)
      else if q = sympEquiv r (Sum.inl i_max) then -(s2inv : ℂ) else 0 := fun q ↦ by
    simp only [g_su, embedSUNInSp, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases hqs : (sympEquiv r).symm q with
    | inl k =>
        have hq_eq : q = sympEquiv r (Sum.inl k) :=
          (sympEquiv r).symm.injective (hqs.trans (Equiv.symm_apply_apply _ _).symm)
        rw [hq_eq]
        simp only [Matrix.fromBlocks_apply₁₁, embedSU2InSUN_val, embedMat2x2_apply,
          (sympEquiv r).injective.eq_iff, Sum.inl.injEq, ↓reduceIte, uRot, su2OfPair]
        by_cases hk1 : k = i_min
        · subst hk1; simp
        · by_cases hk2 : k = i_max
          · subst hk2; simp [hk1]
          · simp [hk1, hk2]
    | inr k =>
        have h1 : q ≠ sympEquiv r (Sum.inl i_min) := fun h ↦
          Sum.inr_ne_inl (hqs.symm.trans (h ▸ Equiv.symm_apply_apply _ _))
        have h2 : q ≠ sympEquiv r (Sum.inl i_max) := fun h ↦
          Sum.inr_ne_inl (hqs.symm.trans (h ▸ Equiv.symm_apply_apply _ _))
        simp [h1, h2]
  let am := sympEquiv r (Sum.inl i_min)
  let bm := sympEquiv r (Sum.inl i_max)
  have habm : am ≠ bm := (sympEquiv r).injective.ne (fun h ↦ hlt_mm.ne (Sum.inl.inj h))
  have hS'_am : S' am am = 0 := by
    dsimp only [am, i_min]
    split_ifs
    · exact hS'_xx
    · exact hS'_yy
  have hS'_bm : S' bm bm = 0 := by
    dsimp only [bm, i_max]
    split_ifs
    · exact hS'_yy
    · exact hS'_xx
  have hS'_abm : S' am bm ≠ 0 := by
    dsimp only [am, bm, i_min, i_max]
    split_ifs with hlt
    · exact hS'_xy
    · have hsym : S' (sympEquiv r (Sum.inl iᵧ)) (sympEquiv r (Sum.inl iₓ)) =
          S' (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inl iᵧ)) :=
        congrFun (congrFun (hm_sym hS'_in) (sympEquiv r (Sum.inl iₓ))) (sympEquiv r (Sum.inl iᵧ))
      rw [hsym]; exact hS'_xy
  have heval : (g_su.1.1 * S' * g_su.1.1ᵀ) am am = -S' am bm := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ am),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨habm.symm, Finset.mem_univ bm⟩)]
    have hr0 : ∑ k ∈ (Finset.univ.erase am).erase bm, (g_su.1.1 * S') am k *
      g_su.1.1ᵀ k am = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Matrix.transpose_apply, hrow_su]
        have hk1 : k ≠ bm := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ am := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        dsimp [am, bm] at hk1 hk2
        simp [hk1, hk2]
    rw [hr0, add_zero]
    have hma : (g_su.1.1 * S') am am = -(s2inv : ℂ) * S' bm am := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ am),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨habm.symm, Finset.mem_univ bm⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase am).erase bm, g_su.1.1 am k * S' k am = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hrow_su]
          have hk1 : k ≠ bm := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ am := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp [am, bm] at hk1 hk2
          simp [hk1, hk2]
      rw [h0, add_zero, hrow_su, hrow_su, hS'_am]; simp [am, bm, habm.symm]
    have hmb : (g_su.1.1 * S') am bm = (s2inv : ℂ) * S' am bm := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ am),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨habm.symm, Finset.mem_univ bm⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase am).erase bm, g_su.1.1 am k * S' k bm = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hrow_su]
          have hk1 : k ≠ bm := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ am := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp [am, bm] at hk1 hk2
          simp [hk1, hk2]
      rw [h0, add_zero, hrow_su, hrow_su, hS'_bm]; simp [am, bm, habm.symm]
    have hba : S' bm am = S' am bm := congrFun (congrFun (hm_sym hS'_in) am) bm
    rw [hma, hmb, Matrix.transpose_apply, Matrix.transpose_apply, hrow_su, hrow_su, hba]
    simp only [am, bm, ↓reduceIte, habm.symm]
    have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
      calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) :=
             (Complex.ofReal_mul _ _).symm
        _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
    linear_combination -2 * S' am bm * hc2
  change (g_su.1.1 * S' * g_su.1.1ᵀ) am am ≠ 0
  rw [heval, neg_ne_zero]; exact hS'_abm

private lemma spSym_exists_diag {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_sym : ∀ {S}, inMW S → Sᵀ = S)
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    {S₀ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ} (hS₀_in : inMW S₀) (hS₀_ne : S₀ ≠ 0) :
    ∃ (i₁ : Fin r) (S₁ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ),
      inMW S₁ ∧ S₁ (sympEquiv r (Sum.inl i₁)) (sympEquiv r (Sum.inl i₁)) ≠ 0 := by
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  let uRot : SU2Group := su2OfPair (s2inv : ℂ) (s2inv : ℂ) (by
    rw [Complex.normSq_ofReal]; linarith [hs2_sq])
  let uSwap : SU2Group := su2OfPair 0 1 (by simp)
  by_cases hd : ∃ x : Fin (2 * r), S₀ x x ≠ 0
  · rcases hd with ⟨x, hx⟩
    cases hxs : (sympEquiv r).symm x with
    | inl i₁ =>
        have hxeq : x = sympEquiv r (Sum.inl i₁) :=
          (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
        exact ⟨i₁, S₀, hS₀_in, hxeq ▸ hx⟩
    | inr i₁ =>
        have hxeq : x = sympEquiv r (Sum.inr i₁) :=
          (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
        let gsw := embedSU2InSpPair r i₁ uSwap
        refine ⟨i₁, gsw.1.1 * S₀ * gsw.1.1ᵀ, hm_act gsw hS₀_in, ?_⟩
        have hrow : ∀ q, gsw.1.1 (sympEquiv r (Sum.inl i₁)) q =
            if q = sympEquiv r (Sum.inr i₁) then -1 else 0 := fun q ↦ by
          dsimp [gsw, embedSU2InSpPair]
          rw [embedMat2x2_apply]
          have hab : sympEquiv r (Sum.inl i₁) ≠ sympEquiv r (Sum.inr i₁) :=
            (sympEquiv r).injective.ne Sum.inl_ne_inr
          by_cases hq1 : q = sympEquiv r (Sum.inl i₁) <;> by_cases hq2 : q =
            sympEquiv r (Sum.inr i₁) <;>
            simp_all [uSwap, su2OfPair, hab.symm]
        have heval : (gsw.1.1 * S₀ *
          gsw.1.1ᵀ) (sympEquiv r (Sum.inl i₁)) (sympEquiv r (Sum.inl i₁)) =
            S₀ (sympEquiv r (Sum.inr i₁)) (sympEquiv r (Sum.inr i₁)) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inr i₁))]
          · rw [Matrix.transpose_apply, hrow, ite_eq_left rfl, Matrix.mul_apply,
              Finset.sum_eq_single (sympEquiv r (Sum.inr i₁))]
            · rw [hrow, ite_eq_left rfl]; ring
            · intro k _ hk; rw [hrow, ite_eq_right hk, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro k _ hk; rw [Matrix.transpose_apply, hrow, ite_eq_right hk, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [heval, ← hxeq]; exact hx
  · push Not at hd
    -- Off-diagonal `S₀ x y ≠ 0` (`x ≠ y`)!
    obtain ⟨x, y, hxy_ne⟩ : ∃ x y : Fin (2 * r), S₀ x y ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hS₀_ne (Matrix.ext hnone)
    have hxy : x ≠ y := fun h ↦ hxy_ne (h ▸ hd x)
    let iₓ : Fin r := match (sympEquiv r).symm x with | Sum.inl i => i | Sum.inr i => i
    let iᵧ : Fin r := match (sympEquiv r).symm y with | Sum.inl i => i | Sum.inr i => i
    by_cases hij : iₓ = iᵧ
    · -- `x` and `y` form the pair `{inl iₓ, inr iₓ}`!
      have hx_or : (x = sympEquiv r (Sum.inl iₓ) ∧ y = sympEquiv r (Sum.inr iₓ)) ∨
          (x = sympEquiv r (Sum.inr iₓ) ∧ y = sympEquiv r (Sum.inl iₓ)) := by
        cases hx1 : (sympEquiv r).symm x <;> cases hy1 : (sympEquiv r).symm y
        · exfalso; dsimp [iₓ, iᵧ] at hij; rw [hx1, hy1] at hij; dsimp at hij
          exact hxy ((sympEquiv r).symm.injective (hx1.trans (hij ▸ hy1.symm)))
        · left; dsimp [iₓ, iᵧ] at hij ⊢; rw [hx1, hy1] at hij; dsimp at hij
          exact ⟨(sympEquiv r).symm.injective (hx1.trans (by simp [hx1])),
                 (sympEquiv r).symm.injective (hy1.trans (by simp [hx1, hij]))⟩
        · right; dsimp [iₓ, iᵧ] at hij ⊢; rw [hx1, hy1] at hij; dsimp at hij
          exact ⟨(sympEquiv r).symm.injective (hx1.trans (by simp [hx1])),
                 (sympEquiv r).symm.injective (hy1.trans (by simp [hx1, hij]))⟩
        · exfalso; dsimp [iₓ, iᵧ] at hij; rw [hx1, hy1] at hij; dsimp at hij
          exact hxy ((sympEquiv r).symm.injective (hx1.trans (hij ▸ hy1.symm)))
      have hSab_ne : S₀ (sympEquiv r (Sum.inl iₓ)) (sympEquiv r (Sum.inr iₓ)) ≠ 0 := by
        rcases hx_or with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
        · rwa [← hx_eq, ← hy_eq]
        · have hsym : S₀ x y = S₀ y x := congrFun (congrFun (hm_sym hS₀_in) y) x
          rw [← hy_eq, ← hx_eq, ← hsym]
          exact hxy_ne
      let gr := embedSU2InSpPair r iₓ uRot
      refine ⟨iₓ, gr.1.1 * S₀ * gr.1.1ᵀ, hm_act gr hS₀_in, ?_⟩
      let a := sympEquiv r (Sum.inl iₓ)
      let b := sympEquiv r (Sum.inr iₓ)
      have hab : a ≠ b := (sympEquiv r).injective.ne Sum.inl_ne_inr
      have hrow : ∀ q, gr.1.1 a q = if q = a then (s2inv : ℂ) else if q =
        b then -(s2inv : ℂ) else 0 := fun q ↦ by
        dsimp [gr, a, b, embedSU2InSpPair]; rw [embedMat2x2_apply]; simp [uRot, su2OfPair]
      have heval : (gr.1.1 * S₀ * gr.1.1ᵀ) a a = -S₀ a b := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        have hr0 : ∑ k ∈ (Finset.univ.erase a).erase b, (gr.1.1 * S₀) a k * gr.1.1ᵀ k a = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Matrix.transpose_apply, hrow]
            simp [(Finset.mem_erase.mp hk).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
        rw [hr0, add_zero]
        have hma : (gr.1.1 * S₀) a a = -(s2inv : ℂ) * S₀ b a := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have h0 : ∑ k ∈ (Finset.univ.erase a).erase b, gr.1.1 a k * S₀ k a = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [hrow]
              simp [(Finset.mem_erase.mp hk).1,
                (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
          rw [h0, add_zero, hrow, hrow, hd a]; simp [hab.symm]
        have hmb : (gr.1.1 * S₀) a b = (s2inv : ℂ) * S₀ a b := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have h0 : ∑ k ∈ (Finset.univ.erase a).erase b, gr.1.1 a k * S₀ k b = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [hrow]
              simp [(Finset.mem_erase.mp hk).1,
                (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
          rw [h0, add_zero, hrow, hrow, hd b]; simp [hab.symm]
        have hba : S₀ b a = S₀ a b := congrFun (congrFun (hm_sym hS₀_in) a) b
        rw [hma, hmb, Matrix.transpose_apply, Matrix.transpose_apply, hrow, hrow, hba]
        simp only [↓reduceIte, hab.symm]
        have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
          calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) :=
                 (Complex.ofReal_mul _ _).symm
            _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
        linear_combination -2 * S₀ a b * hc2
      change (gr.1.1 * S₀ * gr.1.1ᵀ) a a ≠ 0
      rw [heval, neg_ne_zero]; exact hSab_ne
    · obtain ⟨S', hS'_in, hS'_xx, hS'_yy, hS'_xy⟩ :=
        spSym_align_offDiag hm_act hS₀_in hd hxy_ne hij
      exact spSym_rot_diffPair hm_sym hm_act hij hS'_in hS'_xx hS'_yy hS'_xy

private lemma spSym_isolate_diagUnit {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B))
    (hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B))
    (hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A))
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    (i₁ : Fin r) {S₁ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ} (hS₁_in : inMW S₁)
    (hS₁_ne : S₁ (sympEquiv r (Sum.inl i₁)) (sympEquiv r (Sum.inl i₁)) ≠ 0) :
    inMW (spDiagUnit (sympEquiv r (Sum.inl i₁))) := by
  let diagUnit (x : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun p q ↦ if p = x ∧ q = x then 1 else 0
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  let ω8 : ℂ := (s2inv : ℂ) + (s2inv : ℂ) * Complex.I
  have hω8_sq : ω8 * ω8 = Complex.I := by
    dsimp [ω8]
    have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
      calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
        _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
    calc ((s2inv : ℂ) + (s2inv : ℂ) * Complex.I) * ((s2inv : ℂ) + (s2inv : ℂ) * Complex.I)
        = ((s2inv : ℂ) * (s2inv : ℂ)) * (1 + Complex.I ^ 2) + 2 * ((s2inv : ℂ) * (s2inv : ℂ)) *
          Complex.I := by ring
      _ = Complex.I := by rw [hc2, Complex.I_sq]; ring
  have hω8_norm : Complex.normSq ω8 + Complex.normSq (0 : ℂ) = 1 := by
    have hre : ω8.re = s2inv := by simp [ω8]
    have him : ω8.im = s2inv := by simp [ω8]
    rw [Complex.normSq_zero, add_zero, Complex.normSq_apply, hre, him]; linarith [hs2_sq]
  let g8 : SpGroup r := embedSU2InSpPair r i₁ (su2OfPair ω8 0 hω8_norm)
  let a₁ := sympEquiv r (Sum.inl i₁)
  let b₁ := sympEquiv r (Sum.inr i₁)
  have hab₁ : a₁ ≠ b₁ := (sympEquiv r).injective.ne Sum.inl_ne_inr
  let d8 (x : Fin (2 * r)) : ℂ :=
    if x = a₁ then ω8 else if x = b₁ then star ω8 else 1
  have hg8_diag : g8.1.1 = Matrix.diagonal d8 := by
    ext x y
    dsimp [g8, embedSU2InSpPair, d8, a₁, b₁]
    rw [embedMat2x2_apply, Matrix.diagonal_apply]
    by_cases hxa : x = sympEquiv r (Sum.inl i₁)
    · subst hxa; by_cases hya : sympEquiv r (Sum.inl i₁) = y
      · subst hya; simp
      · by_cases hyb : y = sympEquiv r (Sum.inr i₁)
        · subst hyb; simp
        · simp [Ne.symm hya, hyb, hya]
    · by_cases hxb : x = sympEquiv r (Sum.inr i₁)
      · subst hxb; by_cases hya : y = sympEquiv r (Sum.inl i₁)
        · subst hya; simp
        · by_cases hyb : sympEquiv r (Sum.inr i₁) = y
          · subst hyb; simp
          · simp [hya, Ne.symm hyb, hyb]
      · simp [hxa, hxb]
  let T8 (M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := g8.1.1 * M * g8.1.1ᵀ
  have hT8_in : ∀ {M}, inMW M → inMW (T8 M) := fun {M} hM ↦ hm_act g8 hM
  have hT8_entry : ∀ M x y, T8 M x y = (d8 x * d8 y) * M x y := fun M x y ↦ by
    change (g8.1.1 * M * g8.1.1ᵀ) x y = _
    rw [hg8_diag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  -- `M_iso := (T8 + I • id) ((id - T8²) ((id + T8⁴) S₁))` equals `(8 * I * S₁ a₁ a₁) • diagUnit
  -- a₁`!
  let P1 := S₁ + T8 (T8 (T8 (T8 S₁)))
  have hP1 : inMW P1 := hm_add hS₁_in (hT8_in (hT8_in (hT8_in (hT8_in hS₁_in))))
  let P2 := P1 - T8 (T8 P1)
  have hP2 : inMW P2 := hm_sub hP1 (hT8_in (hT8_in hP1))
  let P3 := T8 P2 + Complex.I • P2
  have hP3 : inMW P3 := hm_add (hT8_in hP2) (hm_smul Complex.I hP2)
  have hωbar_sq : star ω8 * star ω8 = -Complex.I := by
    have h := congrArg star hω8_sq; simpa using h
  have hω_mul : ω8 * star ω8 = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    have h0 : Complex.normSq ω8 = 1 := by simpa using hω8_norm
    exact_mod_cast h0
  have hP3_eq : P3 = ((8 * Complex.I) * S₁ a₁ a₁) • diagUnit a₁ := by
    ext x y
    dsimp only [P3, P2, P1, diagUnit]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, hT8_entry]
    let μ := d8 x * d8 y
    change μ * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y))) -
        μ * (μ * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y)))))) +
      Complex.I * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y))) -
        μ * (μ * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y)))))) = _
    have hp_eval : μ * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y))) -
        μ * (μ * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y)))))) +
      Complex.I * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y))) -
        μ * (μ * (S₁ x y + μ * (μ * (μ * (μ * S₁ x y)))))) =
        ((1 + μ ^ 4) * (1 - μ ^ 2) * (μ + Complex.I)) * S₁ x y := by ring
    rw [hp_eval]
    dsimp only [μ, d8]
    by_cases hxa : x = a₁ <;> by_cases hxb : x = b₁ <;>
      by_cases hya : y = a₁ <;> by_cases hyb : y = b₁
    all_goals try (exfalso; exact hab₁ (hxa.symm.trans hxb))
    all_goals try (exfalso; exact hab₁ (hya.symm.trans hyb))
    · subst hxa hya; simp only [↓reduceIte, and_self, mul_one]
      have hμ : ω8 * ω8 = Complex.I := hω8_sq
      have hμ2 : (ω8 * ω8) ^ 2 = -1 := by rw [hμ, Complex.I_sq]
      have hμ4 : (ω8 * ω8) ^ 4 = 1 := by
        calc (ω8 * ω8) ^ 4 = ((ω8 * ω8) ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hμ2]; norm_num
      rw [hμ4, hμ2, hμ]; ring
    · subst hxa hyb
      simp only [hab₁.symm, ↓reduceIte, and_false, mul_zero]; rw [hω_mul]; ring
    · subst hxa; simp only [↓reduceIte, hya, hyb, and_false, mul_zero, mul_one]
      have h4 : ω8 ^ 4 = -1 := by calc ω8 ^ 4 = (ω8 * ω8) * (ω8 * ω8) := by ring
        _ = -1 := by rw [hω8_sq]; exact Complex.I_mul_I
      rw [h4]; ring
    · subst hxb hya
      simp only [hab₁.symm, ↓reduceIte, false_and, mul_zero]
      rw [mul_comm (star ω8) ω8, hω_mul]; ring
    · subst hxb hyb
      simp only [hab₁.symm, ↓reduceIte, and_false, mul_zero]
      rw [hωbar_sq, neg_add_cancel, mul_zero, zero_mul]
    · subst hxb
      simp only [hxa, ↓reduceIte, hya, hyb, false_and, mul_zero, mul_one]
      have h4 : (star ω8) ^ 4 = -1 := by
        calc (star ω8) ^ 4 = (star ω8 * star ω8) * (star ω8 * star ω8) := by ring
        _ = -1 := by rw [hωbar_sq]; simp [Complex.I_mul_I]
      rw [h4]; ring
    · subst hya; simp only [hxa, hxb, ↓reduceIte, false_and, mul_zero, one_mul]
      have h4 : ω8 ^ 4 = -1 := by calc ω8 ^ 4 = (ω8 * ω8) * (ω8 * ω8) := by ring
        _ = -1 := by rw [hω8_sq]; exact Complex.I_mul_I
      rw [h4]; ring
    · subst hyb; simp only [hxa, hxb, hab₁.symm, ↓reduceIte, false_and, mul_zero, one_mul]
      have h4 : (star ω8) ^ 4 = -1 := by
        calc (star ω8) ^ 4 = (star ω8 * star ω8) * (star ω8 * star ω8) := by ring
        _ = -1 := by rw [hωbar_sq]; simp [Complex.I_mul_I]
      rw [h4]; ring
    · simp [hxa, hxb, hya, hyb]
  have hc_ne : (8 * Complex.I) * S₁ a₁ a₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hS₁_ne
  have hdiag_a1 : inMW (diagUnit a₁) := by
    have h := hm_smul ((8 * Complex.I) * S₁ a₁ a₁)⁻¹ hP3
    rwa [hP3_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h
  exact hdiag_a1

private lemma spSym_all_diagUnit {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    (i₁ : Fin r) (hdiag_a1 : inMW (spDiagUnit (sympEquiv r (Sum.inl i₁)))) :
    ∀ x : Fin (2 * r), inMW (spDiagUnit x) := by
  let diagUnit (x : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun p q ↦ if p = x ∧ q = x then 1 else 0
  let uSwap : SU2Group := su2OfPair 0 1 (by simp)
  let a₁ := sympEquiv r (Sum.inl i₁)
  intro x
  have hinl_all : ∀ j : Fin r, inMW (diagUnit (sympEquiv r (Sum.inl j))) := fun j ↦ by
    let gsw := spPairSwap r i₁ j
    have heq : gsw.1.1 * diagUnit a₁ * gsw.1.1ᵀ = diagUnit (sympEquiv r (Sum.inl j)) := by
      ext p q
      have hcol : ∀ s, gsw.1.1 s a₁ = if s = sympEquiv r (Sum.inl j) then 1 else 0 := fun s ↦ by
        have hv := congrFun (by
          ext y
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, gsw, spPairSwap,
              Matrix.reindex_apply,
            Matrix.submatrix_apply, a₁, Equiv.symm_apply_apply]
          cases hy : (sympEquiv r).symm y with
          | inl iy =>
              have hiff : y = sympEquiv r (Sum.inl j) ↔ iy = j :=
                ⟨fun h ↦ Sum.inl.inj (hy.symm.trans (h ▸ Equiv.symm_apply_apply _ _)),
                 fun h ↦ (sympEquiv r).symm.injective (hy.trans (h ▸ (Equiv.symm_apply_apply _
                   _).symm))⟩
              simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
                hiff]
              by_cases hiy : iy = j
              · subst hiy; simp
              · have hne : Equiv.swap i₁ j iy ≠ i₁ := fun h ↦
                  hiy (by simpa [Equiv.swap_apply_right] using congrArg (Equiv.swap i₁ j) h)
                simp [hiy]
          | inr iy =>
              have hne : y ≠ sympEquiv r (Sum.inl j) := fun h ↦
                Sum.inr_ne_inl (hy.symm.trans (h ▸ Equiv.symm_apply_apply _ _))
              simp [Matrix.fromBlocks_apply₂₁, hne] :
            gsw.1.1 *ᵥ Pi.single a₁ (1 : ℂ) = Pi.single (sympEquiv r (Sum.inl j)) (1 : ℂ)) s
        rw [Matrix.mulVec_single_one] at hv
        simpa [Pi.single_apply, eq_comm] using hv
      rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
      · rw [Matrix.transpose_apply, hcol q, Matrix.mul_apply, Finset.sum_eq_single a₁]
        · rw [hcol p]; dsimp [diagUnit]
          by_cases hp : p = sympEquiv r (Sum.inl j) <;> by_cases hq : q =
            sympEquiv r (Sum.inl j) <;> simp [hp, hq]
        · intro k _ hk; dsimp [diagUnit]; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by
          dsimp [diagUnit]; simp [hk], zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact heq ▸ hm_act gsw hdiag_a1
  cases hxs : (sympEquiv r).symm x with
  | inl j =>
      have hxeq : x = sympEquiv r (Sum.inl j) :=
        (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
      exact hxeq ▸ hinl_all j
  | inr j =>
      have hxeq : x = sympEquiv r (Sum.inr j) :=
        (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
      rw [hxeq]
      let gsw := embedSU2InSpPair r j uSwap
      have heq : gsw.1.1 * diagUnit (sympEquiv r (Sum.inl j)) * gsw.1.1ᵀ =
        diagUnit (sympEquiv r (Sum.inr j)) := by
        ext p q
        have hcol : ∀ s, gsw.1.1 s (sympEquiv r (Sum.inl j)) = if s =
          sympEquiv r (Sum.inr j) then 1 else 0 := fun s ↦ by
          dsimp [gsw, embedSU2InSpPair]; rw [embedMat2x2_apply]
          have hab : sympEquiv r (Sum.inl j) ≠ sympEquiv r (Sum.inr j) :=
            (sympEquiv r).injective.ne Sum.inl_ne_inr
          by_cases hs1 : s = sympEquiv r (Sum.inl j)
          · subst hs1; simp [hab, uSwap, su2OfPair]
          · by_cases hs2 : s = sympEquiv r (Sum.inr j)
            · subst hs2; simp [hab.symm, uSwap, su2OfPair]
            · simp [hs1, hs2]
        rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl j))]
        · rw [Matrix.transpose_apply, hcol q, Matrix.mul_apply,
            Finset.sum_eq_single (sympEquiv r (Sum.inl j))]
          · rw [hcol p]; dsimp [diagUnit]
            by_cases hp : p = sympEquiv r (Sum.inr j) <;> by_cases hq : q =
              sympEquiv r (Sum.inr j) <;> simp [hp, hq]
          · intro k _ hk; dsimp [diagUnit]; simp [hk]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro k _ hk
          rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by
            dsimp [diagUnit]; simp [hk], zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      change inMW (diagUnit _); exact heq ▸ hm_act gsw (hinl_all j)

private lemma spSym_symPair_inl_inr {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    {s2inv : ℝ} (hs2_sq : s2inv * s2inv = 1 / 2)
    (hsymPair_of_col : ∀ {x y : Fin (2 * r)}, x ≠ y → ∀ (g : SpGroup r),
      (∀ p, g.1.1 p x = if p = x then (s2inv : ℂ) else if p = y then (s2inv : ℂ) else 0) →
      inMW (spSymPair x y))
    (hinl_ne : ∀ (i j : Fin r), i ≠ j →
      inMW (spSymPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))))
    (i j : Fin r) :
    inMW (spSymPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inr j))) := by
  let symPair (x y : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun p q ↦ if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then 1 else 0
  let uRot : SU2Group := su2OfPair (s2inv : ℂ) (s2inv : ℂ) (by
    rw [Complex.normSq_ofReal]; linarith [hs2_sq])
  let uSwap : SU2Group := su2OfPair 0 1 (by simp)
  have hxy : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inr j) :=
    (sympEquiv r).injective.ne Sum.inl_ne_inr
  by_cases hij : i = j
  · subst hij
    refine hsymPair_of_col hxy (embedSU2InSpPair r i uRot) fun p ↦ ?_
    dsimp [embedSU2InSpPair]; rw [embedMat2x2_apply]
    by_cases hp1 : p = sympEquiv r (Sum.inl i)
    · subst hp1; simp [uRot, su2OfPair]
    · by_cases hp2 : p = sympEquiv r (Sum.inr i)
      · subst hp2; simp [hxy.symm, uRot, su2OfPair]
      · simp [hp1, hp2]
  · -- Conjugate `symPair (inl i) (inl j)` by `embedSU2InSpPair r j uSwap`!
    let gsw := embedSU2InSpPair r j uSwap
    have heq : gsw.1.1 * symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j)) *
      gsw.1.1ᵀ =
        symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inr j)) := by
      ext p q
      have hcol_i : ∀ s, gsw.1.1 s (sympEquiv r (Sum.inl i)) = if s =
        sympEquiv r (Sum.inl i) then 1 else 0 := fun s ↦ by
        dsimp [gsw, embedSU2InSpPair]; rw [embedMat2x2_apply]
        have h1 : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inl j) :=
          (sympEquiv r).injective.ne (fun h ↦ hij (Sum.inl.inj h))
        have h2 : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inr j) :=
          (sympEquiv r).injective.ne Sum.inl_ne_inr
        by_cases hs1 : s = sympEquiv r (Sum.inl j)
        · subst hs1; simp [h1, h1.symm]
        · by_cases hs2 : s = sympEquiv r (Sum.inr j)
          · subst hs2; simp [hs1, h1, h2, h2.symm]
          · simp [hs1, hs2]
      have hcol_j : ∀ s, gsw.1.1 s (sympEquiv r (Sum.inl j)) = if s =
        sympEquiv r (Sum.inr j) then 1 else 0 := fun s ↦ by
        dsimp [gsw, embedSU2InSpPair]; rw [embedMat2x2_apply]
        have hab : sympEquiv r (Sum.inl j) ≠ sympEquiv r (Sum.inr j) :=
          (sympEquiv r).injective.ne Sum.inl_ne_inr
        by_cases hs1 : s = sympEquiv r (Sum.inl j)
        · subst hs1; simp [hab, uSwap, su2OfPair]
        · by_cases hs2 : s = sympEquiv r (Sum.inr j)
          · subst hs2; simp [hab.symm, uSwap, su2OfPair]
          · simp [hs1, hs2]
      have haij : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inl j) :=
        (sympEquiv r).injective.ne (fun h ↦ hij (Sum.inl.inj h))
      rw [Matrix.mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (sympEquiv r (Sum.inl i))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨haij.symm,
          Finset.mem_univ (sympEquiv r (Sum.inl j))⟩)]
      have hr0 : ∑ k ∈ (Finset.univ.erase (sympEquiv r (Sum.inl i))).erase (sympEquiv r
        (Sum.inl j)),
          (gsw.1.1 * symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) p k *
            gsw.1.1ᵀ k q = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk2 := (Finset.mem_erase.mp hk).1
          have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by
            dsimp [symPair]; simp [hk1, hk2], zero_mul]
      rw [hr0, add_zero, Matrix.transpose_apply, Matrix.transpose_apply, hcol_i q, hcol_j q]
      have hm1 : (gsw.1.1 *
        symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) p (sympEquiv r (Sum.inl
          i)) =
          if p = sympEquiv r (Sum.inr j) then 1 else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl j))]
        · rw [hcol_j p]; dsimp [symPair]; simp [haij, haij.symm]
        · intro l _ hl; dsimp [symPair]; simp [hl, haij]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hm2 : (gsw.1.1 *
        symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) p (sympEquiv r (Sum.inl
          j)) =
          if p = sympEquiv r (Sum.inl i) then 1 else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl i))]
        · rw [hcol_i p]; dsimp [symPair]; simp
        · intro l _ hl; dsimp [symPair]; simp [hl, haij.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hm1, hm2]; dsimp [symPair]
      by_cases hp1 : p = sympEquiv r (Sum.inl i) <;> by_cases hq2 : q =
        sympEquiv r (Sum.inr j) <;>
        by_cases hp2 : p = sympEquiv r (Sum.inr j) <;> by_cases hq1 : q =
          sympEquiv r (Sum.inl i)
      all_goals try (exfalso; exact hxy (hp1.symm.trans hp2))
      all_goals try (exfalso; exact hxy (hq1.symm.trans hq2))
      all_goals simp [hp1, hp2, hq1, hq2, hxy, hxy.symm]
    change inMW (symPair _ _); exact heq ▸ hm_act gsw (hinl_ne i j hij)

private lemma spSym_symPair_inr_inr {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    (hinl_ne : ∀ (i j : Fin r), i ≠ j →
      inMW (spSymPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))))
    {i j : Fin r} (hxy : sympEquiv r (Sum.inr i) ≠ sympEquiv r (Sum.inr j)) :
    inMW (spSymPair (sympEquiv r (Sum.inr i)) (sympEquiv r (Sum.inr j))) := by
  let symPair (x y : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun p q ↦ if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then 1 else 0
  let uSwap : SU2Group := su2OfPair 0 1 (by simp)
  have hij : i ≠ j := fun h ↦ hxy (congrArg (fun k ↦ sympEquiv r (Sum.inr k)) h)
  -- Conjugate `symPair (inl i) (inl j)` by `embedSU2InSpPair r i uSwap * embedSU2InSpPair r j
  -- uSwap`!
  let gi := embedSU2InSpPair r i uSwap
  let gj := embedSU2InSpPair r j uSwap
  let g := gi * gj
  have hcol_i : ∀ s,
    g.1.1 s (sympEquiv r (Sum.inl i)) = if s = sympEquiv r (Sum.inr i) then 1 else 0 :=
      fun s ↦ by
    change (gi.1.1 * gj.1.1) s _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl i))]
    · have hgj_i : gj.1.1 (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl i)) = 1 := by
        dsimp [gj, embedSU2InSpPair]; rw [embedMat2x2_apply]
        simp [(sympEquiv r).injective.ne (fun h ↦ hij (Sum.inl.inj h)),
          (sympEquiv r).injective.ne Sum.inl_ne_inr]
      rw [hgj_i, mul_one]
      dsimp [gi, embedSU2InSpPair]; rw [embedMat2x2_apply]
      have hab : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inr i) :=
        (sympEquiv r).injective.ne Sum.inl_ne_inr
      by_cases hs1 : s = sympEquiv r (Sum.inl i)
      · subst hs1; simp [hab, uSwap, su2OfPair]
      · by_cases hs2 : s = sympEquiv r (Sum.inr i)
        · subst hs2; simp [hab.symm, uSwap, su2OfPair]
        · simp [hs1, hs2]
    · intro k _ hk
      dsimp [gj, embedSU2InSpPair]; rw [embedMat2x2_apply]
      have h1 : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inl j) :=
        (sympEquiv r).injective.ne (fun h ↦ hij (Sum.inl.inj h))
      have h2 : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inr j) :=
        (sympEquiv r).injective.ne Sum.inl_ne_inr
      by_cases hk1 : k = sympEquiv r (Sum.inl j)
      · subst hk1; simp [h1]
      · by_cases hk2 : k = sympEquiv r (Sum.inr j)
        · subst hk2; simp [hk1, h1, h2]
        · simp [hk1, hk2, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcol_j : ∀ s,
    g.1.1 s (sympEquiv r (Sum.inl j)) = if s = sympEquiv r (Sum.inr j) then 1 else 0 :=
      fun s ↦ by
    change (gi.1.1 * gj.1.1) s _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inr j))]
    · have hgj_j : gj.1.1 (sympEquiv r (Sum.inr j)) (sympEquiv r (Sum.inl j)) = 1 := by
        dsimp [gj, embedSU2InSpPair]; rw [embedMat2x2_apply]
        have hab : sympEquiv r (Sum.inl j) ≠ sympEquiv r (Sum.inr j) :=
          (sympEquiv r).injective.ne Sum.inl_ne_inr
        simp [hab.symm, uSwap, su2OfPair]
      rw [hgj_j, mul_one]
      dsimp [gi, embedSU2InSpPair]; rw [embedMat2x2_apply]
      have h1 : sympEquiv r (Sum.inr j) ≠ sympEquiv r (Sum.inl i) :=
        (sympEquiv r).injective.ne Sum.inr_ne_inl
      have h2 : sympEquiv r (Sum.inr j) ≠ sympEquiv r (Sum.inr i) :=
        (sympEquiv r).injective.ne (fun h ↦ hij.symm (Sum.inr.inj h))
      by_cases hs1 : s = sympEquiv r (Sum.inl i)
      · subst hs1; simp [h1, h1.symm, h2]
      · by_cases hs2 : s = sympEquiv r (Sum.inr i)
        · subst hs2; simp [hs1, h1, h2, h2.symm]
        · simp [hs1, hs2]
    · intro k _ hk
      dsimp [gj, embedSU2InSpPair]; rw [embedMat2x2_apply]
      have hab : sympEquiv r (Sum.inl j) ≠ sympEquiv r (Sum.inr j) :=
        (sympEquiv r).injective.ne Sum.inl_ne_inr
      by_cases hk1 : k = sympEquiv r (Sum.inl j)
      · subst hk1; simp [uSwap, su2OfPair]
      · simp [hk1, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have haij : sympEquiv r (Sum.inl i) ≠ sympEquiv r (Sum.inl j) :=
    (sympEquiv r).injective.ne (fun h ↦ hij (Sum.inl.inj h))
  have heq : g.1.1 * symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j)) * g.1.1ᵀ =
      symPair (sympEquiv r (Sum.inr i)) (sympEquiv r (Sum.inr j)) := by
    ext p q
    rw [Matrix.mul_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (sympEquiv r (Sum.inl i))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨haij.symm,
        Finset.mem_univ (sympEquiv r (Sum.inl j))⟩)]
    have hr0 : ∑ k ∈ (Finset.univ.erase (sympEquiv r (Sum.inl i))).erase (sympEquiv r (Sum.inl
      j)),
        (g.1.1 * symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) p k *
          g.1.1ᵀ k q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk2 := (Finset.mem_erase.mp hk).1
        have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by
          dsimp [symPair]; simp [hk1, hk2], zero_mul]
    rw [hr0, add_zero, Matrix.transpose_apply, Matrix.transpose_apply, hcol_i q, hcol_j q]
    have hm1 : (g.1.1 *
      symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) p (sympEquiv r (Sum.inl i))
        =
        if p = sympEquiv r (Sum.inr j) then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl j))]
      · rw [hcol_j p]; dsimp [symPair]; simp [haij, haij.symm]
      · intro l _ hl; dsimp [symPair]; simp [hl, haij]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hm2 : (g.1.1 *
      symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) p (sympEquiv r (Sum.inl j))
        =
        if p = sympEquiv r (Sum.inr i) then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (sympEquiv r (Sum.inl i))]
      · rw [hcol_i p]; dsimp [symPair]; simp
      · intro l _ hl; dsimp [symPair]; simp [hl, haij.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hm1, hm2]; dsimp [symPair]
    by_cases hp1 : p = sympEquiv r (Sum.inr i) <;> by_cases hq2 : q =
      sympEquiv r (Sum.inr j) <;>
      by_cases hp2 : p = sympEquiv r (Sum.inr j) <;> by_cases hq1 : q =
        sympEquiv r (Sum.inl i)
    all_goals try (exfalso; exact hxy (hp1.symm.trans hp2))
    all_goals simp [hp1, hp2, hq1, hq2, hxy, hxy.symm]
  change inMW (symPair _ _); exact heq ▸ hm_act g (hinl_ne i j hij)

private lemma spSym_all_symPair {r : ℕ}
    {inMW : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ → Prop}
    (hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B))
    (hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B))
    (hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A))
    (hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ))
    (hall_diag : ∀ x : Fin (2 * r), inMW (spDiagUnit x)) :
    ∀ (x y : Fin (2 * r)), x ≠ y → inMW (spSymPair x y) := by
  let diagUnit (x : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun p q ↦ if p = x ∧ q = x then 1 else 0
  let symPair (x y : Fin (2 * r)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun p q ↦ if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then 1 else 0
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  let uRot : SU2Group := su2OfPair (s2inv : ℂ) (s2inv : ℂ) (by
    rw [Complex.normSq_ofReal]; linarith [hs2_sq])
  have hsymPair_of_col : ∀ {x y : Fin (2 * r)} (hxy : x ≠ y) (g : SpGroup r),
      (∀ p, g.1.1 p x = if p = x then (s2inv : ℂ) else if p = y then (s2inv : ℂ) else 0) →
      inMW (symPair x y) := by
    intro x y hxy g hcol
    have hprod : g.1.1 * diagUnit x * g.1.1ᵀ =
        (1 / 2 : ℂ) • (diagUnit x + diagUnit y + symPair x y) := by
      have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
        calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) :=
               (Complex.ofReal_mul _ _).symm
          _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [Matrix.transpose_apply, hcol q, Matrix.mul_apply, Finset.sum_eq_single x]
        · rw [hcol p]; dsimp [diagUnit, symPair]
          by_cases hpx : p = x <;> by_cases hpy : p = y <;>
            by_cases hqx : q = x <;> by_cases hqy : q = y
          all_goals try (exfalso; exact hxy (hpx.symm.trans hpy))
          all_goals try (exfalso; exact hxy (hqx.symm.trans hqy))
          all_goals simp [hpx, hpy, hqx, hqy, hxy, hxy.symm, hc2]
        · intro k _ hk; dsimp [diagUnit]; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by
          dsimp [diagUnit]; simp [hk], zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsum_in : inMW (diagUnit x + diagUnit y + symPair x y) := by
      have h := hm_smul (2 : ℂ) (hm_act g (hall_diag x))
      rwa [hprod, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h
    have heq : symPair x y = (diagUnit x + diagUnit y + symPair x y) - (diagUnit x +
      diagUnit y) := by abel
    rw [heq]; exact hm_sub hsum_in (hm_add (hall_diag x) (hall_diag y))
  have hall_pair : ∀ (x y : Fin (2 * r)), x ≠ y → inMW (symPair x y) := by
    intro x y hxy
    have hinl_pair : ∀ (i j : Fin r), i < j →
        inMW (symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) := fun i j hij ↦ by
      let g := embedSUNInSp r (embedSU2InSUN i j hij uRot)
      refine hsymPair_of_col ((sympEquiv r).injective.ne (fun h ↦
        hij.ne (Sum.inl.inj h))) g fun p ↦ ?_
      simp only [g, embedSUNInSp, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply]
      cases hps : (sympEquiv r).symm p with
      | inl k =>
          have hp_eq : p = sympEquiv r (Sum.inl k) :=
            (sympEquiv r).symm.injective (hps.trans (Equiv.symm_apply_apply _ _).symm)
          rw [hp_eq]
          simp only [Matrix.fromBlocks_apply₁₁, embedSU2InSUN_val, embedMat2x2_apply,
            (sympEquiv r).injective.eq_iff, Sum.inl.injEq, ↓reduceIte, uRot,
              su2OfPair]
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
      | inr k =>
          have h1 : p ≠ sympEquiv r (Sum.inl i) := fun h ↦
            Sum.inr_ne_inl (hps.symm.trans (h ▸ Equiv.symm_apply_apply _ _))
          have h2 : p ≠ sympEquiv r (Sum.inl j) := fun h ↦
            Sum.inr_ne_inl (hps.symm.trans (h ▸ Equiv.symm_apply_apply _ _))
          simp [h1, h2]
    have hinl_ne : ∀ (i j : Fin r), i ≠ j →
        inMW (symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j))) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hinl_pair i j hlt
      · have hcomm : symPair (sympEquiv r (Sum.inl i)) (sympEquiv r (Sum.inl j)) =
            symPair (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inl i)) := by
          ext p q; dsimp [symPair]; simp [or_comm]
        rw [hcomm]; exact hinl_pair j i hgt
    cases hxs : (sympEquiv r).symm x <;> cases hys : (sympEquiv r).symm y
    · rename_i i j
      have hxeq : x = sympEquiv r (Sum.inl i) :=
        (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
      have hyeq : y = sympEquiv r (Sum.inl j) :=
        (sympEquiv r).symm.injective (hys.trans (Equiv.symm_apply_apply _ _).symm)
      subst hxeq hyeq
      exact hinl_ne i j (fun h ↦ hxy (congrArg (fun k ↦ sympEquiv r (Sum.inl k)) h))
    · rename_i i j
      have hxeq : x = sympEquiv r (Sum.inl i) :=
        (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
      have hyeq : y = sympEquiv r (Sum.inr j) :=
        (sympEquiv r).symm.injective (hys.trans (Equiv.symm_apply_apply _ _).symm)
      subst hxeq hyeq
      exact spSym_symPair_inl_inr hm_act hs2_sq hsymPair_of_col hinl_ne i j
    · rename_i i j
      have hxeq : x = sympEquiv r (Sum.inr i) :=
        (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
      have hyeq : y = sympEquiv r (Sum.inl j) :=
        (sympEquiv r).symm.injective (hys.trans (Equiv.symm_apply_apply _ _).symm)
      subst hxeq hyeq
      have hcomm : symPair (sympEquiv r (Sum.inr i)) (sympEquiv r (Sum.inl j)) =
          symPair (sympEquiv r (Sum.inl j)) (sympEquiv r (Sum.inr i)) := by
        ext p q; dsimp [symPair]; simp [or_comm]
      rw [hcomm]
      exact spSym_symPair_inl_inr hm_act hs2_sq hsymPair_of_col hinl_ne j i
    · rename_i i j
      have hxeq : x = sympEquiv r (Sum.inr i) :=
        (sympEquiv r).symm.injective (hxs.trans (Equiv.symm_apply_apply _ _).symm)
      have hyeq : y = sympEquiv r (Sum.inr j) :=
        (sympEquiv r).symm.injective (hys.trans (Equiv.symm_apply_apply _ _).symm)
      subst hxeq hyeq
      exact spSym_symPair_inr_inr hm_act hinl_ne hxy
  exact hall_pair

/-- Subspace irreducibility of `spSymRep r` (`Sym²(ℂ^{2r})`) for every `r ≥ 1`. -/
private theorem spSymRep_isSubspaceIrreducible (r : ℕ) (hr : 1 ≤ r) :
    IsSubspaceIrreducible (spSymRep r) := by
  have hsym_b : ∀ p : SymIdx (2 * r), (symBasisSp p)ᵀ = symBasisSp p := fun p ↦ by
    dsimp [symBasisSp]; split_ifs with h
    · ext x y; simp [Matrix.transpose_apply, and_comm]
    · ext x y; simp [Matrix.transpose_apply, and_comm, or_comm]
  have hlin_add : ∀ (A B : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (p : SymIdx (2 * r)),
      symCoordsSp (A + B) p = symCoordsSp A p + symCoordsSp B p := fun A B p ↦ by
    dsimp [symCoordsSp]; split_ifs <;> simp [mul_add]
  have hlin_smul : ∀ (c : ℂ) (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (p : SymIdx (2 * r)),
      symCoordsSp (c • A) p = c * symCoordsSp A p := fun c A p ↦ by
    dsimp [symCoordsSp]; split_ifs <;> simp [mul_left_comm]
  have hlin_sum : ∀ (f : Fin (r * (2 * r + 1)) → Matrix (Fin (2 * r)) (Fin (2 *
    r)) ℂ) (p : SymIdx (2 * r)),
      symCoordsSp (∑ k : Fin (r * (2 * r + 1)), f k) p = ∑ k : Fin (r * (2 * r + 1)),
        symCoordsSp (f k) p := fun f p ↦ by
    classical
    have hs : ∀ s : Finset (Fin (r * (2 * r + 1))), symCoordsSp (∑ k ∈ s, f k) p = ∑ k ∈ s,
      symCoordsSp (f k) p := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => dsimp [symCoordsSp]; split_ifs <;> simp
      | insert a s ha ih => rw [Finset.sum_insert ha, hlin_add, ih, Finset.sum_insert ha]
    exact hs Finset.univ
  let vecToMat (v : Fin (r * (2 * r + 1)) → ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    ∑ i : Fin (r * (2 * r + 1)), v i • symBasisSp ((symIdxEquivSp r).symm i)
  let matToVec (S : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) : Fin (r * (2 * r + 1)) → ℂ :=
    fun i ↦ symCoordsSp S ((symIdxEquivSp r).symm i)
  have hvec_sym : ∀ v, (vecToMat v)ᵀ = vecToMat v := fun v ↦ by
    dsimp [vecToMat]; rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, hsym_b]
  have hleft_inv : ∀ v, matToVec (vecToMat v) = v := fun v ↦ by
    ext i; dsimp [matToVec, vecToMat]
    rw [hlin_sum (fun j ↦ v j • symBasisSp ((symIdxEquivSp r).symm j)), Finset.sum_eq_single i]
    · rw [hlin_smul, symCoordsSp_basis, ite_eq_left rfl, mul_one]
    · intro j _ hji
      have hne : (symIdxEquivSp r).symm i ≠ (symIdxEquivSp r).symm j :=
        (symIdxEquivSp r).symm.injective.ne hji.symm
      rw [hlin_smul, symCoordsSp_basis, ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hright_inv : ∀ {S}, Sᵀ = S → vecToMat (matToVec S) = S := fun {S} hS ↦ by
    dsimp [vecToMat, matToVec]
    rw [(symIdxEquivSp r).symm.sum_comp (fun p ↦ symCoordsSp S p • symBasisSp p)]
    exact (symBasisSp_expansion hS).symm
  have hact_mat : ∀ (g : SpGroup r) (S : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ),
      Sᵀ = S → (spSymRep r).ρ g *ᵥ matToVec S = matToVec (g.1.1 * S * g.1.1ᵀ) := fun g S hS ↦ by
    ext i
    simp only [spSymRep, matToVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
    conv_rhs => rw [← hright_inv hS]
    dsimp [vecToMat, matToVec]
    rw [Matrix.mul_sum, Matrix.sum_mul,
      hlin_sum (fun j ↦ g.1.1 * (symCoordsSp S ((symIdxEquivSp r).symm j) •
        symBasisSp ((symIdxEquivSp r).symm j)) * g.1.1ᵀ)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hlin_smul, mul_comm]
  refine ⟨by nlinarith, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    -- Work in symmetric matrices `MW = {S | Sᵀ = S ∧ matToVec S ∈ W}`!
    let inMW (S : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) : Prop := Sᵀ = S ∧ matToVec S ∈ W
    have hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B) := fun {A B} hA hB ↦
      ⟨by rw [Matrix.transpose_add, hA.1, hB.1], by
        have heq : matToVec (A + B) = matToVec A + matToVec B := by ext i; exact hlin_add A B _
        rw [heq]; exact W.add_mem hA.2 hB.2⟩
    have hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A) := fun c {A} hA ↦
      ⟨by rw [Matrix.transpose_smul, hA.1], by
        have heq : matToVec (c • A) = c • matToVec A := by ext i; exact hlin_smul c A _
        rw [heq]; exact W.smul_mem c hA.2⟩
    have hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B) := fun hA hB ↦ by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ]; exact hm_add hA (hm_smul (-1) hB)
    have hm_act : ∀ (g : SpGroup r) {S}, inMW S → inMW (g.1.1 * S * g.1.1ᵀ) := fun g {S} hS ↦
      ⟨by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.1,
          Matrix.mul_assoc],
       by rw [← hact_mat g S hS.1]; exact hW g _ hS.2⟩
    obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let S₀ := vecToMat v₀
    have hS₀_in : inMW S₀ := ⟨hvec_sym v₀, by dsimp [S₀]; rwa [hleft_inv]⟩
    have hS₀_ne : S₀ ≠ 0 := fun h0 ↦ hv₀_ne (by
      rw [← hleft_inv v₀]; change matToVec S₀ = 0; rw [h0]
      ext i; dsimp [matToVec, symCoordsSp]; split_ifs <;> simp)
    obtain ⟨i₁, S₁, hS₁_in, hS₁_ne⟩ :=
      spSym_exists_diag (fun h ↦ h.1) hm_act hS₀_in hS₀_ne
    have hdiag_a1 : inMW (spDiagUnit (sympEquiv r (Sum.inl i₁))) :=
      spSym_isolate_diagUnit hm_add hm_sub hm_smul hm_act i₁ hS₁_in hS₁_ne
    have hall_diag : ∀ x : Fin (2 * r), inMW (spDiagUnit x) :=
      spSym_all_diagUnit hm_act i₁ hdiag_a1
    have hall_pair : ∀ (x y : Fin (2 * r)), x ≠ y → inMW (spSymPair x y) :=
      spSym_all_symPair hm_add hm_sub hm_smul hm_act hall_diag
    -- Every `symBasisSp p` is in `inMW`, hence every `Pi.single i 1 ∈ W`!
    have hbasis_W : ∀ i : Fin (r * (2 * r + 1)), Pi.single i (1 : ℂ) ∈ W := fun i ↦ by
      let p := (symIdxEquivSp r).symm i
      have hp_in : inMW (symBasisSp p) := by
        dsimp [symBasisSp]
        split_ifs with heq
        · exact hall_diag p.1.1
        · exact hm_smul _ (hall_pair p.1.1 p.1.2 heq)
      have hvec_eq : matToVec (symBasisSp p) = Pi.single i 1 := by
        ext j; dsimp [matToVec, p]; rw [symCoordsSp_basis]
        simp [Pi.single_apply, (symIdxEquivSp r).symm.injective.eq_iff, eq_comm]
      exact hvec_eq ▸ hp_in.2
    rw [eq_top_iff]; intro u _
    have hu : u = ∑ i : Fin (r * (2 * r + 1)), u i • Pi.single i (1 : ℂ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    exact Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) (hbasis_W i)

/-- Symmetric-square `CompactNonAbelianGaugeCarrier (SpGroup r) (r * (2 * r + 1))` (`r ≥ 1`). -/
def spSymCarrier (r : ℕ) (hr : 1 ≤ r) : CompactNonAbelianGaugeCarrier (SpGroup r) (r * (2 * r +
  1)) where
  rep := spSymRep r
  two_le_dim := by nlinarith
  subspace_irred := spSymRep_isSubspaceIrreducible r hr

private lemma spSymRep_ker_card (r : ℕ) (hr : 1 ≤ r) :
    repKer (spSymRep r) = Subgroup.center (SpGroup r) ∧
    Nat.card (repKer (spSymRep r)) = 2 := by
  have hle : repKer (spSymRep r) ≤ Subgroup.center (SpGroup r) :=
    (repKer_le_center_of_simple (spIsCompactConnectedSimpleLieGroup r hr) (spSymCarrier r hr)).1
  have hge : Subgroup.center (SpGroup r) ≤ repKer (spSymRep r) := by
    intro z hz
    have hschur := (spFundRep_isSubspaceIrreducible r hr).toIsSchurIrreducible
    obtain ⟨c, hc⟩ := hschur z.1.1 fun g ↦ congrArg (fun x : SpGroup r ↦
      x.1.1) (Subgroup.mem_center_iff.mp hz g)
    have hsp := z.2; change z.1.1ᵀ * sympJ r * z.1.1 = sympJ r at hsp
    rw [hc, Matrix.transpose_smul, Matrix.transpose_one, Algebra.smul_mul_assoc, Matrix.one_mul,
      Algebra.mul_smul_comm, Matrix.mul_one, smul_smul] at hsp
    have hc2 : c * c = 1 := by
      have h0 := congrFun (congrFun hsp (sympEquiv r (Sum.inl ⟨0, hr⟩))) (sympEquiv r (Sum.inr ⟨0,
        hr⟩))
      simpa [sympJ, Equiv.symm_apply_apply] using h0
    rw [mem_repKer_iff]
    ext i j
    simp only [spSymRep, Matrix.of_apply, hc, Matrix.transpose_smul, Matrix.transpose_one,
      Algebra.smul_mul_assoc, Matrix.one_mul, Algebra.mul_smul_comm, Matrix.mul_one, smul_smul,
      hc2, one_smul, symCoordsSp_basis]
    simp [Matrix.one_apply]
  have heq : repKer (spSymRep r) = Subgroup.center (SpGroup r) := le_antisymm hle hge
  exact ⟨heq, heq ▸ sp_center_card r hr⟩

/-- Normal central subgroup `ker(spSymRep r) ◁ SpGroup r` defined uniformly for all `r : ℕ`. -/
def spSymKer (r : ℕ) : Subgroup (SpGroup r) :=
  if 1 ≤ r then repKer (spSymRep r) else ⊥

instance instNormalSpSymKer (r : ℕ) : (spSymKer r).Normal := by
  unfold spSymKer; split_ifs <;> infer_instance

private lemma isClosed_spSymKer (r : ℕ) : IsClosed (spSymKer r : Set (SpGroup r)) := by
  unfold spSymKer; split_ifs
  · exact isClosed_repKer _
  · change IsClosed {(1 : SpGroup r)}; exact isClosed_singleton

private lemma finite_spSymKer (r : ℕ) : (spSymKer r : Set (SpGroup r)).Finite := by
  unfold spSymKer; split_ifs with hr
  · exact (repKer_le_center_of_simple (spIsCompactConnectedSimpleLieGroup r hr) (spSymCarrier r
      hr)).2
  · change ({(1 : SpGroup r)} : Set (SpGroup r)).Finite; exact Set.finite_singleton 1

/-- The concrete projective symplectic compact Lie group `PSpGroup r = SpGroup r ⧸ ker(Sym²)` (`r ≥
  1`),
realizing the `psp` family (`C_r`, `|π_1| = 2`, `|Z| = 1`, faithful adjoint dimension `r(2r + 1)`).
-/
def PSpGroup (r : ℕ) : Type :=
  SpGroup r ⧸ spSymKer r

instance instGroupPSpGroup (r : ℕ) : Group (PSpGroup r) :=
  QuotientGroup.Quotient.group (spSymKer r)
instance instTopologicalSpacePSpGroup (r : ℕ) : TopologicalSpace (PSpGroup r) :=
  QuotientGroup.instTopologicalSpace (spSymKer r)
instance instIsTopologicalGroupPSpGroup (r : ℕ) : IsTopologicalGroup (PSpGroup r) :=
  QuotientGroup.instIsTopologicalGroup (spSymKer r)
instance instCompactSpacePSpGroup (r : ℕ) : CompactSpace (PSpGroup r) :=
  Quotient.compactSpace
instance instT2SpacePSpGroup (r : ℕ) : T2Space (PSpGroup r) :=
  t2Space_quotient_of_isClosed (spSymKer r) (isClosed_spSymKer r)
instance instSecondCountablePSpGroup (r : ℕ) : SecondCountableTopology (PSpGroup r) :=
  secondCountable_quotient (spSymKer r)
instance instMeasurableSpacePSpGroup (r : ℕ) : MeasurableSpace (PSpGroup r) :=
  QuotientGroup.measurableSpace (spSymKer r)
instance instBorelSpacePSpGroup (r : ℕ) : BorelSpace (PSpGroup r) :=
  borelSpace_quotient_of_finite (spSymKer r) (finite_spSymKer r)

/-- Canonical continuous surjective central double cover `pspCover r : SpGroup r →* PSpGroup r`. -/
def pspCover (r : ℕ) : SpGroup r →* PSpGroup r :=
  QuotientGroup.mk' (spSymKer r)

lemma continuous_pspCover (r : ℕ) : Continuous (pspCover r) := continuous_quotient_mk'
lemma surjective_pspCover (r : ℕ) : Function.Surjective (pspCover r) := QuotientGroup.mk_surjective

lemma pspCover_ker_spec (r : ℕ) (hr : 1 ≤ r) :
    (pspCover r).ker ≤ Subgroup.center (SpGroup r) ∧
    Nat.card (pspCover r).ker = 2 := by
  have h1 : (pspCover r).ker = spSymKer r := QuotientGroup.ker_mk' (spSymKer r)
  have h2 : spSymKer r = repKer (spSymRep r) := ite_eq_left hr
  rw [h1, h2]
  exact ⟨(spSymRep_ker_card r hr).1.le, (spSymRep_ker_card r hr).2⟩

/-- For every `r ≥ 1`, `PSpGroup r` inhabits `IsCompactConnectedSimpleLieGroup` with
`quotientDatum = (CompactSimpleGaugeFamily.psp r hr).toCentralQuotientDatum` (`|Z| = 1`, `|π_1| =
2`). -/
def pspIsCompactConnectedSimpleLieGroup (r : ℕ) (hr : 1 ≤ r) :
    IsCompactConnectedSimpleLieGroup (PSpGroup r) := by
  have heq_ker : spSymKer r = repKer (spSymCarrier r hr).rep := ite_eq_left hr
  let eG : (SpGroup r ⧸ repKer (spSymCarrier r hr).rep) ≃* PSpGroup r :=
    QuotientGroup.quotientMulEquivOfEq heq_ker.symm
  let : T2Space (SpGroup r ⧸ repKer (spSymCarrier r hr).rep) :=
    t2Space_quotient_of_isClosed _ (isClosed_repKer _)
  let : SecondCountableTopology (SpGroup r ⧸ repKer (spSymCarrier r hr).rep) :=
    secondCountable_quotient _
  let : BorelSpace (SpGroup r ⧸ repKer (spSymCarrier r hr).rep) :=
    borelSpace_quotient_of_finite _
      (repKer_le_center_of_simple (spIsCompactConnectedSimpleLieGroup r hr) (spSymCarrier r hr)).2
  have hcard2 : Nat.card (repKer (spSymCarrier r hr).rep) = 2 := (spSymRep_ker_card r hr).2
  let L0 := centralQuotientIsCompactConnectedSimpleLieGroup
    (spIsCompactConnectedSimpleLieGroup r hr)
    (spSymCarrier r hr)
    (CompactSimpleGaugeFamily.psp r hr)
    (by rw [hcard2]; rfl) (by rw [hcard2]; decide)
  obtain ⟨hcont_fwd, hcont_inv⟩ := continuous_quotientMulEquivOfEq heq_ker.symm
  exact transportSimpleLieGroupOfMulEquiv L0 eG hcont_fwd hcont_inv

/-- Concrete faithful `r(2r + 1)`-dimensional adjoint gauge carrier on `PSpGroup r` (`r ≥ 1`). -/
def pspFaithfulGaugeCarrier (r : ℕ) (hr : 1 ≤ r) :
    FaithfulGaugeCarrier (PSpGroup r) (r * (2 * r + 1)) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (pspIsCompactConnectedSimpleLieGroup r hr) (by
    have heq_ker : spSymKer r = repKer (spSymCarrier r hr).rep := ite_eq_left hr
    let eG : (SpGroup r ⧸ repKer (spSymCarrier r hr).rep) ≃* PSpGroup r :=
      QuotientGroup.quotientMulEquivOfEq heq_ker.symm
    have hinj0 := quotientContUnitaryRep_injective_of_eq_ker
      (spSymCarrier r hr).rep (repKer (spSymCarrier r hr).rep)
      (fun n hn ↦ (mem_repKer_iff _ n).mp hn)
      (fun g hg ↦ (mem_repKer_iff _ g).mpr hg)
    exact hinj0.comp eG.symm.injective)


/-!
## Section 6: Projective Orthogonal Groups `PSO(2m)` & Cyclic Quotients `SU(r+1) / ℤ_m`

Having constructed the symplectic quotients `PSp(r)` in Section 5, we now complete the remaining
proper central-quotient series of the classical Cartan families `D_m` and `A_r`:

1. **Projective Orthogonal Groups `PSO(2m) = SO(2m) ⧸ {±I_{2m}}` (`2m ≥ 6`):**
   In even Euclidean dimensions `N = 2m`, the matrix `-I_{2m}` has determinant `(-1)^{2m} = +1`, so
   `Z(SO(2m)) = {±I_{2m}}` has order `2`. Under conjugation `A ↦ g A gᵀ` on the
   `N(N-1)/2`-dimensional
   complex exterior-square space `{A ∈ M_N(ℂ) | Aᵀ = -A} ≅ Λ²(ℂ^N)` (the complexified Lie algebra
   `𝔰𝔬(N)_ℂ`, physically the representation carried by the gauge bosons themselves), both `+I` and
   `-I`
   act as the identity (`(-I) A (-I)ᵀ = A`), whereas for every `N ≥ 5` this representation is
   irreducible (`N = 4` is the famous self-dual / anti-self-dual split `𝔰𝔬(4) ≅ 𝔰𝔲(2) ⊕ 𝔰𝔲(2)`).
   Dividing `SO(2m)` (`m ≥ 3`) by `ker(Λ²) = {±I}` produces the centerless projective orthogonal
   group
   `PSOGroup (2m)`, covered four-to-one by `Spin(4k+2)` (`psoDodd`) or `Spin(4k)` (`psoDeven`).

2. **Cyclic Special Unitary Quotients `SU(r+1) / ℤ_m` (`1 ≤ r`, `2 ≤ m`, `m ∣ r + 1`):**
   In Quantum Chromodynamics (`SU(3)`) and its higher-color generalizations `SU(N)` (`N = r + 1`),
   the center `Z(SU(N)) = {ζ I_N | ζ^N = 1} ≅ ℤ_N` consists of `N`-th roots of unity. Every subgroup
   of cyclic `ℤ_N` has the form `ℤ_m = {ζ I_N | ζ^m = 1}` for a divisor `m ∣ N`.
   - When `2 ≤ m < N` (proper non-adjoint cyclic quotient), `m` fundamental quarks bound into a
     totally antisymmetric state live in the `C(N, m)`-dimensional exterior power `Λ^m(ℂ^N)`,
     realized
     concretely on matrices by the `m × m` compound-minor homomorphism `A ↦ compoundMat m A` (whose
     multiplicativity is the Cauchy–Binet theorem!). A central phase `ζ I_N` acts on `Λ^m(ℂ^N)` as
     `ζ^m I`, so `ker(Λ^m) = ℤ_m` and `Λ^m(ℂ^N)` descends to a faithful irreducible carrier on
     `SU(N) / ℤ_m`.
   - When `m = N = r + 1` (the centerless projective unitary group `PSU(r+1) = SU(r+1) / ℤ_{r+1}`),
     `Λ^{r+1}(ℂ^{r+1})` is `1`-dimensional (the determinant!), so the canonical minimal faithful
     irreducible representation is instead the `r(r+2)`-dimensional traceless adjoint space
     `{X ∈ M_{r+1}(ℂ) | Tr(X) = 0}` under gluon conjugation `X ↦ g X gᴴ`.
-/

/-! ### 6a. Projective Orthogonal Groups `PSOGroup N = SO(N) ⧸ {±I_N}` (`N ≥ 6` even) via `Λ²(ℂ^N)`
 -/

/-- Orthonormal basis element `(1 / √2) • (E_{a, b} - E_{b, a})` of `{A : M_N(ℂ) | Aᵀ = -A}` for
`p = ⟨(a, b), a < b⟩ : SkewIdx N`. -/
def skewBasisSO {N : ℕ} (p : SkewIdx N) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / Real.sqrt 2 : ℝ) • Matrix.of fun x y ↦
    if x = p.1.1 ∧ y = p.1.2 then 1 else if x = p.1.2 ∧ y = p.1.1 then -1 else 0

private lemma skewBasisSO_skew {N : ℕ} (p : SkewIdx N) :
    (skewBasisSO p)ᵀ = -skewBasisSO p := by
  have hne : p.1.1 ≠ p.1.2 := fun h ↦ (Nat.ne_of_lt p.2) (congrArg Fin.val h)
  ext x y
  simp only [skewBasisSO, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.of_apply, Complex.real_smul]
  by_cases h1 : y = p.1.1 ∧ x = p.1.2
  · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
  · by_cases h2 : y = p.1.2 ∧ x = p.1.1
    · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · have h1' : ¬(x = p.1.2 ∧ y = p.1.1) := fun ⟨hx, hy⟩ ↦ h1 ⟨hy, hx⟩
      have h2' : ¬(x = p.1.1 ∧ y = p.1.2) := fun ⟨hx, hy⟩ ↦ h2 ⟨hy, hx⟩
      simp [h1, h2, h1', h2']

/-- Coordinate functional `A ↦ √2 * A_{a, b}` dual to `skewBasisSO` on `{A : M_N(ℂ) | Aᵀ = -A}`. -/
def skewCoordsSO {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : SkewIdx N) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ) * A p.1.1 p.1.2

private lemma skewBasisSO_expansion {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᵀ = -A) :
    ∑ p : SkewIdx N, skewCoordsSO A p • skewBasisSO p = A := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
    have hr : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact_mod_cast hr
  have hswap : ∀ x y : Fin N, A y x = -A x y := fun x y ↦ by
    have h := congrFun (congrFun hA x) y
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ x : Fin N, A x x = 0 := fun x ↦ by
    have h2 : (2 : ℂ) * A x x = 0 := by linear_combination hswap x x
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, skewCoordsSO, skewBasisSO, Matrix.of_apply,
    Complex.real_smul, smul_eq_mul]
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · let p₀ : SkewIdx N := ⟨(x, y), hlt⟩
    rw [Finset.sum_eq_single p₀]
    · simp only [p₀, and_self, ↓reduceIte, mul_one]
      calc (((Real.sqrt 2 : ℝ) : ℂ) * A x y) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = (((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * A x y := by ring
        _ = A x y := by rw [hs2, one_mul]
    · intro p _ hpne
      have hnot1 : ¬(x = p.1.1 ∧ y = p.1.2) := fun ⟨h1,
        h2⟩ ↦ hpne (Subtype.ext (Prod.ext h1.symm h2.symm))
      have hnot2 : ¬(x = p.1.2 ∧ y = p.1.1) := fun ⟨h1, h2⟩ ↦ lt_asymm hlt (h1 ▸ h2 ▸ p.2)
      simp [hnot1, hnot2]
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  · have hxy : x = y := Fin.ext heq
    subst hxy
    rw [hdiag x]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : p.1.1 ≠ p.1.2 := fun h ↦ (Nat.ne_of_lt p.2) (congrArg Fin.val h)
    have h1 : ¬(x = p.1.1 ∧ x = p.1.2) := fun ⟨e1, e2⟩ ↦ hne (e1.symm.trans e2)
    have h2 : ¬(x = p.1.2 ∧ x = p.1.1) := fun ⟨e1, e2⟩ ↦ hne (e2.symm.trans e1)
    simp [h1, h2]
  · let p₀ : SkewIdx N := ⟨(y, x), hgt⟩
    have hne_xy : x ≠ y := fun h ↦ (Nat.ne_of_gt hgt) (congrArg Fin.val h)
    rw [Finset.sum_eq_single p₀]
    · have hnot1 : ¬(x = y ∧ y = x) := fun ⟨h1, _⟩ ↦ hne_xy h1
      simp only [p₀, hnot1, and_self, ↓reduceIte, mul_neg, mul_one]
      rw [hswap y x]
      calc -((((Real.sqrt 2 : ℝ) : ℂ) * A y x) * ((1 / Real.sqrt 2 : ℝ) : ℂ))
          = -((((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * A y x) := by ring
        _ = -A y x := by rw [hs2, one_mul]
    · intro p _ hpne
      have hnot1 : ¬(x = p.1.1 ∧ y = p.1.2) := fun ⟨h1, h2⟩ ↦ lt_asymm hgt (h1 ▸ h2 ▸ p.2)
      have hnot2 : ¬(x = p.1.2 ∧ y = p.1.1) := fun ⟨h1,
        h2⟩ ↦ hpne (Subtype.ext (Prod.ext h2.symm h1.symm))
      simp [hnot1, hnot2]
    · intro hm; exact absurd (Finset.mem_univ p₀) hm

private lemma skewCoordsSO_basis {N : ℕ} (p q : SkewIdx N) :
    skewCoordsSO (skewBasisSO q) p = if p = q then 1 else 0 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
    have hr : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact_mod_cast hr
  unfold skewCoordsSO skewBasisSO
  simp only [Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
  have hnot_swap : ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, h2⟩ ↦
    lt_asymm p.2 (h1 ▸ h2 ▸ q.2)
  by_cases hpq : p = q
  · subst hpq; simp
  · have hnot_eq : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
      hpq (Subtype.ext (Prod.ext h1 h2))
    simp [hpq, hnot_eq, hnot_swap]

private lemma skewCoordsSO_parseval {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    ∑ p : SkewIdx N, conj (skewCoordsSO A p) * skewCoordsSO B p =
      ∑ x : Fin N, ∑ y : Fin N, conj (A x y) * B x y := by
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hswapA : ∀ x y : Fin N, A y x = -A x y := fun x y ↦ by
    have h := congrFun (congrFun hA x) y; simpa [Matrix.transpose_apply] using h
  have hswapB : ∀ x y : Fin N, B y x = -B x y := fun x y ↦ by
    have h := congrFun (congrFun hB x) y; simpa [Matrix.transpose_apply] using h
  have hdiagA : ∀ x : Fin N, A x x = 0 := fun x ↦ by
    have h2 : (2 : ℂ) * A x x = 0 := by linear_combination hswapA x x
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [← Fintype.sum_prod_type']
  let S_lt := (Finset.univ : Finset (Fin N × Fin N)).filter fun q ↦ q.1.val < q.2.val
  let S_gt := (Finset.univ : Finset (Fin N × Fin N)).filter fun q ↦ q.2.val < q.1.val
  let S_eq := (Finset.univ : Finset (Fin N × Fin N)).filter fun q ↦ q.1 = q.2
  have huniv : (Finset.univ : Finset (Fin N × Fin N)) = S_lt ∪ (S_gt ∪ S_eq) := by
    ext q
    simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy q.1.val q.2.val with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Fin.ext h2))
    · exact Or.inr (Or.inl h3)
  have hd1 : Disjoint S_lt (S_gt ∪ S_eq) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h2 with h2 | h2
    · exact lt_asymm h1 h2
    · exact (Nat.ne_of_lt h1) (congrArg Fin.val h2)
  have hd2 : Disjoint S_gt S_eq := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (Nat.ne_of_lt h1) (congrArg Fin.val h2.symm)
  conv_rhs => rw [huniv]
  rw [Finset.sum_union hd1, Finset.sum_union hd2]
  have hsum_eq : ∑ q ∈ S_eq, conj (A q.1 q.2) * B q.1 q.2 = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, hdiagA, map_zero, zero_mul]
  have hsum_gt : ∑ q ∈ S_gt, conj (A q.1 q.2) * B q.1 q.2 =
      ∑ q ∈ S_lt, conj (A q.1 q.2) * B q.1 q.2 := by
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun b hb ↦ ⟨(b.2, b.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hb).2⟩, rfl⟩)
      (fun q _ ↦ by rw [hswapA q.2 q.1, hswapB q.2 q.1, map_neg, neg_mul_neg])
  have hsum_lt : ∑ q ∈ S_lt, conj (A q.1 q.2) * B q.1 q.2 =
      ∑ p : SkewIdx N, conj (A p.1.1 p.1.2) * B p.1.1 p.1.2 := by
    refine (Finset.sum_bij (fun (p : SkewIdx N) _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_eq, add_zero, hsum_gt, hsum_lt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp [skewCoordsSO]
  rw [map_mul, Complex.conj_ofReal]
  calc (((Real.sqrt 2 : ℝ) : ℂ) * conj (A p.1.1 p.1.2)) * (((Real.sqrt 2 : ℝ) : ℂ) * B p.1.1 p.1.2)
      = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * (conj (A p.1.1 p.1.2) *
        B p.1.1 p.1.2) := by ring
    _ = conj (A p.1.1 p.1.2) * B p.1.1 p.1.2 + conj (A p.1.1 p.1.2) * B p.1.1 p.1.2 := by
        rw [hs2_sq]; ring

/-- Exterior-square unitary representation `Λ²(ℂ^N)` of `SONGroup N` on `Fin d → ℂ` for any `d`
matching `Fintype.card (SkewIdx N) = d`, acting by orthogonal conjugation `A ↦ u A uᵀ`. -/
def soSkewRepAux (N d : ℕ) (hd : Fintype.card (SkewIdx N) = d) :
    ContUnitaryRep (SONGroup N) d :=
  let eqv : SkewIdx N ≃ Fin d := Fintype.equivFinOfCardEq hd
  { ρ := fun u ↦ Matrix.of fun i j ↦
      skewCoordsSO (u.1.1 * skewBasisSO (eqv.symm j) * u.1.1ᵀ) (eqv.symm i)
    ρ_one := by
      ext i j
      simp [skewCoordsSO_basis, Matrix.one_apply, eqv.symm.injective.eq_iff]
    ρ_mul := fun u v ↦ by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      let B := skewBasisSO (eqv.symm j)
      have hvB : (v.1.1 * B * v.1.1ᵀ)ᵀ = -(v.1.1 * B * v.1.1ᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          skewBasisSO_skew, neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      have hexp := skewBasisSO_expansion hvB
      have hprod : (u * v).1.1 * B * (u * v).1.1ᵀ =
          ∑ p : SkewIdx N, skewCoordsSO (v.1.1 * B * v.1.1ᵀ) p • (u.1.1 * skewBasisSO p * u.1.1ᵀ) :=
            by
        change (u.1.1 * v.1.1) * B * (u.1.1 * v.1.1)ᵀ = _
        rw [Matrix.transpose_mul]
        have h1 : (u.1.1 * v.1.1) * B * (v.1.1ᵀ * u.1.1ᵀ) = u.1.1 * (v.1.1 * B * v.1.1ᵀ) * u.1.1ᵀ :=
          by
          simp only [Matrix.mul_assoc]
        conv_lhs => rw [h1, ← hexp]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hlin : ∀ (f : SkewIdx N → Matrix (Fin N) (Fin N) ℂ) (c : SkewIdx N → ℂ) (q : SkewIdx N),
          skewCoordsSO (∑ p : SkewIdx N, c p • f p) q = ∑ p : SkewIdx N, c p *
            skewCoordsSO (f p) q := by
        intro f c q
        simp only [skewCoordsSO, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hprod, hlin, ← eqv.symm.sum_comp (fun p ↦
        skewCoordsSO (v.1.1 * B * v.1.1ᵀ) p * skewCoordsSO (u.1.1 * skewBasisSO p *
          u.1.1ᵀ) (eqv.symm i))]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    ρ_unitary := fun u ↦ by
      have huT : u.1.1ᵀ = u.1.1ᴴ := by
        ext a b; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]
        exact (Complex.conj_eq_iff_im.mpr (son_im_eq_zero u b a)).symm
      have hu1 : u.1.1ᴴ * u.1.1 = 1 := (Unitary.mem_iff.mp u.1.2).1
      have hu2 : u.1.1 * u.1.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.1.2
      have hcol_orth : ∀ i j : Fin d,
          (∑ k : Fin d, star (skewCoordsSO (u.1.1 * skewBasisSO (eqv.symm i) *
            u.1.1ᵀ) (eqv.symm k)) *
            skewCoordsSO (u.1.1 * skewBasisSO (eqv.symm j) * u.1.1ᵀ) (eqv.symm k)) =
          if i = j then 1 else 0 := by
        intro i j
        let A := skewBasisSO (eqv.symm i)
        let B := skewBasisSO (eqv.symm j)
        have hAu : (u.1.1 * A * u.1.1ᵀ)ᵀ = -(u.1.1 * A * u.1.1ᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            skewBasisSO_skew, neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        have hBu : (u.1.1 * B * u.1.1ᵀ)ᵀ = -(u.1.1 * B * u.1.1ᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            skewBasisSO_skew, neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        have hsum_eqv : (∑ k : Fin d,
            star (skewCoordsSO (u.1.1 * A * u.1.1ᵀ) (eqv.symm k)) *
              skewCoordsSO (u.1.1 * B * u.1.1ᵀ) (eqv.symm k)) =
            ∑ p : SkewIdx N, conj (skewCoordsSO (u.1.1 * A * u.1.1ᵀ) p) *
              skewCoordsSO (u.1.1 * B * u.1.1ᵀ) p := by
          simp_rw [Complex.star_def]
          exact eqv.symm.sum_comp (fun p ↦
            conj (skewCoordsSO (u.1.1 * A * u.1.1ᵀ) p) * skewCoordsSO (u.1.1 * B * u.1.1ᵀ) p)
        rw [hsum_eqv, skewCoordsSO_parseval hAu hBu]
        have htr : (∑ x : Fin N, ∑ y : Fin N,
            conj ((u.1.1 * A * u.1.1ᵀ) x y) * (u.1.1 * B * u.1.1ᵀ) x y) =
            Matrix.trace ((u.1.1 * A * u.1.1ᵀ)ᴴ * (u.1.1 * B * u.1.1ᵀ)) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.star_def]
          exact Finset.sum_comm
        have htr_inv : Matrix.trace ((u.1.1 * A * u.1.1ᵀ)ᴴ * (u.1.1 * B * u.1.1ᵀ)) =
            Matrix.trace (Aᴴ * B) := by
          rw [huT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          have hm : (u.1.1 * (Aᴴ * u.1.1ᴴ)) * (u.1.1 * B * u.1.1ᴴ) = u.1.1 * (Aᴴ * B) * u.1.1ᴴ := by
            calc (u.1.1 * (Aᴴ * u.1.1ᴴ)) * (u.1.1 * B * u.1.1ᴴ)
                = u.1.1 * Aᴴ * (u.1.1ᴴ * u.1.1) * B * u.1.1ᴴ := by simp only [Matrix.mul_assoc]
              _ = u.1.1 * (Aᴴ * B) * u.1.1ᴴ := by
                  rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hm, Matrix.trace_mul_comm (u.1.1 * (Aᴴ * B)) u.1.1ᴴ, ← Matrix.mul_assoc, hu1,
            Matrix.one_mul]
        have htr_AB : Matrix.trace (Aᴴ * B) =
            ∑ p : SkewIdx N, conj (skewCoordsSO A p) * skewCoordsSO B p := by
          rw [skewCoordsSO_parseval (skewBasisSO_skew _) (skewBasisSO_skew _)]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.star_def]
          exact Finset.sum_comm
        rw [htr, htr_inv, htr_AB]
        rw [Finset.sum_eq_single (eqv.symm i)]
        · rw [skewCoordsSO_basis, ite_eq_left rfl, map_one, one_mul, skewCoordsSO_basis]
          simp [eqv.symm.injective.eq_iff]
        · intro p _ hpi; rw [skewCoordsSO_basis, ite_eq_right hpi, map_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦
        skewCoordsSO (u.1.1 * skewBasisSO (eqv.symm j) * u.1.1ᵀ) (eqv.symm i)
      have hHM : Mᴴ * M = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
          Matrix.one_apply]
        exact hcol_orth i j
      exact mul_eq_one_comm.mp hHM
    ρ_cont := fun i j ↦ by
      have hv : Continuous (fun u : SONGroup N ↦ (u.1.1 : Matrix (Fin N) (Fin N) ℂ)) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hT : Continuous (fun u : SONGroup N ↦ (u.1.1 : Matrix (Fin N) (Fin N) ℂ)ᵀ) :=
        continuous_pi fun a ↦ continuous_pi fun b ↦
          (continuous_apply a).comp ((continuous_apply b).comp hv)
      have hprod : Continuous (fun u : SONGroup N ↦ u.1.1 * skewBasisSO (eqv.symm j) * u.1.1ᵀ) :=
        (hv.mul continuous_const).mul hT
      dsimp [skewCoordsSO]
      exact continuous_const.mul
        ((continuous_apply (eqv.symm i).1.2).comp ((continuous_apply (eqv.symm i).1.1).comp
          hprod)) }

/-- Canonical exterior-square representation `soSkewRep N : ContUnitaryRep (SONGroup N) (N * (N - 1)
  / 2)`. -/
def soSkewRep (N : ℕ) : ContUnitaryRep (SONGroup N) (N * (N - 1) / 2) :=
  soSkewRepAux N (N * (N - 1) / 2) (card_skewIdx_and_symIdx N).2.1

private lemma soDiagFlip_eq_diagonal {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    (soDiagFlip N i j hne).1.1 =
      Matrix.diagonal (fun x : Fin N ↦ if x = i ∨ x = j then (-1 : ℂ) else 1) := by
  ext r c
  have hv := soDiagFlip_mulVec_apply i j hne (Pi.single c 1) r
  rw [Matrix.mulVec_single_one] at hv
  simp only [Matrix.col_apply] at hv
  rw [hv, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hri : r = i
    · subst hri; simp
    · by_cases hrj : r = j
      · subst hrj; simp [hri]
      · simp [hri, hrj]
  · by_cases hri : r = i
    · subst hri; simp [hrc]
    · by_cases hrj : r = j
      · subst hrj; simp [hri, hrc]
      · simp [hri, hrj, hrc]

/-- Full `ℂ`-subspace irreducibility of `Λ²(ℂ^N)` (`soSkewRepAux N d hd`) for all `5 ≤ N`. -/
private theorem soSkewRepAux_isSubspaceIrreducible (N d : ℕ) (hd : Fintype.card (SkewIdx N) = d)
    (hN : 5 ≤ N) :
    IsSubspaceIrreducible (soSkewRepAux N d hd) := by
  have hd_pos : 0 < d := by
    have hcard : N * (N - 1) / 2 = d := (card_skewIdx_and_symIdx N).2.1.symm.trans hd
    have hsub : 4 ≤ N - 1 := by omega
    have hmul : 20 ≤ N * (N - 1) := Nat.mul_le_mul hN hsub
    omega
  refine ⟨hd_pos, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    let eqv : SkewIdx N ≃ Fin d := Fintype.equivFinOfCardEq hd
    let vecToMat (v : Fin d → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
      ∑ i : Fin d, v i • skewBasisSO (eqv.symm i)
    let matToVec (A : Matrix (Fin N) (Fin N) ℂ) : Fin d → ℂ :=
      fun i ↦ skewCoordsSO A (eqv.symm i)
    have hvec_skew : ∀ v, (vecToMat v)ᵀ = -vecToMat v := fun v ↦ by
      dsimp [vecToMat]; rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, skewBasisSO_skew, smul_neg]
    have hmat_vec : ∀ v, matToVec (vecToMat v) = v := fun v ↦ by
      ext i; dsimp [matToVec, vecToMat]
      simp only [skewCoordsSO, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      have h1 : ∀ j : Fin d, ((Real.sqrt 2 : ℝ) : ℂ) *
          (v j * skewBasisSO (eqv.symm j) (eqv.symm i).1.1 (eqv.symm i).1.2) =
          v j * skewCoordsSO (skewBasisSO (eqv.symm j)) (eqv.symm i) := fun j ↦ by
        dsimp [skewCoordsSO]; ring
      simp_rw [h1, skewCoordsSO_basis]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [eqv.symm.injective.ne hji.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hvec_mat : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, Aᵀ = -A → vecToMat (matToVec A) = A :=
      fun {A} hA ↦ by
      dsimp [vecToMat, matToVec]
      rw [eqv.symm.sum_comp (fun p ↦ skewCoordsSO A p • skewBasisSO p)]
      exact skewBasisSO_expansion hA
    have hact_compat : ∀ (g : SONGroup N) {A : Matrix (Fin N) (Fin N) ℂ}, Aᵀ = -A →
        (soSkewRepAux N d hd).ρ g *ᵥ matToVec A = matToVec (g.1.1 * A * g.1.1ᵀ) := by
      intro g A hA; ext i
      simp only [soSkewRepAux, Matrix.mulVec, dotProduct, Matrix.of_apply, matToVec]
      conv_rhs => rw [← hvec_mat hA]
      dsimp [vecToMat, matToVec]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp only [skewCoordsSO, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
      ring
    let inMW (A : Matrix (Fin N) (Fin N) ℂ) : Prop := Aᵀ = -A ∧ matToVec A ∈ W
    have hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B) := fun {A B} hA hB ↦
      ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add], by
        have hlin : matToVec (A + B) = matToVec A + matToVec B := by
          ext i; simp [matToVec, skewCoordsSO, mul_add]
        rw [hlin]; exact W.add_mem hA.2 hB.2⟩
    have hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B) := fun {A B} hA hB ↦
      ⟨by rw [Matrix.transpose_sub, hA.1, hB.1]; abel, by
        have hlin : matToVec (A - B) = matToVec A - matToVec B := by
          ext i; simp [matToVec, skewCoordsSO, mul_sub]
        rw [hlin]; exact W.sub_mem hA.2 hB.2⟩
    have hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A) := fun c {A} hA ↦
      ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], by
        have hlin : matToVec (c • A) = c • matToVec A := by
          ext i; simp [matToVec, skewCoordsSO]; ring
        rw [hlin]; exact W.smul_mem c hA.2⟩
    have hm_act : ∀ (g : SONGroup N) {A}, inMW A → inMW (g.1.1 * A * g.1.1ᵀ) := fun g {A} hA ↦
      ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1,
            neg_mul, Matrix.mul_neg, Matrix.mul_assoc],
       by rw [← hact_compat g hA.1]; exact hW g (matToVec A) hA.2⟩
    -- Obtain a non-zero `A₀` in `inMW` and `p₀ = ⟨(a₀, b₀), _⟩ : SkewIdx N` with `A₀ a₀ b₀ ≠ 0`.
    obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let A₀ := vecToMat v₀
    have hA₀_in : inMW A₀ := ⟨hvec_skew v₀, by dsimp [A₀]; rwa [hmat_vec]⟩
    have hex_p₀ : ∃ p₀ : SkewIdx N, A₀ p₀.1.1 p₀.1.2 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv₀_ne
      rw [← hmat_vec v₀]
      ext i
      dsimp [matToVec, skewCoordsSO]
      rw [show vecToMat v₀ = A₀ from rfl, hall (eqv.symm i), mul_zero]
    obtain ⟨p₀, hp₀_ne⟩ := hex_p₀
    let a₀ : Fin N := p₀.1.1
    let b₀ : Fin N := p₀.1.2
    have hab₀ : a₀ ≠ b₀ := fun h ↦ (Nat.ne_of_lt p₀.2) (congrArg Fin.val h)
    -- Pick 3 distinct indices `k₁, k₂, k₃ ∉ {a₀, b₀}` (possible since `5 ≤ N`!).
    let R₀ := (Finset.univ.erase a₀).erase b₀
    have hR₀_card : 3 ≤ R₀.card := by
      dsimp [R₀]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab₀.symm, Finset.mem_univ b₀⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k₁, hk₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < R₀.card)
    have hk₁_ne_b : k₁ ≠ b₀ := (Finset.mem_erase.mp hk₁_mem).1
    have hk₁_ne_a : k₁ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁_mem).2).1
    let R₁ := R₀.erase k₁
    have hR₁_card : 2 ≤ R₁.card := by dsimp [R₁]; rw [Finset.card_erase_of_mem hk₁_mem]; omega
    obtain ⟨k₂, hk₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < R₁.card)
    have hk₂_ne_k₁ : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem).1
    have hk₂_R₀ : k₂ ∈ R₀ := (Finset.mem_erase.mp hk₂_mem).2
    have hk₂_ne_b : k₂ ≠ b₀ := (Finset.mem_erase.mp hk₂_R₀).1
    have hk₂_ne_a : k₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂_R₀).2).1
    let R₂ := R₁.erase k₂
    have hR₂_card : 1 ≤ R₂.card := by dsimp [R₂]; rw [Finset.card_erase_of_mem hk₂_mem]; omega
    obtain ⟨k₃, hk₃_mem⟩ := Finset.card_pos.mp (by omega : 0 < R₂.card)
    have hk₃_ne_k₂ : k₃ ≠ k₂ := (Finset.mem_erase.mp hk₃_mem).1
    have hk₃_R₁ : k₃ ∈ R₁ := (Finset.mem_erase.mp hk₃_mem).2
    have hk₃_ne_k₁ : k₃ ≠ k₁ := (Finset.mem_erase.mp hk₃_R₁).1
    have hk₃_R₀ : k₃ ∈ R₀ := (Finset.mem_erase.mp hk₃_R₁).2
    have hk₃_ne_b : k₃ ≠ b₀ := (Finset.mem_erase.mp hk₃_R₀).1
    have hk₃_ne_a : k₃ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₃_R₀).2).1
    -- Four sign-flip projections isolating `skewUnit a₀ b₀`!
    let skewUnit (x y : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.vecMulVec (Pi.single x 1) (Pi.single y 1) -
      Matrix.vecMulVec (Pi.single y 1) (Pi.single x 1)
    let g₁ := soDiagFlip N a₀ k₁ hk₁_ne_a.symm
    let g₂ := soDiagFlip N b₀ k₂ hk₂_ne_b.symm
    let g₃ := soDiagFlip N k₁ k₃ hk₃_ne_k₁.symm
    let g₄ := soDiagFlip N k₂ k₃ hk₃_ne_k₂.symm
    let M₁ := A₀ - g₁.1.1 * A₀ * g₁.1.1ᵀ
    have hM₁ : inMW M₁ := hm_sub hA₀_in (hm_act g₁ hA₀_in)
    let M₂ := M₁ - g₂.1.1 * M₁ * g₂.1.1ᵀ
    have hM₂ : inMW M₂ := hm_sub hM₁ (hm_act g₂ hM₁)
    let M₃ := M₂ + g₃.1.1 * M₂ * g₃.1.1ᵀ
    have hM₃ : inMW M₃ := hm_add hM₂ (hm_act g₃ hM₂)
    let M₄ := M₃ + g₄.1.1 * M₃ * g₄.1.1ᵀ
    have hM₄ : inMW M₄ := hm_add hM₃ (hm_act g₄ hM₃)
    have hdiag_conj : ∀ (i j : Fin N) (hne : i ≠ j) (M : Matrix (Fin N) (Fin N) ℂ) (x y : Fin N),
        ((soDiagFlip N i j hne).1.1 * M * (soDiagFlip N i j hne).1.1ᵀ) x y =
          (if x = i ∨ x = j then (-1 : ℂ) else 1) * (if y = i ∨ y = j then (-1 : ℂ) else 1) *
            M x y := by
      intro i j hne M x y
      rw [soDiagFlip_eq_diagonal, Matrix.diagonal_transpose, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
      ring
    have hM₄_eq : M₄ = ((16 : ℂ) * A₀ a₀ b₀) • skewUnit a₀ b₀ := by
      have hA₀_ba : A₀ b₀ a₀ = -A₀ a₀ b₀ := by
        have h := congrFun (congrFun hA₀_in.1 a₀) b₀
        simpa [Matrix.transpose_apply] using h
      ext x y
      dsimp only [M₄, M₃, M₂, M₁, g₁, g₂, g₃, g₄, skewUnit]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.single_apply, smul_eq_mul, hdiag_conj]
      let s₁ (z : Fin N) : ℂ := if z = a₀ ∨ z = k₁ then -1 else 1
      let s₂ (z : Fin N) : ℂ := if z = b₀ ∨ z = k₂ then -1 else 1
      let s₃ (z : Fin N) : ℂ := if z = k₁ ∨ z = k₃ then -1 else 1
      let s₄ (z : Fin N) : ℂ := if z = k₂ ∨ z = k₃ then -1 else 1
      have hfactor : ∀ c : ℂ,
          (c - s₁ x * s₁ y * c - s₂ x * s₂ y * (c - s₁ x * s₁ y * c)) +
          s₃ x * s₃ y * (c - s₁ x * s₁ y * c - s₂ x * s₂ y * (c - s₁ x * s₁ y * c)) +
          s₄ x * s₄ y * ((c - s₁ x * s₁ y * c - s₂ x * s₂ y * (c - s₁ x * s₁ y * c)) +
            s₃ x * s₃ y * (c - s₁ x * s₁ y * c - s₂ x * s₂ y * (c - s₁ x * s₁ y * c))) =
          ((1 - s₁ x * s₁ y) * (1 - s₂ x * s₂ y) * (1 + s₃ x * s₃ y) * (1 + s₄ x * s₄ y)) * c :=
        fun _ ↦ by ring
      change _ = (16 * A₀ a₀ b₀) * ((if x = a₀ then (1 : ℂ) else 0) * (if y = b₀ then 1 else 0) -
        (if x = b₀ then 1 else 0) * (if y = a₀ then 1 else 0))
      rw [hfactor (A₀ x y)]
      by_cases hx_a : x = a₀
      · subst x
        have hsx : s₁ a₀ = -1 ∧ s₂ a₀ = 1 ∧ s₃ a₀ = 1 ∧ s₄ a₀ = 1 := by
          refine ⟨by simp [s₁], ?_, ?_, ?_⟩
          · simp [s₂, hab₀, hk₂_ne_a.symm]
          · simp [s₃, hk₁_ne_a.symm, hk₃_ne_a.symm]
          · simp [s₄, hk₂_ne_a.symm, hk₃_ne_a.symm]
        by_cases hy_b : y = b₀
        · subst y
          have hsy : s₁ b₀ = 1 ∧ s₂ b₀ = -1 ∧ s₃ b₀ = 1 ∧ s₄ b₀ = 1 := by
            refine ⟨by simp [s₁, hab₀.symm, hk₁_ne_b.symm], by simp [s₂], ?_, ?_⟩
            · simp [s₃, hk₁_ne_b.symm, hk₃_ne_b.symm]
            · simp [s₄, hk₂_ne_b.symm, hk₃_ne_b.symm]
          rw [hsx.1, hsx.2.1, hsx.2.2.1, hsx.2.2.2, hsy.1, hsy.2.1, hsy.2.2.1, hsy.2.2.2]
          simp only [hab₀, ↓reduceIte, mul_one, one_mul]
          ring
        · by_cases hy_k₂ : y = k₂
          · subst y
            have hs4y : s₄ k₂ = -1 := by simp [s₄]
            rw [hsx.2.2.2, hs4y]; simp [hy_b, hab₀]
          · have hs2y : s₂ y = 1 := by simp [s₂, hy_b, hy_k₂]
            rw [hsx.2.1, hs2y]; simp [hy_b, hab₀]
      · by_cases hx_b : x = b₀
        · subst x
          have hsx : s₁ b₀ = 1 ∧ s₂ b₀ = -1 ∧ s₃ b₀ = 1 ∧ s₄ b₀ = 1 := by
            refine ⟨by simp [s₁, hab₀.symm, hk₁_ne_b.symm], by simp [s₂], ?_, ?_⟩
            · simp [s₃, hk₁_ne_b.symm, hk₃_ne_b.symm]
            · simp [s₄, hk₂_ne_b.symm, hk₃_ne_b.symm]
          by_cases hy_a : y = a₀
          · subst y
            have hsy : s₁ a₀ = -1 ∧ s₂ a₀ = 1 ∧ s₃ a₀ = 1 ∧ s₄ a₀ = 1 := by
              refine ⟨by simp [s₁], by simp [s₂, hab₀, hk₂_ne_a.symm], ?_, ?_⟩
              · simp [s₃, hk₁_ne_a.symm, hk₃_ne_a.symm]
              · simp [s₄, hk₂_ne_a.symm, hk₃_ne_a.symm]
            rw [hsx.1, hsx.2.1, hsx.2.2.1, hsx.2.2.2, hsy.1, hsy.2.1, hsy.2.2.1, hsy.2.2.2, hA₀_ba]
            simp only [hab₀.symm, ↓reduceIte, mul_one, one_mul]
            ring
          · by_cases hy_k₁ : y = k₁
            · subst y
              have hs3y : s₃ k₁ = -1 := by simp [s₃]
              rw [hsx.2.2.1, hs3y]; simp [hx_a, hy_a]
            · have hs1y : s₁ y = 1 := by simp [s₁, hy_a, hy_k₁]
              rw [hsx.1, hs1y]; simp [hx_a, hy_a]
        · by_cases hx_k₁ : x = k₁
          · subst x
            have hs3x : s₃ k₁ = -1 := by simp [s₃]
            have hs2x : s₂ k₁ = 1 := by simp [s₂, hk₁_ne_b, hk₂_ne_k₁.symm]
            by_cases hy_b2 : y = b₀ ∨ y = k₂
            · have hs3y : s₃ y = 1 := by
                rcases hy_b2 with rfl | rfl
                · simp [s₃, hk₁_ne_b.symm, hk₃_ne_b.symm]
                · simp [s₃, hk₂_ne_k₁, hk₃_ne_k₂.symm]
              rw [hs3x, hs3y]; simp [hx_a, hx_b]
            · push Not at hy_b2
              have hs2y : s₂ y = 1 := by simp [s₂, hy_b2.1, hy_b2.2]
              rw [hs2x, hs2y]; simp [hx_a, hx_b]
          · by_cases hx_k₂ : x = k₂
            · subst x
              have hs4x : s₄ k₂ = -1 := by simp [s₄]
              have hs1x : s₁ k₂ = 1 := by simp [s₁, hk₂_ne_a, hx_k₁]
              by_cases hy_a1 : y = a₀ ∨ y = k₁
              · have hs4y : s₄ y = 1 := by
                  rcases hy_a1 with rfl | rfl
                  · simp [s₄, hk₂_ne_a.symm, hk₃_ne_a.symm]
                  · simp [s₄, hk₂_ne_k₁.symm, hk₃_ne_k₁.symm]
                rw [hs4x, hs4y]; simp [hx_a, hx_b]
              · push Not at hy_a1
                have hs1y : s₁ y = 1 := by simp [s₁, hy_a1.1, hy_a1.2]
                rw [hs1x, hs1y]; simp [hx_a, hx_b]
            · -- `x ∉ {a₀, b₀, k₁, k₂}`, so `s₁ x = 1` and `s₂ x = 1`!
              have hs1x : s₁ x = 1 := by simp [s₁, hx_a, hx_k₁]
              have hs2x : s₂ x = 1 := by simp [s₂, hx_b, hx_k₂]
              by_cases hy_a1 : y = a₀ ∨ y = k₁
              · have hs2y : s₂ y = 1 := by
                  rcases hy_a1 with rfl | rfl
                  · simp [s₂, hab₀, hk₂_ne_a.symm]
                  · simp [s₂, hk₁_ne_b, hk₂_ne_k₁.symm]
                rw [hs2x, hs2y]; simp [hx_a, hx_b]
              · push Not at hy_a1
                have hs1y : s₁ y = 1 := by simp [s₁, hy_a1.1, hy_a1.2]
                rw [hs1x, hs1y]; simp [hx_a, hx_b]
    have hc_ne : (16 : ℂ) * A₀ a₀ b₀ ≠ 0 := mul_ne_zero (by norm_num) hp₀_ne
    have hunit_a0b0 : inMW (skewUnit a₀ b₀) := by
      have h := hm_smul ((16 : ℂ) * A₀ a₀ b₀)⁻¹ hM₄
      rwa [hM₄_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h
    -- Rotate `skewUnit a₀ b₀` to EVERY `skewUnit x y` (`x ≠ y`) via `vecMulVec` covariance!
    have hconj_vecMulVec : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ),
        M * Matrix.vecMulVec u v * Mᵀ = Matrix.vecMulVec (M *ᵥ u) (M *ᵥ v) := by
      intro M u v; ext x y
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hskew_swap : ∀ x y : Fin N, skewUnit y x = -skewUnit x y := fun x y ↦ by
      dsimp [skewUnit]; abel
    have hrot_second : ∀ {x y z : Fin N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
        inMW (skewUnit x y) → inMW (skewUnit x z) := by
      intro x y z hxy hxz hyz hxy_in
      let g := soRot2D N y z hyz (Real.pi / 2)
      have hgx : g.1.1 *ᵥ Pi.single x (1 : ℂ) = Pi.single x (1 : ℂ) := by
        ext s; rw [soRot2D_mulVec_apply]
        by_cases hsy : s = y
        · subst s; simp [hxz, hxy.symm, Real.cos_pi_div_two, Real.sin_pi_div_two]
        · by_cases hsz : s = z
          · subst s; simp [hsy, hxy.symm, hxz.symm, Real.cos_pi_div_two, Real.sin_pi_div_two]
          · simp [hsy, hsz]
      have hgy : g.1.1 *ᵥ Pi.single y (1 : ℂ) = Pi.single z (1 : ℂ) := by
        ext s; rw [soRot2D_mulVec_apply]
        by_cases hsy : s = y
        · subst s; simp [hyz, Real.cos_pi_div_two, Real.sin_pi_div_two]
        · by_cases hsz : s = z
          · subst s; simp [hsy, Real.cos_pi_div_two, Real.sin_pi_div_two]
          · simp [hsy, hsz]
      have hact_eq : g.1.1 * skewUnit x y * g.1.1ᵀ = skewUnit x z := by
        dsimp [skewUnit]
        rw [Matrix.mul_sub, Matrix.sub_mul, hconj_vecMulVec, hconj_vecMulVec, hgx, hgy]
      exact hact_eq ▸ hm_act g hxy_in
    have hall_a0 : ∀ y : Fin N, y ≠ a₀ → inMW (skewUnit a₀ y) := fun y hya ↦ by
      by_cases hyb : y = b₀
      · subst hyb; exact hunit_a0b0
      · exact hrot_second hab₀ hya.symm (Ne.symm hyb) hunit_a0b0
    have hall_skew : ∀ (x y : Fin N), x ≠ y → inMW (skewUnit x y) := fun x y hxy ↦ by
      by_cases hxa : x = a₀
      · subst hxa; exact hall_a0 y hxy.symm
      · by_cases hya : y = a₀
        · subst hya
          have h := hm_smul (-1 : ℂ) (hall_a0 x hxy)
          rwa [neg_one_smul, ← hskew_swap] at h
        · have h_ya : inMW (skewUnit y a₀) := by
            have h := hm_smul (-1 : ℂ) (hall_a0 y hya)
            rwa [neg_one_smul, ← hskew_swap] at h
          have h_yx : inMW (skewUnit y x) := hrot_second hya hxy.symm (Ne.symm hxa) h_ya
          have h := hm_smul (-1 : ℂ) h_yx
          rwa [neg_one_smul, ← hskew_swap] at h
    -- Every `skewBasisSO p` lies in `inMW`, hence every `Pi.single i 1 ∈ W`!
    have hbasis_W : ∀ i : Fin d, Pi.single i (1 : ℂ) ∈ W := fun i ↦ by
      let p := eqv.symm i
      have hp_ne : p.1.1 ≠ p.1.2 := fun h ↦ (Nat.ne_of_lt p.2) (congrArg Fin.val h)
      have hp_eq : skewBasisSO p = ((1 / Real.sqrt 2 : ℝ) : ℂ) • skewUnit p.1.1 p.1.2 := by
        ext x y
        simp only [skewBasisSO, skewUnit, Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply,
          Matrix.vecMulVec_apply, Pi.single_apply, Complex.real_smul, smul_eq_mul]
        by_cases h1 : x = p.1.1 ∧ y = p.1.2
        · rcases h1 with ⟨rfl, rfl⟩; simp [hp_ne, hp_ne.symm]
        · by_cases h2 : x = p.1.2 ∧ y = p.1.1
          · rcases h2 with ⟨rfl, rfl⟩; simp [hp_ne, hp_ne.symm]
          · simp [h1, h2]
            by_cases hx1 : x = p.1.1
            · subst hx1
              have hy2 : y ≠ p.1.2 := fun h ↦ h1 ⟨rfl, h⟩
              simp [hy2, hp_ne]
            · by_cases hx2 : x = p.1.2
              · subst hx2
                have hy1 : y ≠ p.1.1 := fun h ↦ h2 ⟨rfl, h⟩
                simp [hx1, hy1]
              · simp [hx1, hx2]
      have hp_in : inMW (skewBasisSO p) := hp_eq ▸ hm_smul _ (hall_skew p.1.1 p.1.2 hp_ne)
      have hvec_eq : matToVec (skewBasisSO p) = Pi.single i 1 := by
        ext j; dsimp [matToVec, p]; rw [skewCoordsSO_basis]
        simp [Pi.single_apply, eqv.symm.injective.eq_iff, eq_comm]
      exact hvec_eq ▸ hp_in.2
    rw [eq_top_iff]; intro u _
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℂ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    exact Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) (hbasis_W i)

/-- Exterior-square `CompactNonAbelianGaugeCarrier (SONGroup N) d` for `5 ≤ N` and `Fintype.card
  (SkewIdx N) = d`. -/
def soSkewCarrierAux (N d : ℕ) (hd : Fintype.card (SkewIdx N) = d) (hN : 5 ≤ N) :
    CompactNonAbelianGaugeCarrier (SONGroup N) d where
  rep := soSkewRepAux N d hd
  two_le_dim := by
    have hcard : N * (N - 1) / 2 = d := (card_skewIdx_and_symIdx N).2.1.symm.trans hd
    have hsub : 4 ≤ N - 1 := by omega
    have hmul : 20 ≤ N * (N - 1) := Nat.mul_le_mul hN hsub
    omega
  subspace_irred := soSkewRepAux_isSubspaceIrreducible N d hd hN

private lemma soSkewRepAux_ker_eq_center (N d : ℕ) (hd : Fintype.card (SkewIdx N) = d) (hN : 5 ≤
  N) :
    repKer (soSkewRepAux N d hd) = Subgroup.center (SONGroup N) := by
  have hle : repKer (soSkewRepAux N d hd) ≤ Subgroup.center (SONGroup N) :=
    (repKer_le_center_of_simple
      (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega))
      (soSkewCarrierAux N d hd hN)).1
  have hge : Subgroup.center (SONGroup N) ≤ repKer (soSkewRepAux N d hd) := by
    intro z hz
    have hschur := (sonFundRep_isSubspaceIrreducible N (by omega)).toIsSchurIrreducible
    obtain ⟨c, hc⟩ := hschur z.1.1 fun g ↦
      congrArg (fun x : SONGroup N ↦ x.1.1) (Subgroup.mem_center_iff.mp hz g)
    have hc_im : c.im = 0 := by
      have hi := son_im_eq_zero z ⟨0, by omega⟩ ⟨0, by omega⟩
      rw [hc] at hi; simpa using hi
    have hc_sq : c * c = 1 := by
      have hu : z.1.1 * z.1.1ᴴ = 1 := (Unitary.mem_iff.mp z.1.2).2
      rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.mul_one, smul_smul] at hu
      have h00 := congrFun (congrFun hu ⟨0, by omega⟩) ⟨0, by omega⟩
      simpa [Matrix.smul_apply, Matrix.one_apply_eq, Complex.star_def,
        Complex.conj_eq_iff_im.mpr hc_im] using h00
    rw [mem_repKer_iff]
    ext i j
    simp only [soSkewRepAux, Matrix.of_apply, hc, Matrix.transpose_smul, Matrix.transpose_one,
      Algebra.smul_mul_assoc, Matrix.one_mul, Algebra.mul_smul_comm, Matrix.mul_one, smul_smul,
      hc_sq, one_smul, skewCoordsSO_basis]
    simp [Matrix.one_apply]
  exact le_antisymm hle hge

/-- Normal central subgroup `ker(soSkewRep N) ◁ SONGroup N` defined uniformly for all `N : ℕ`. -/
def soSkewKer (N : ℕ) : Subgroup (SONGroup N) :=
  if 5 ≤ N then repKer (soSkewRep N) else ⊥

instance instNormalSOSkewKer (N : ℕ) : (soSkewKer N).Normal := by
  unfold soSkewKer; split_ifs <;> infer_instance

private lemma isClosed_soSkewKer (N : ℕ) : IsClosed (soSkewKer N : Set (SONGroup N)) := by
  unfold soSkewKer; split_ifs
  · exact isClosed_repKer _
  · change IsClosed {(1 : SONGroup N)}; exact isClosed_singleton

private lemma finite_soSkewKer (N : ℕ) : (soSkewKer N : Set (SONGroup N)).Finite := by
  unfold soSkewKer; split_ifs with hN
  · exact (repKer_le_center_of_simple
      (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega))
      (soSkewCarrierAux N (N * (N - 1) / 2) (card_skewIdx_and_symIdx N).2.1 hN)).2
  · change ({(1 : SONGroup N)} : Set (SONGroup N)).Finite; exact Set.finite_singleton 1

/-- The concrete projective orthogonal compact Lie group `PSOGroup N = SONGroup N ⧸ soSkewKer N`
(for even `N ≥ 6`, `soSkewKer N = {±I_N}`, realizing both `psoDodd` at `N = 4k + 2` and `psoDeven`
at `N = 4k`). -/
def PSOGroup (N : ℕ) : Type :=
  SONGroup N ⧸ soSkewKer N

instance instGroupPSOGroup (N : ℕ) : Group (PSOGroup N) :=
  QuotientGroup.Quotient.group (soSkewKer N)
instance instTopologicalSpacePSOGroup (N : ℕ) : TopologicalSpace (PSOGroup N) :=
  QuotientGroup.instTopologicalSpace (soSkewKer N)
instance instIsTopologicalGroupPSOGroup (N : ℕ) : IsTopologicalGroup (PSOGroup N) :=
  QuotientGroup.instIsTopologicalGroup (soSkewKer N)
instance instCompactSpacePSOGroup (N : ℕ) : CompactSpace (PSOGroup N) :=
  Quotient.compactSpace
instance instT2SpacePSOGroup (N : ℕ) : T2Space (PSOGroup N) :=
  t2Space_quotient_of_isClosed (soSkewKer N) (isClosed_soSkewKer N)
instance instSecondCountablePSOGroup (N : ℕ) : SecondCountableTopology (PSOGroup N) :=
  secondCountable_quotient (soSkewKer N)
instance instMeasurableSpacePSOGroup (N : ℕ) : MeasurableSpace (PSOGroup N) :=
  QuotientGroup.measurableSpace (soSkewKer N)
instance instBorelSpacePSOGroup (N : ℕ) : BorelSpace (PSOGroup N) :=
  borelSpace_quotient_of_finite (soSkewKer N) (finite_soSkewKer N)

/-- Canonical continuous surjective central cover `psoCover N : SONGroup N →* PSOGroup N`. -/
def psoCover (N : ℕ) : SONGroup N →* PSOGroup N :=
  QuotientGroup.mk' (soSkewKer N)

lemma continuous_psoCover (N : ℕ) : Continuous (psoCover N) := continuous_quotient_mk'
lemma surjective_psoCover (N : ℕ) : Function.Surjective (psoCover N) := QuotientGroup.mk_surjective

lemma psoCover_ker_spec (N : ℕ) (hN : 6 ≤ N) (heven : Even N) :
    (psoCover N).ker = Subgroup.center (SONGroup N) ∧
    Nat.card (psoCover N).ker = 2 := by
  have h1 : (psoCover N).ker = soSkewKer N := QuotientGroup.ker_mk' (soSkewKer N)
  have h2 : soSkewKer N = repKer (soSkewRep N) := ite_eq_left (by omega)
  have h3 : repKer (soSkewRep N) = Subgroup.center (SONGroup N) :=
    soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 (by omega)
  rw [h1, h2, h3]
  exact ⟨rfl, son_center_even N (by omega) heven⟩

private lemma card_skewIdx_psoDodd (k : ℕ) :
    Fintype.card (SkewIdx (4 * k + 2)) = (2 * k + 1) * (4 * k + 1) := by
  have h := (card_skewIdx_and_symIdx (4 * k + 2)).1
  have h2 : (4 * k + 2) * (4 * k + 2) = 2 * ((2 * k + 1) * (4 * k + 1)) + (4 * k + 2) := by ring
  rw [h2] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)

private lemma card_skewIdx_psoDeven (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (SkewIdx (4 * k)) = 2 * k * (4 * k - 1) := by
  have h := (card_skewIdx_and_symIdx (4 * k)).1
  cases k with
  | zero => omega
  | succ m =>
      have hsub : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
      rw [hsub]
      have h2 : (4 * (m + 1)) * (4 * (m + 1)) = 2 * (2 * (m + 1) * (4 * m + 3)) + 4 * (m + 1) := by
        ring
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)

/-- For every `k ≥ 2`, `PSOGroup (4 * k + 2)` inhabits `IsCompactConnectedSimpleLieGroup` with
`quotientDatum = (CompactSimpleGaugeFamily.psoDodd k hk).toCentralQuotientDatum` (`D_{2k+1}`, `|π_1|
= 4`, `|Z| = 1`). -/
def psoDoddIsCompactConnectedSimpleLieGroup (k : ℕ) (hk : 2 ≤ k) :
    IsCompactConnectedSimpleLieGroup (PSOGroup (4 * k + 2)) := by
  let N := 4 * k + 2
  let d := (2 * k + 1) * (4 * k + 1)
  have hN5 : 5 ≤ N := by omega
  have heven : Even N := ⟨2 * k + 1, by omega⟩
  let C := soSkewCarrierAux N d (card_skewIdx_psoDodd k) hN5
  have hker_C : repKer C.rep = Subgroup.center (SONGroup N) :=
    soSkewRepAux_ker_eq_center N d (card_skewIdx_psoDodd k) hN5
  have hker_S : soSkewKer N = Subgroup.center (SONGroup N) :=
    (ite_eq_left hN5).trans (soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 hN5)
  let eG : (SONGroup N ⧸ repKer C.rep) ≃* PSOGroup N :=
    QuotientGroup.quotientMulEquivOfEq (hker_C.trans hker_S.symm)
  let : T2Space (SONGroup N ⧸ repKer C.rep) := t2Space_quotient_of_isClosed _ (isClosed_repKer _)
  let : SecondCountableTopology (SONGroup N ⧸ repKer C.rep) := secondCountable_quotient _
  let : BorelSpace (SONGroup N ⧸ repKer C.rep) := borelSpace_quotient_of_finite _
    (repKer_le_center_of_simple (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega)) C).2
  have hcard2 : Nat.card (repKer C.rep) = 2 := hker_C ▸ son_center_even N (by omega) heven
  have hL_cent : (sonIsCompactConnectedSimpleLieGroup N (by
    omega) (by omega)).quotientDatum.centerOrder = 2 := by
    rw [← (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega)).hCenter_card]
    exact son_center_even N (by omega) heven
  let L0 := centralQuotientIsCompactConnectedSimpleLieGroup
    (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega))
    C
    (CompactSimpleGaugeFamily.psoDodd k hk)
    (by rw [hcard2, hL_cent]; rfl) (by rw [hcard2]; decide)
  obtain ⟨hcont_fwd, hcont_inv⟩ := continuous_quotientMulEquivOfEq (hker_C.trans hker_S.symm)
  exact transportSimpleLieGroupOfMulEquiv L0 eG hcont_fwd hcont_inv

/-- Concrete faithful `(2k + 1)(4k + 1)`-dimensional adjoint carrier on `PSOGroup (4 * k + 2)` (`k ≥
  2`). -/
def psoDoddFaithfulGaugeCarrier (k : ℕ) (hk : 2 ≤ k) :
    FaithfulGaugeCarrier (PSOGroup (4 * k + 2)) ((2 * k + 1) * (4 * k + 1)) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (psoDoddIsCompactConnectedSimpleLieGroup k hk) (by
    let N := 4 * k + 2
    let d := (2 * k + 1) * (4 * k + 1)
    have hN5 : 5 ≤ N := by omega
    let C := soSkewCarrierAux N d (card_skewIdx_psoDodd k) hN5
    have hker_C : repKer C.rep = Subgroup.center (SONGroup N) :=
      soSkewRepAux_ker_eq_center N d (card_skewIdx_psoDodd k) hN5
    have hker_S : soSkewKer N = Subgroup.center (SONGroup N) :=
      (ite_eq_left hN5).trans (soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 hN5)
    let eG : (SONGroup N ⧸ repKer C.rep) ≃* PSOGroup N :=
      QuotientGroup.quotientMulEquivOfEq (hker_C.trans hker_S.symm)
    have hinj0 := quotientContUnitaryRep_injective_of_eq_ker C.rep (repKer C.rep)
      (fun n hn ↦ (mem_repKer_iff _ n).mp hn)
      (fun g hg ↦ (mem_repKer_iff _ g).mpr hg)
    exact hinj0.comp eG.symm.injective)

/-- For every `k ≥ 2`, `PSOGroup (4 * k)` inhabits `IsCompactConnectedSimpleLieGroup` with
`quotientDatum = (CompactSimpleGaugeFamily.psoDeven k hk).toCentralQuotientDatum` (`D_{2k}`, `|π_1|
= 4`, `|Z| = 1`). -/
def psoDevenIsCompactConnectedSimpleLieGroup (k : ℕ) (hk : 2 ≤ k) :
    IsCompactConnectedSimpleLieGroup (PSOGroup (4 * k)) := by
  let N := 4 * k
  let d := 2 * k * (4 * k - 1)
  have hN5 : 5 ≤ N := by omega
  have heven : Even N := ⟨2 * k, by omega⟩
  let C := soSkewCarrierAux N d (card_skewIdx_psoDeven k (by omega)) hN5
  have hker_C : repKer C.rep = Subgroup.center (SONGroup N) :=
    soSkewRepAux_ker_eq_center N d (card_skewIdx_psoDeven k (by omega)) hN5
  have hker_S : soSkewKer N = Subgroup.center (SONGroup N) :=
    (ite_eq_left hN5).trans (soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 hN5)
  let eG : (SONGroup N ⧸ repKer C.rep) ≃* PSOGroup N :=
    QuotientGroup.quotientMulEquivOfEq (hker_C.trans hker_S.symm)
  let : T2Space (SONGroup N ⧸ repKer C.rep) := t2Space_quotient_of_isClosed _ (isClosed_repKer _)
  let : SecondCountableTopology (SONGroup N ⧸ repKer C.rep) := secondCountable_quotient _
  let : BorelSpace (SONGroup N ⧸ repKer C.rep) := borelSpace_quotient_of_finite _
    (repKer_le_center_of_simple (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega)) C).2
  have hcard2 : Nat.card (repKer C.rep) = 2 := hker_C ▸ son_center_even N (by omega) heven
  have hL_cent : (sonIsCompactConnectedSimpleLieGroup N (by
    omega) (by omega)).quotientDatum.centerOrder = 2 := by
    rw [← (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega)).hCenter_card]
    exact son_center_even N (by omega) heven
  let L0 := centralQuotientIsCompactConnectedSimpleLieGroup
    (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega))
    C
    (CompactSimpleGaugeFamily.psoDeven k hk)
    (by rw [hcard2, hL_cent]; rfl) (by rw [hcard2]; decide)
  obtain ⟨hcont_fwd, hcont_inv⟩ := continuous_quotientMulEquivOfEq (hker_C.trans hker_S.symm)
  exact transportSimpleLieGroupOfMulEquiv L0 eG hcont_fwd hcont_inv

/-- Concrete faithful `2k(4k - 1)`-dimensional adjoint carrier on `PSOGroup (4 * k)` (`k ≥ 2`). -/
def psoDevenFaithfulGaugeCarrier (k : ℕ) (hk : 2 ≤ k) :
    FaithfulGaugeCarrier (PSOGroup (4 * k)) (2 * k * (4 * k - 1)) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (psoDevenIsCompactConnectedSimpleLieGroup k hk) (by
    let N := 4 * k
    let d := 2 * k * (4 * k - 1)
    have hN5 : 5 ≤ N := by omega
    let C := soSkewCarrierAux N d (card_skewIdx_psoDeven k (by omega)) hN5
    have hker_C : repKer C.rep = Subgroup.center (SONGroup N) :=
      soSkewRepAux_ker_eq_center N d (card_skewIdx_psoDeven k (by omega)) hN5
    have hker_S : soSkewKer N = Subgroup.center (SONGroup N) :=
      (ite_eq_left hN5).trans (soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 hN5)
    let eG : (SONGroup N ⧸ repKer C.rep) ≃* PSOGroup N :=
      QuotientGroup.quotientMulEquivOfEq (hker_C.trans hker_S.symm)
    have hinj0 := quotientContUnitaryRep_injective_of_eq_ker C.rep (repKer C.rep)
      (fun n hn ↦ (mem_repKer_iff _ n).mp hn)
      (fun g hg ↦ (mem_repKer_iff _ g).mpr hg)
    exact hinj0.comp eG.symm.injective)

/-- Unified even-dimension `IsCompactConnectedSimpleLieGroup (PSOGroup N)` (`N ≥ 6`, `Even N`,
  `CS6`). -/
def psoEvenIsCompactConnectedSimpleLieGroup (N : ℕ) (hN : 6 ≤ N) (heven : Even N) :
    IsCompactConnectedSimpleLieGroup (PSOGroup N) := by
  let d := N * (N - 1) / 2
  have hN5 : 5 ≤ N := by omega
  let C := soSkewCarrierAux N d (card_skewIdx_and_symIdx N).2.1 hN5
  have hker_C : repKer C.rep = Subgroup.center (SONGroup N) :=
    soSkewRepAux_ker_eq_center N d (card_skewIdx_and_symIdx N).2.1 hN5
  have hker_S : soSkewKer N = Subgroup.center (SONGroup N) :=
    (ite_eq_left hN5).trans (soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 hN5)
  let eG : (SONGroup N ⧸ repKer C.rep) ≃* PSOGroup N :=
    QuotientGroup.quotientMulEquivOfEq (hker_C.trans hker_S.symm)
  let _ : T2Space (SONGroup N ⧸ repKer C.rep) := t2Space_quotient_of_isClosed _ (isClosed_repKer _)
  let _ : SecondCountableTopology (SONGroup N ⧸ repKer C.rep) := secondCountable_quotient _
  let _ : BorelSpace (SONGroup N ⧸ repKer C.rep) := borelSpace_quotient_of_finite _
    (repKer_le_center_of_simple (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega)) C).2
  have hcard2 : Nat.card (repKer C.rep) = 2 := hker_C ▸ son_center_even N (by omega) heven
  have hL_cent : (sonIsCompactConnectedSimpleLieGroup N (by
    omega) (by omega)).quotientDatum.centerOrder = 2 := by
    rw [← (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega)).hCenter_card]
    exact son_center_even N (by omega) heven
  let F_N : CompactSimpleGaugeFamily :=
    if h4 : Even (N / 2) then
      CompactSimpleGaugeFamily.psoDeven (N / 4)
        (by rcases heven with ⟨m, hm⟩; rcases h4 with ⟨q, hq⟩; omega)
    else if _ : N = 6 then
      CompactSimpleGaugeFamily.suQuot 3 4 (by decide) (by decide) (by decide)
    else
      CompactSimpleGaugeFamily.psoDodd ((N - 2) / 4)
        (by rcases heven with ⟨m, hm⟩; rcases Nat.not_even_iff_odd.mp h4 with ⟨q, hq⟩; omega)
  have hF_cent : F_N.centerOrder = 1 := by
    dsimp [F_N]
    split_ifs <;> simp [CompactSimpleGaugeFamily.centerOrder]
  let L0 := centralQuotientIsCompactConnectedSimpleLieGroup
    (sonIsCompactConnectedSimpleLieGroup N (by omega) (by omega))
    C F_N (by rw [hcard2, hF_cent, hL_cent]) (by rw [hcard2]; decide)
  obtain ⟨hcont_fwd, hcont_inv⟩ := continuous_quotientMulEquivOfEq (hker_C.trans hker_S.symm)
  exact transportSimpleLieGroupOfMulEquiv L0 eG hcont_fwd hcont_inv

/-- Unified `N(N - 1) / 2`-dimensional faithful carrier on `PSOGroup N` (`N ≥ 6`, `Even N`, `CS6`).
-/
def psoEvenFaithfulGaugeCarrier (N : ℕ) (hN : 6 ≤ N) (heven : Even N) :
    FaithfulGaugeCarrier (PSOGroup N) (N * (N - 1) / 2) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (psoEvenIsCompactConnectedSimpleLieGroup N hN heven) (by
    let d := N * (N - 1) / 2
    have hN5 : 5 ≤ N := by omega
    let C := soSkewCarrierAux N d (card_skewIdx_and_symIdx N).2.1 hN5
    have hker_C : repKer C.rep = Subgroup.center (SONGroup N) :=
      soSkewRepAux_ker_eq_center N d (card_skewIdx_and_symIdx N).2.1 hN5
    have hker_S : soSkewKer N = Subgroup.center (SONGroup N) :=
      (ite_eq_left hN5).trans (soSkewRepAux_ker_eq_center N _ (card_skewIdx_and_symIdx N).2.1 hN5)
    let eG : (SONGroup N ⧸ repKer C.rep) ≃* PSOGroup N :=
      QuotientGroup.quotientMulEquivOfEq (hker_C.trans hker_S.symm)
    have hinj0 := quotientContUnitaryRep_injective_of_eq_ker C.rep (repKer C.rep)
      (fun n hn ↦ (mem_repKer_iff _ n).mp hn)
      (fun g hg ↦ (mem_repKer_iff _ g).mpr hg)
    exact hinj0.comp eG.symm.injective)

/-- Continuity and central kernel specification of `spin4kToSO` (`Spin(4k) →* SO(4k)`), plus the
composed `4`-to-`1` universal covers `spin4k2ToPSO` and `spin4kToPSO`. -/
private lemma continuous_spin4kToSO {k : ℕ} (hk : 2 ≤ k) : Continuous (spin4kToSO k hk) := by
  have hv : Continuous (fun u : Spin4kGroup k ↦ (u.1.1 : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 *
    k))) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hvH : Continuous (fun u : Spin4kGroup k ↦ (u.1.1 : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 *
    k))) ℂ)ᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hv))
  have hmat : Continuous (fun u : Spin4kGroup k ↦ (spin4kToSO k hk u).1.1) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    change Continuous (fun u : Spin4kGroup k ↦
      (((1 / (2 : ℝ) ^ (2 * k)) * frobInner (cliffordGamma k a) (u.1.1 * cliffordGamma k b *
        u.1.1ᴴ) : ℝ) : ℂ))
    have hc_prod : Continuous (fun u : Spin4kGroup k ↦ u.1.1 * cliffordGamma k b * u.1.1ᴴ) :=
      (hv.mul continuous_const).mul hvH
    have hc_frob : Continuous (fun u : Spin4kGroup k ↦
        frobInner (cliffordGamma k a) (u.1.1 * cliffordGamma k b * u.1.1ᴴ)) := by
      simp only [frobInner_apply_sum]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const.mul ((Complex.continuous_re.comp ((continuous_apply j).comp
          ((continuous_apply i).comp hc_prod))))).add
        (continuous_const.mul ((Complex.continuous_im.comp ((continuous_apply j).comp
          ((continuous_apply i).comp hc_prod)))))
    exact Complex.continuous_ofReal.comp (continuous_const.mul hc_frob)
  exact (hmat.subtype_mk _).subtype_mk _

private lemma spin4kToSO_ker_spec (k : ℕ) (hk : 2 ≤ k) :
    (spin4kToSO k hk).ker ≤ Subgroup.center (Spin4kGroup k) ∧
    Nat.card (spin4kToSO k hk).ker = 2 := by
  obtain ⟨hsurj, hcent⟩ := spin4kToSO_surjective_and_center k hk
  have hle : (spin4kToSO k hk).ker ≤ Subgroup.center (Spin4kGroup k) := by
    rw [← hcent, ← MonoidHom.comap_bot]
    exact Subgroup.comap_mono bot_le
  refine ⟨hle, ?_⟩
  -- Map `Z(Spin(4k))` into `SO(4k)` with range `Z(SO(4k))`: kernel is `(spin4kToSO k hk).ker`,
  -- orders are `4 = 2 * |ker|`!
  let f : Subgroup.center (Spin4kGroup k) →* SONGroup (4 * k) :=
    { toFun := fun z ↦ spin4kToSO k hk z.1
      map_one' := map_one _
      map_mul' := fun a b ↦ map_mul _ a.1 b.1 }
  have : f.ker.Normal := f.normal_ker
  have hrange : f.range = Subgroup.center (SONGroup (4 * k)) := by
    ext R
    simp only [f, MonoidHom.mem_range, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · rintro ⟨⟨u, huZ⟩, rfl⟩
      rw [← hcent] at huZ
      exact huZ
    · intro hR
      obtain ⟨u, rfl⟩ := hsurj R
      exact ⟨⟨u, by rw [← hcent]; exact hR⟩, rfl⟩
  let ek : f.ker ≃ (spin4kToSO k hk).ker :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hle u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eqQ : (Subgroup.center (Spin4kGroup k) ⧸ f.ker) ≃* f.range :=
    QuotientGroup.quotientKerEquivRange f
  have hcard_range : Nat.card f.range = 2 := by
    rw [hrange]
    exact son_center_even (4 * k) (by omega) ⟨2 * k, by omega⟩
  have hcZ := spin4k_center_card k hk
  have : Finite (Subgroup.center (Spin4kGroup k)) := Nat.finite_of_card_ne_zero (by omega)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [hcZ, Nat.card_congr eqQ.toEquiv, hcard_range, Nat.card_congr ek] at hlag
  omega

/-- Canonical `4`-sheeted universal cover `spin4k2ToPSO k hk : Spin4k2Group k →* PSOGroup (4 * k +
  2)`. -/
def spin4k2ToPSO (k : ℕ) (hk : 2 ≤ k) : Spin4k2Group k →* PSOGroup (4 * k + 2) :=
  (psoCover (4 * k + 2)).comp (spin4k2ToSO k hk)

private lemma spin4k2ToPSO_spec (k : ℕ) (hk : 2 ≤ k) :
    Continuous (spin4k2ToPSO k hk) ∧
    Function.Surjective (spin4k2ToPSO k hk) ∧
    (spin4k2ToPSO k hk).ker ≤ Subgroup.center (Spin4k2Group k) ∧
    Nat.card (spin4k2ToPSO k hk).ker = 4 := by
  refine ⟨(continuous_psoCover _).comp (continuous_spin4k2ToSO k hk),
    (surjective_psoCover _).comp (surjective_spin4k2ToSO k hk), ?_⟩
  have hker_pso := (psoCover_ker_spec (4 * k + 2) (by omega) ⟨2 * k + 1, by omega⟩).1
  let S := spin4k2CliffordSystem k
  let e := spin4k2DiracEquivWeyl k hk
  obtain ⟨_, hcent⟩ := cliffSpinToSO_surjective_and_center S (by omega) Nat.one_le_two_pow
  have hker_eq : (spin4k2ToPSO k hk).ker = Subgroup.center (Spin4k2Group k) := by
    ext q
    simp only [spin4k2ToPSO, MonoidHom.mem_ker, MonoidHom.comp_apply]
    change q ∈ (psoCover (4 * k + 2)).ker.comap (spin4k2ToSO k hk) ↔ _
    rw [hker_pso, Subgroup.mem_comap]
    constructor
    · intro hq
      have hpre : e.symm q ∈ (Subgroup.center (SONGroup (4 * k +
        2))).comap (cliffSpinToSO S Nat.one_le_two_pow) := hq
      rw [hcent] at hpre
      rw [Subgroup.mem_center_iff]
      intro r
      simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hpre (e.symm r))
    · intro hq
      rw [Subgroup.mem_center_iff]
      intro R
      obtain ⟨r, rfl⟩ := surjective_spin4k2ToSO k hk R
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hq r]
  rw [hker_eq]
  exact ⟨le_rfl, (spin4k2IsCompactConnectedSimpleLieGroup k hk).hCenter_card⟩

/-- Canonical `4`-sheeted universal cover `spin4kToPSO k hk : Spin4kGroup k →* PSOGroup (4 * k)`. -/
def spin4kToPSO (k : ℕ) (hk : 2 ≤ k) : Spin4kGroup k →* PSOGroup (4 * k) :=
  (psoCover (4 * k)).comp (spin4kToSO k hk)

private lemma spin4kToPSO_spec (k : ℕ) (hk : 2 ≤ k) :
    Continuous (spin4kToPSO k hk) ∧
    Function.Surjective (spin4kToPSO k hk) ∧
    (spin4kToPSO k hk).ker ≤ Subgroup.center (Spin4kGroup k) ∧
    Nat.card (spin4kToPSO k hk).ker = 4 := by
  refine ⟨(continuous_psoCover _).comp (continuous_spin4kToSO hk),
    (surjective_psoCover _).comp (spin4kToSO_surjective_and_center k hk).1, ?_⟩
  have hker_pso := (psoCover_ker_spec (4 * k) (by omega) ⟨2 * k, by omega⟩).1
  have hcent := (spin4kToSO_surjective_and_center k hk).2
  have hker_eq : (spin4kToPSO k hk).ker = Subgroup.center (Spin4kGroup k) := by
    change (psoCover (4 * k)).ker.comap (spin4kToSO k hk) = _
    rw [hker_pso, hcent]
  rw [hker_eq]
  exact ⟨le_rfl, spin4k_center_card k hk⟩

/-! ### 6b. Cyclic Quotients `SUNQuotientGroup r m = SU(r+1) ⧸ ℤ_m` via `Λ^m(ℂ^{r+1})` & Adjoint
  `PSU(r+1)` -/

/-- Dimension cast helper for `ContUnitaryRep G d`. -/
private def castContUnitaryRep {G : Type*} [Group G] [TopologicalSpace G] {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (R : ContUnitaryRep G d₁) : ContUnitaryRep G d₂ :=
  h ▸ R

private lemma castContUnitaryRep_irred {G : Type*} [Group G] [TopologicalSpace G] {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (R : ContUnitaryRep G d₁) :
    IsSubspaceIrreducible (castContUnitaryRep h R) ↔ IsSubspaceIrreducible R := by
  subst h; rfl

private lemma castContUnitaryRep_ker {G : Type*} [Group G] [TopologicalSpace G] {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (R : ContUnitaryRep G d₁) :
    repKer (castContUnitaryRep h R) = repKer R := by
  subst h; rfl

/-- `m`-element subset index `{s : Finset (Fin N) // s.card = m}` parameterizing `Λ^m(ℂ^N)`. -/
abbrev ExtIdx (N m : ℕ) : Type := {s : Finset (Fin N) // s.card = m}

private lemma card_extIdx (N m : ℕ) : Fintype.card (ExtIdx N m) = Nat.choose N m := by
  let P := Finset.powersetCard m (Finset.univ : Finset (Fin N))
  let e : ExtIdx N m ≃ P :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_powersetCard.mp p.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Canonical index equivalence `ExtIdx N m ≃ Fin (Nat.choose N m)`. -/
def extIdxEquiv (N m : ℕ) : ExtIdx N m ≃ Fin (Nat.choose N m) :=
  Fintype.equivFinOfCardEq (card_extIdx N m)

/-- The `m × m` compound minor matrix `compoundMat m A` on `ExtIdx N m`, whose `(I, J)` entry is
`det (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2))`. -/
def compoundMat {N : ℕ} (m : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (ExtIdx N m) (ExtIdx N m) ℂ :=
  Matrix.of fun I J ↦ (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

private lemma compoundMat_one (N m : ℕ) :
    compoundMat m (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext I J
  simp only [compoundMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have hsub1 : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix
        (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub1, Matrix.det_one, ite_eq_left rfl]
  · simp only [hIJ, ↓reduceIte]
    have hnot_sub : ¬(I.1 ⊆ J.1) := fun hsub ↦
      hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot_sub
    have hx_range : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxI
    obtain ⟨a, ha⟩ := hx_range
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.submatrix_apply, ha, Matrix.one_apply]
    have hbJ : J.1.orderEmbOfFin J.2 b ∈ J.1 := Finset.orderEmbOfFin_mem J.1 J.2 b
    exact ite_eq_right (fun h : x = J.1.orderEmbOfFin J.2 b ↦ hxJ (h.symm ▸ hbJ))

private lemma compoundMat_conjTranspose {N : ℕ} (m : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    compoundMat m Aᴴ = (compoundMat m A)ᴴ := by
  ext I J
  simp only [compoundMat, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hsub : Aᴴ.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      (A.submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2))ᴴ := by
    ext a b; rfl
  rw [hsub, Matrix.det_conjTranspose]

/-- **Cauchy–Binet Multiplicativity (`compoundMat_mul`):**
For all `N, m : ℕ` and `A, B : Matrix (Fin N) (Fin N) ℂ`,
`compoundMat m (A * B) = compoundMat m A * compoundMat m B`. -/
private theorem compoundMat_mul {N : ℕ} (m : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    compoundMat m (A * B) = compoundMat m A * compoundMat m B := by
  ext I J
  simp only [compoundMat, Matrix.of_apply, Matrix.mul_apply]
  let eI := I.1.orderEmbOfFin I.2
  let eJ := J.1.orderEmbOfFin J.2
  -- Expand `det ((A * B).submatrix eI eJ)` via `Matrix.det_apply` and `Fintype.prod_sum`!
  have hexp1 : ((A * B).submatrix eI eJ).det =
      ∑ φ : Fin m → Fin N, (A.submatrix eI φ).det * ∏ a : Fin m, B (φ a) (eJ a) := by
    rw [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ • (∏ a : Fin m, ((A * B).submatrix eI eJ) (σ a) a) =
        ∑ φ : Fin m → Fin N,
          (Equiv.Perm.sign σ • ∏ a : Fin m, A (eI (σ a)) (φ a)) * (∏ a : Fin m, B (φ a) (eJ a)) :=
            by
      intro σ
      have hprod : (∏ a : Fin m, ((A * B).submatrix eI eJ) (σ a) a) =
          ∑ φ : Fin m → Fin N, (∏ a : Fin m, A (eI (σ a)) (φ a)) * (∏ a : Fin m, B (φ a) (eJ a)) :=
            by
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun φ _ ↦ Finset.prod_mul_distrib
      rw [hprod, Finset.smul_sum]
      exact Finset.sum_congr rfl fun φ _ ↦ by simp only [Units.smul_def, zsmul_eq_mul, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    rfl
  rw [hexp1]
  -- Non-injective `φ : Fin m → Fin N` have `(A.submatrix eI φ).det = 0`!
  let S_inj := (Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective
  have hfilter : (∑ φ : Fin m → Fin N, (A.submatrix eI φ).det * ∏ a : Fin m, B (φ a) (eJ a)) =
      ∑ φ ∈ S_inj, (A.submatrix eI φ).det * ∏ a : Fin m, B (φ a) (eJ a) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_inj)]
    intro φ _ hnot
    have hninj : ¬Function.Injective φ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h⟩)
    unfold Function.Injective at hninj
    push Not at hninj
    rcases hninj with ⟨a₁, a₂, heq, hne⟩
    have hdet0 : (A.submatrix eI φ).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [Matrix.submatrix_apply, heq])
    rw [hdet0, zero_mul]
  rw [hfilter]
  -- Biject `ExtIdx N m × Equiv.Perm (Fin m)` onto `S_inj` via `(K, τ) ↦ (K.1.orderEmbOfFin K.2) ∘
  -- τ`!
  let mkPhi (p : ExtIdx N m × Equiv.Perm (Fin m)) : Fin m → Fin N :=
    (p.1.1.orderEmbOfFin p.1.2) ∘ p.2
  have hmk_mem : ∀ p : ExtIdx N m × Equiv.Perm (Fin m), mkPhi p ∈ S_inj := fun p ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩
  have hmk_inj : ∀ p₁ p₂ : ExtIdx N m × Equiv.Perm (Fin m), mkPhi p₁ = mkPhi p₂ → p₁ = p₂ := by
    intro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ heq
    have himg : ∀ (K : ExtIdx N m) (τ : Equiv.Perm (Fin m)),
        Finset.univ.image ((K.1.orderEmbOfFin K.2) ∘ τ) = K.1 := fun K τ ↦ by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem K.1 K.2 (τ a)
      · intro hx
        have hrange : x ∈ Set.range (K.1.orderEmbOfFin K.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hrange with ⟨b, hb⟩
        exact ⟨τ.symm b, by simp [hb]⟩
    have hK : K₁ = K₂ :=
      Subtype.ext ((himg K₁ τ₁).symm.trans ((congrArg (Finset.univ.image ·) heq).trans (himg K₂
        τ₂)))
    subst hK
    have hτ : τ₁ = τ₂ := by
      apply Equiv.ext; intro a
      have hφ_eq := congrFun heq a
      dsimp [mkPhi] at hφ_eq
      exact (K₁.1.orderEmbOfFin K₁.2).injective hφ_eq
    rw [hτ]
  have hmk_surj : ∀ φ ∈ S_inj, ∃ p : ExtIdx N m × Equiv.Perm (Fin m), mkPhi p = φ := by
    intro φ hφ_mem
    have hφ : Function.Injective φ := (Finset.mem_filter.mp hφ_mem).2
    let K : ExtIdx N m := ⟨Finset.univ.image φ, by
      rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]⟩
    let eK := K.1.orderEmbOfFin K.2
    have hrange_eq : Set.range φ = Set.range eK := by
      rw [Finset.range_orderEmbOfFin]
      ext x; simp [K]
    let e_φ : Fin m ≃ Set.range φ := Equiv.ofInjective φ hφ
    let e_K : Fin m ≃ Set.range eK := Equiv.ofInjective eK eK.injective
    let e_set : Set.range φ ≃ Set.range eK :=
      { toFun := fun x ↦ ⟨x.1, hrange_eq ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hrange_eq.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let τ : Equiv.Perm (Fin m) := e_φ.trans (e_set.trans e_K.symm)
    refine ⟨(K, τ), ?_⟩
    ext a
    dsimp [mkPhi, τ]
    have h1 : (eK (e_K.symm (e_set (e_φ a))) : Fin N) =
        ((e_K (e_K.symm (e_set (e_φ a))) : Set.range eK) : Fin N) := rfl
    rw [h1, e_K.apply_symm_apply]
    rfl
  -- Column-permutation determinant law: `det (M.submatrix id τ) = sign τ • det M`.
  have hdet_col_perm : ∀ (M : Matrix (Fin m) (Fin m) ℂ) (τ : Equiv.Perm (Fin m)),
      (M.submatrix id τ).det = Equiv.Perm.sign τ • M.det := by
    intro M τ
    rw [Matrix.det_apply, Matrix.det_apply, Finset.smul_sum]
    -- Reindex `σ ↦ ρ * τ` (`(ρ * τ) a = ρ (τ a)`)!
    let mulR : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
      { toFun := fun ρ ↦ ρ * τ
        invFun := fun ρ ↦ ρ * τ⁻¹
        left_inv := fun ρ ↦ mul_inv_cancel_right ρ τ
        right_inv := fun ρ ↦ inv_mul_cancel_right ρ τ }
    rw [← mulR.sum_comp]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    dsimp [mulR]
    rw [map_mul, mul_comm (Equiv.Perm.sign ρ) (Equiv.Perm.sign τ), mul_smul]
    congr 1
    rw [← Equiv.prod_comp τ (fun b ↦ M (ρ b) b)]
  rw [← Finset.sum_bij (fun (p : ExtIdx N m × Equiv.Perm (Fin m)) _ ↦ mkPhi p)
    (fun p _ ↦ hmk_mem p)
    (fun p₁ _ p₂ _ h ↦ hmk_inj p₁ p₂ h)
    (fun φ hφ ↦ by obtain ⟨p, hp⟩ := hmk_surj φ hφ; exact ⟨p, Finset.mem_univ p, hp⟩)
    (fun _ _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let eK := K.1.orderEmbOfFin K.2
  have hterm_K : ∀ τ : Equiv.Perm (Fin m),
      (A.submatrix eI (mkPhi (K, τ))).det * (∏ a : Fin m, B (mkPhi (K, τ) a) (eJ a)) =
      (A.submatrix eI eK).det *
        (Equiv.Perm.sign τ • ∏ a : Fin m, (B.submatrix eK eJ) (τ a) a) := by
    intro τ
    have hsubA : A.submatrix eI (mkPhi (K, τ)) = (A.submatrix eI eK).submatrix id τ := rfl
    rw [hsubA, hdet_col_perm, smul_mul_assoc, ← mul_smul_comm]
    rfl
  simp_rw [hterm_K]
  rw [← Finset.mul_sum, ← Matrix.det_apply]

/-- Continuous `C(N, m)`-dimensional exterior-power unitary representation `Λ^m(ℂ^N)` of `SUNGroup
  N`. -/
def sunExtRep (N m : ℕ) : ContUnitaryRep (SUNGroup N) (Nat.choose N m) where
  ρ g := Matrix.reindex (extIdxEquiv N m) (extIdxEquiv N m) (compoundMat m g.1.1)
  ρ_one := by
    simp only [sun_coe_one, compoundMat_one]
    ext i j; simp [Matrix.one_apply]
  ρ_mul g h := by
    simp only [sun_coe_mul, compoundMat_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  ρ_unitary g := by
    have hg : g.1.1 * g.1.1ᴴ = 1 := sun_mul_conjTranspose g
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, ← compoundMat_conjTranspose,
      Matrix.submatrix_mul_equiv, ← compoundMat_mul, hg, compoundMat_one]
    ext i j; simp [Matrix.one_apply]
  ρ_cont i j := by
    have hv : Continuous (fun g : SUNGroup N ↦ (g.1.1 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    let I := (extIdxEquiv N m).symm i
    let J := (extIdxEquiv N m).symm j
    change Continuous (fun g : SUNGroup N ↦
      (g.1.1.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det)
    simp only [Matrix.det_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun a _ ↦
        (continuous_apply (J.1.orderEmbOfFin J.2 a)).comp
          ((continuous_apply (I.1.orderEmbOfFin I.2 (σ a))).comp hv)

private lemma compoundMat_diagonal {N : ℕ} (m : ℕ) (d : Fin N → ℂ) (I J : ExtIdx N m) :
    compoundMat m (Matrix.diagonal d) I J =
      if I = J then ∏ x ∈ I.1, d x else 0 := by
  simp only [compoundMat, Matrix.of_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [ite_eq_left rfl]
    let eI := I.1.orderEmbOfFin I.2
    have hdiag : (Matrix.diagonal d).submatrix eI eI = Matrix.diagonal (fun a ↦ d (eI a)) := by
      ext a b; simp [Matrix.submatrix_apply, Matrix.diagonal_apply, eI.injective.eq_iff]
    rw [hdiag, Matrix.det_diagonal]
    refine Finset.prod_bij (fun a _ ↦ eI a)
      (fun a _ ↦ Finset.orderEmbOfFin_mem I.1 I.2 a)
      (fun a₁ _ a₂ _ h ↦ eI.injective h)
      (fun x hx ↦ by
        have hr : x ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hr with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩)
      (fun _ _ ↦ rfl)
  · rw [ite_eq_right hIJ]
    have hnot_sub : ¬(I.1 ⊆ J.1) := fun hsub ↦
      hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot_sub
    have hx_range : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxI
    obtain ⟨a, ha⟩ := hx_range
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.submatrix_apply, ha, Matrix.diagonal_apply]
    have hbJ : J.1.orderEmbOfFin J.2 b ∈ J.1 := Finset.orderEmbOfFin_mem J.1 J.2 b
    exact ite_eq_right (fun h : x = J.1.orderEmbOfFin J.2 b ↦ hxJ (h.symm ▸ hbJ))

private lemma sunExt_isolate_single {N m : ℕ} (hmN : m < N)
    {inW' : (ExtIdx N m → ℂ) → Prop}
    (hw_add : ∀ {u v}, inW' u → inW' v → inW' (u + v))
    (hw_sub : ∀ {u v}, inW' u → inW' v → inW' (u - v))
    (hw_smul : ∀ (c : ℂ) {u}, inW' u → inW' (c • u))
    (hw_act : ∀ (g : SUNGroup N) {u}, inW' u → inW' (compoundMat m g.1.1 *ᵥ u))
    {v₀ : ExtIdx N m → ℂ} (hv₀_in : inW' v₀) {I₀ : ExtIdx N m} (hI₀_ne : v₀ I₀ ≠ 0) :
    inW' (Pi.single I₀ 1) := by
  -- Pick a fixed index `b₀ ∉ I₀.1` (exists since `I₀.1.card = m < N`!).
  have hcompl_ne : (Finset.univ \ I₀.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ I₀.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, I₀.2] at hle
    omega
  obtain ⟨b₀, hb₀_mem⟩ := hcompl_ne
  have hb₀_not : b₀ ∉ I₀.1 := (Finset.mem_sdiff.mp hb₀_mem).2
  -- Step 1: Induct over `S ⊆ I₀.1` to isolate `Pi.single I₀ 1`!
  have hfilter_S : ∀ (S : Finset (Fin N)), S ⊆ I₀.1 →
      ∃ w : ExtIdx N m → ℂ, inW' w ∧ w I₀ ≠ 0 ∧ ∀ I : ExtIdx N m, (∃ a ∈ S, a ∉ I.1) → w I = 0 :=
        by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _
      exact ⟨v₀, hv₀_in, hI₀_ne, fun _ ⟨_, ha, _⟩ ↦ absurd ha (Finset.notMem_empty _)⟩
    · intro a S haS ih hsub
      have haI₀ : a ∈ I₀.1 := hsub (Finset.mem_insert_self a S)
      have hS_sub : S ⊆ I₀.1 := (Finset.subset_insert a S).trans hsub
      obtain ⟨w, hw_in, hw_I₀, hw_zero⟩ := ih hS_sub
      have hab₀ : a ≠ b₀ := fun h ↦ hb₀_not (h ▸ haI₀)
      let i_min : Fin N := if a < b₀ then a else b₀
      let i_max : Fin N := if a < b₀ then b₀ else a
      have hlt_mm : i_min < i_max := by
        dsimp [i_min, i_max]; split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hab₀.symm
      have hI_norm : Complex.normSq Complex.I + Complex.normSq (0 : ℂ) = 1 := by simp
      let g := embedSU2InSUN i_min i_max hlt_mm (su2OfPair Complex.I 0 hI_norm)
      let d_ab (x : Fin N) : ℂ :=
        if x = i_min then Complex.I else if x = i_max then -Complex.I else 1
      have hg_diag : g.1.1 = Matrix.diagonal d_ab := by
        ext x y
        rw [embedSU2InSUN_val, embedMat2x2_apply, Matrix.diagonal_apply]
        dsimp [d_ab]
        by_cases hx1 : x = i_min
        · subst hx1; by_cases hy1 : i_min = y
          · subst hy1; simp
          · by_cases hy2 : y = i_max
            · subst hy2; simp [hlt_mm.ne, hlt_mm.ne.symm]
            · simp [hy1, Ne.symm hy1, hy2]
        · by_cases hx2 : x = i_max
          · subst hx2; by_cases hy1 : y = i_min
            · subst hy1; simp [hlt_mm.ne.symm]
            · by_cases hy2 : i_max = y
              · subst hy2; simp [hlt_mm.ne.symm]
              · simp [hy1, hy2, Ne.symm hy2, hlt_mm.ne.symm]
          · simp [hx1, hx2]
      let T (u : ExtIdx N m → ℂ) := compoundMat m g.1.1 *ᵥ u
      have hT_in : ∀ {u}, inW' u → inW' (T u) := fun {u} hu ↦ hw_act g hu
      let μ (I : ExtIdx N m) : ℂ := ∏ x ∈ I.1, d_ab x
      have hT_eval : ∀ (u : ExtIdx N m → ℂ) (I : ExtIdx N m), T u I = μ I * u I := by
        intro u I
        dsimp [T]; rw [hg_diag, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single I]
        · rw [compoundMat_diagonal, ite_eq_left rfl]
        · intro J _ hJI; rw [compoundMat_diagonal, ite_eq_right hJI.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ I) hm
      -- Compute `μ I` across the 4 membership cases of `(a ∈ I.1, b₀ ∈ I.1)`!
      let sgn : ℂ := if a < b₀ then Complex.I else -Complex.I
      have hsgn_sq : sgn ^ 2 = -1 := by
        dsimp [sgn]; split_ifs <;> simp [sq, Complex.I_mul_I]
      have hsgn_ne : sgn ≠ 0 := by
        dsimp [sgn]; split_ifs <;> simp [Complex.I_ne_zero]
      have hd_a : d_ab a = sgn := by
        dsimp [d_ab, sgn, i_min, i_max]
        by_cases h : a < b₀ <;> simp [h, hab₀]
      have hd_b : d_ab b₀ = -sgn := by
        dsimp [d_ab, sgn, i_min, i_max]
        by_cases h : a < b₀ <;> simp [h, hab₀.symm]
      have hd_other : ∀ x : Fin N, x ≠ a → x ≠ b₀ → d_ab x = 1 := by
        intro x hxa hxb
        dsimp [d_ab, i_min, i_max]
        split_ifs <;> simp
      have hμ_cases : ∀ I : ExtIdx N m,
          μ I = if a ∈ I.1 then (if b₀ ∈ I.1 then 1 else sgn)
                else (if b₀ ∈ I.1 then -sgn else 1) := by
        intro I; dsimp [μ]
        by_cases haI : a ∈ I.1
        · rw [← Finset.mul_prod_erase I.1 d_ab haI, hd_a]
          by_cases hbI : b₀ ∈ I.1
          · have hb_er : b₀ ∈ I.1.erase a := Finset.mem_erase.mpr ⟨hab₀.symm, hbI⟩
            rw [← Finset.mul_prod_erase (I.1.erase a) d_ab hb_er, hd_b]
            have hrest : ∏ x ∈ (I.1.erase a).erase b₀, d_ab x = 1 :=
              Finset.prod_eq_one fun x hx ↦ hd_other x
                (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
            rw [hrest, mul_one]; simp only [haI, hbI, ↓reduceIte]
            linear_combination -hsgn_sq
          · have hrest : ∏ x ∈ I.1.erase a, d_ab x = 1 :=
              Finset.prod_eq_one fun x hx ↦ hd_other x
                (Finset.mem_erase.mp hx).1 (fun h ↦ hbI (h ▸ (Finset.mem_erase.mp hx).2))
            rw [hrest, mul_one]; simp [haI, hbI]
        · by_cases hbI : b₀ ∈ I.1
          · rw [← Finset.mul_prod_erase I.1 d_ab hbI, hd_b]
            have hrest : ∏ x ∈ I.1.erase b₀, d_ab x = 1 :=
              Finset.prod_eq_one fun x hx ↦ hd_other x
                (fun h ↦ haI (h ▸ (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1
            rw [hrest, mul_one]; simp [haI, hbI]
          · have hrest : ∏ x ∈ I.1, d_ab x = 1 :=
              Finset.prod_eq_one fun x hx ↦ hd_other x (fun h ↦ haI (h ▸ hx)) (fun h ↦
                hbI (h ▸ hx))
            rw [hrest]; simp [haI, hbI]
      let w₁ := w - T (T w)
      have hw₁_in : inW' w₁ := hw_sub hw_in (hT_in (hT_in hw_in))
      let w₂ := T w₁ + sgn • w₁
      have hw₂_in : inW' w₂ := hw_add (hT_in hw₁_in) (hw_smul sgn hw₁_in)
      have hw₂_eval : ∀ I : ExtIdx N m, w₂ I = ((1 - μ I ^ 2) * (μ I + sgn)) * w I := fun I ↦ by
        dsimp [w₂, w₁]
        simp only [Pi.sub_apply, hT_eval]
        ring
      refine ⟨w₂, hw₂_in, ?_, ?_⟩
      · rw [hw₂_eval I₀, hμ_cases I₀]
        simp only [haI₀, hb₀_not, ↓reduceIte, hsgn_sq]
        have h4 : (1 - (-1 : ℂ)) * (sgn + sgn) = 4 * sgn := by ring
        rw [h4]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hsgn_ne) hw_I₀
      · intro I ⟨x, hx_ins, hx_not⟩
        rcases Finset.mem_insert.mp hx_ins with rfl | hxS
        · rw [hw₂_eval I, hμ_cases I]
          by_cases hbI : b₀ ∈ I.1 <;> simp [hx_not, hbI]
        · rw [hw₂_eval I, hw_zero I ⟨x, hxS, hx_not⟩, mul_zero]
  obtain ⟨w_iso, hw_iso_in, hw_iso_ne, hw_iso_zero⟩ := hfilter_S I₀.1 Finset.Subset.rfl
  have hw_single : w_iso = w_iso I₀ • Pi.single I₀ 1 := by
    ext I
    by_cases hI : I = I₀
    · subst hI; simp
    · have hnot_sub : ¬(I₀.1 ⊆ I.1) := fun hsub ↦
        hI (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I₀.2])).symm)
      obtain ⟨a, haI₀, haI⟩ := Finset.not_subset.mp hnot_sub
      rw [hw_iso_zero I ⟨a, haI₀, haI⟩, Pi.smul_apply, Pi.single_eq_of_ne hI, smul_zero]
  have hI₀_single : inW' (Pi.single I₀ 1) := by
    have h := hw_smul (w_iso I₀)⁻¹ hw_iso_in
    conv at h => enter [1, 2]; rw [hw_single]
    rwa [smul_smul, inv_mul_cancel₀ hw_iso_ne, one_smul] at h
  exact hI₀_single

private lemma sunExt_hop_and_reach {N m : ℕ} (hm1 : 1 ≤ m)
    {inW' : (ExtIdx N m → ℂ) → Prop}
    (hw_smul : ∀ (c : ℂ) {u}, inW' u → inW' (c • u))
    (hw_act : ∀ (g : SUNGroup N) {u}, inW' u → inW' (compoundMat m g.1.1 *ᵥ u))
    {I₀ : ExtIdx N m} (hI₀_single : inW' (Pi.single I₀ 1)) (J : ExtIdx N m) :
    inW' (Pi.single J 1) := by
  have hhop1 : ∀ (I : ExtIdx N m) (a b : Fin N) (ha : a ∈ I.1) (hb : b ∉ I.1),
      inW' (Pi.single I 1) →
      inW' (Pi.single ⟨insert b (I.1.erase a), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hb (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem ha, Nat.sub_add_cancel (by rw [I.2]; exact hm1), I.2]⟩ 1) := by
    intro I a b ha hb hI_in
    let I' : ExtIdx N m := ⟨insert b (I.1.erase a), by
      rw [Finset.card_insert_of_notMem (fun h ↦ hb (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, Nat.sub_add_cancel (by rw [I.2]; exact hm1), I.2]⟩
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    let i_min : Fin N := if a < b then a else b
    let i_max : Fin N := if a < b then b else a
    have hlt_mm : i_min < i_max := by
      dsimp [i_min, i_max]; split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) hab.symm
    let g_sw := embedSU2InSUN i_min i_max hlt_mm (su2OfPair 0 1 (by simp))
    -- `g_sw.1.1 x y ≠ 0` implies `x = Equiv.swap a b y`!
    have hg_supp : ∀ x y : Fin N, g_sw.1.1 x y ≠ 0 → x = Equiv.swap a b y := by
      intro x y hne
      rw [embedSU2InSUN_val, embedMat2x2_apply] at hne
      dsimp [i_min, i_max] at hne
      by_cases hlt : a < b <;> simp only [hlt, ↓reduceIte] at hne
      · by_cases hxa : x = a
        · subst x
          by_cases hyb : y = b
          · subst y; exact (Equiv.swap_apply_right a b).symm
          · exfalso; apply hne; by_cases hya : y = a <;> simp [hya, hyb]
        · by_cases hxb : x = b
          · subst x
            by_cases hya : y = a
            · subst y; exact (Equiv.swap_apply_left a b).symm
            · exfalso; apply hne; by_cases hyb : y = b <;> simp [hxa, hya, hyb]
          · simp only [hxa, hxb, ↓reduceIte] at hne
            have hyx : y = x := by by_contra h; exact hne (ite_eq_right (Ne.symm h))
            subst y; exact (Equiv.swap_apply_of_ne_of_ne hxa hxb).symm
      · by_cases hxb : x = b
        · subst x
          by_cases hya : y = a
          · subst y; exact (Equiv.swap_apply_left a b).symm
          · exfalso; apply hne; by_cases hyb : y = b <;> simp [hyb, hya]
        · by_cases hxa : x = a
          · subst x
            by_cases hyb : y = b
            · subst y; exact (Equiv.swap_apply_right a b).symm
            · exfalso; apply hne; by_cases hya : y = a <;> simp [hxb, hyb, hya]
          · simp only [hxb, hxa, ↓reduceIte] at hne
            have hyx : y = x := by by_contra h; exact hne (ite_eq_right (Ne.symm h))
            subst y; exact (Equiv.swap_apply_of_ne_of_ne hxa hxb).symm
    -- For `K ≠ I'`, `compoundMat m g_sw.1.1 K I = 0`!
    have hK_zero : ∀ K : ExtIdx N m, K ≠ I' → compoundMat m g_sw.1.1 K I = 0 := by
      intro K hKI'
      have himg_sub : I'.1 ⊆ I.1.image (Equiv.swap a b) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzb' | hz_er
        · rw [hzb']; exact Finset.mem_image.mpr ⟨a, ha, Equiv.swap_apply_left a b⟩
        · have hza : z ≠ a := (Finset.mem_erase.mp hz_er).1
          have hzI : z ∈ I.1 := (Finset.mem_erase.mp hz_er).2
          have hzb : z ≠ b := fun h ↦ hb (h ▸ hzI)
          exact Finset.mem_image.mpr ⟨z, hzI, Equiv.swap_apply_of_ne_of_ne hza hzb⟩
      have himg_eq : I.1.image (Equiv.swap a b) = I'.1 :=
        (Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective _ (Equiv.swap a b).injective, I.2, I'.2])).symm
      have hnot_sub : ¬(I'.1 ⊆ K.1) := fun hsub ↦
        hKI' (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [K.2, I'.2])).symm)
      obtain ⟨z, hzI', hzK⟩ := Finset.not_subset.mp hnot_sub
      rw [← himg_eq] at hzI'
      obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hzI'
      have hy_range : y ∈ Set.range (I.1.orderEmbOfFin I.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hyI
      obtain ⟨c, hc⟩ := hy_range
      dsimp [compoundMat]
      refine Matrix.det_eq_zero_of_column_eq_zero c fun r ↦ ?_
      simp only [Matrix.submatrix_apply, hc]
      by_contra hnz
      have hswap_eq := hg_supp _ _ hnz
      have hrK : K.1.orderEmbOfFin K.2 r ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 r
      exact hzK (hswap_eq ▸ hrK)
    let w_act := compoundMat m g_sw.1.1 *ᵥ Pi.single I 1
    have hw_act_in : inW' w_act := hw_act g_sw hI_in
    have hw_act_eq : w_act = (compoundMat m g_sw.1.1 I' I) • Pi.single I' 1 := by
      funext K
      have hcol : w_act K = compoundMat m g_sw.1.1 K I := by
        dsimp only [w_act, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single I (fun J _ hJI ↦ by rw [Pi.single_eq_of_ne hJI, mul_zero])
          (fun hm ↦ absurd (Finset.mem_univ I) hm), Pi.single_eq_same, mul_one]
      rw [hcol, Pi.smul_apply, smul_eq_mul]
      by_cases hK : K = I'
      · subst hK; rw [Pi.single_eq_same, mul_one]
      · rw [hK_zero K hK, Pi.single_eq_of_ne hK, mul_zero]
    -- Unitarity guarantees `compoundMat m g_sw.1.1 I' I ≠ 0`!
    have hcoeff_ne : compoundMat m g_sw.1.1 I' I ≠ 0 := by
      intro h0
      have hw0 : w_act = 0 := by rw [hw_act_eq, h0, zero_smul]
      have hinv : (compoundMat m g_sw.1.1ᴴ *ᵥ w_act) I = 1 := by
        dsimp [w_act]
        rw [Matrix.mulVec_mulVec, ← compoundMat_mul, sun_conjTranspose_mul, compoundMat_one,
          Matrix.one_mulVec, Pi.single_eq_same]
      rw [hw0, Matrix.mulVec_zero, Pi.zero_apply] at hinv
      exact zero_ne_one hinv
    have h := hw_smul (compoundMat m g_sw.1.1 I' I)⁻¹ hw_act_in
    rwa [hw_act_eq, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at h
  -- Induct on `(J.1 \ I₀.1).card` to reach every `J : ExtIdx N m`!
  have hreach : ∀ (d_diff : ℕ) (J : ExtIdx N m), (J.1 \ I₀.1).card ≤ d_diff →
      inW' (Pi.single J 1) := by
    intro d_diff
    induction d_diff with
    | zero =>
        intro J h0
        have hemp : J.1 \ I₀.1 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
        have hsub : J.1 ⊆ I₀.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have heq : J = I₀ := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [J.2, I₀.2]))
        rwa [heq]
    | succ d ih =>
        intro J hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < (J.1 \ I₀.1).card)
          have hbJ : b ∈ J.1 := (Finset.mem_sdiff.mp hb_mem).1
          have hbI₀ : b ∉ I₀.1 := (Finset.mem_sdiff.mp hb_mem).2
          have hnot_sub : ¬(I₀.1 ⊆ J.1) := fun hsub ↦
            hbI₀ ((Finset.eq_of_subset_of_card_le hsub (by rw [J.2, I₀.2])) ▸ hbJ)
          obtain ⟨a, haI₀, haJ⟩ := Finset.not_subset.mp hnot_sub
          let K : ExtIdx N m := ⟨insert a (J.1.erase b), by
            rw [Finset.card_insert_of_notMem (fun h ↦ haJ (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hbJ, Nat.sub_add_cancel (by rw [J.2]; exact hm1), J.2]⟩
          have hK_sdiff : K.1 \ I₀.1 = (J.1 \ I₀.1).erase b := by
            ext x
            simp only [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxb, hxJ⟩, hxI₀⟩
              · exact absurd haI₀ hxI₀
              · exact ⟨hxb, hxJ, hxI₀⟩
            · rintro ⟨hxb, hxJ, hxI₀⟩
              exact ⟨Or.inr ⟨hxb, hxJ⟩, hxI₀⟩
          have hK_card : (K.1 \ I₀.1).card ≤ d := by
            rw [hK_sdiff, Finset.card_erase_of_mem hb_mem]; omega
          have hK_in : inW' (Pi.single K 1) := ih K hK_card
          have haK : a ∈ K.1 := Finset.mem_insert_self a _
          have hbK : b ∉ K.1 := by
            simp only [K, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            exact ⟨fun h ↦ haJ (h ▸ hbJ), fun h _ ↦ absurd rfl h⟩
          have hstep := hhop1 K a b haK hbK hK_in
          have hKJ : (⟨insert b (K.1.erase a), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hbK (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem haK, Nat.sub_add_cancel (by rw [K.2]; exact hm1),
                K.2]⟩ : ExtIdx N m) = J := by
            apply Subtype.ext
            ext x
            simp only [K, Finset.mem_insert, Finset.mem_erase]
            by_cases hxb : x = b
            · subst hxb; simp [hbJ]
            · by_cases hxa : x = a
              · subst hxa; simp [hxb, haJ]
              · simp [hxb, hxa]
          rwa [hKJ] at hstep
        · exact ih J (Nat.lt_succ_iff.mp hlt)
  exact hreach m J ((Finset.card_le_card sdiff_subset).trans_eq J.2)

/-- Full `ℂ`-subspace irreducibility of `sunExtRep N m` (`Λ^m(ℂ^N)`) for all `1 ≤ m < N`. -/
private theorem sunExtRep_isSubspaceIrreducible {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    IsSubspaceIrreducible (sunExtRep N m) := by
  refine ⟨Nat.choose_pos (by omega), fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    let eqv := extIdxEquiv N m
    -- Pull `W` back to `ExtIdx N m → ℂ`!
    let inW' (v : ExtIdx N m → ℂ) : Prop := (fun i ↦ v (eqv.symm i)) ∈ W
    have hw_add : ∀ {u v}, inW' u → inW' v → inW' (u + v) := fun {u v} hu hv ↦ W.add_mem hu hv
    have hw_sub : ∀ {u v}, inW' u → inW' v → inW' (u - v) := fun {u v} hu hv ↦ W.sub_mem hu hv
    have hw_smul : ∀ (c : ℂ) {u}, inW' u → inW' (c • u) := fun c {u} hu ↦ W.smul_mem c hu
    have hw_act : ∀ (g : SUNGroup N) {u}, inW' u → inW' (compoundMat m g.1.1 *ᵥ u) := by
      intro g u hu
      have heq : (fun i ↦ (compoundMat m g.1.1 *ᵥ u) (eqv.symm i)) =
          (sunExtRep N m).ρ g *ᵥ (fun i ↦ u (eqv.symm i)) := by
        ext i
        simp only [sunExtRep, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
          Matrix.submatrix_apply]
        exact (eqv.symm.sum_comp _).symm
      change (fun i ↦ (compoundMat m g.1.1 *ᵥ u) (eqv.symm i)) ∈ W
      rw [heq]; exact hW g _ hu
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let v₀ : ExtIdx N m → ℂ := fun I ↦ w₀ (eqv I)
    have hv₀_in : inW' v₀ := by dsimp [inW', v₀]; simpa using hw₀W
    have hex_I₀ : ∃ I₀ : ExtIdx N m, v₀ I₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hw₀_ne; ext i
      simpa [v₀] using hall (eqv.symm i)
    obtain ⟨I₀, hI₀_ne⟩ := hex_I₀
    have hI₀_single : inW' (Pi.single I₀ 1) :=
      sunExt_isolate_single hmN hw_add hw_sub hw_smul hw_act hv₀_in hI₀_ne
    rw [eq_top_iff]; intro u _
    have hu : u = ∑ i : Fin (Nat.choose N m), u i • Pi.single i (1 : ℂ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    refine Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) ?_
    have hI := sunExt_hop_and_reach hm1 hw_smul hw_act hI₀_single (eqv.symm i)
    have heq_single :
        (fun j ↦ (Pi.single (M := fun _ : ExtIdx N m ↦ ℂ) (eqv.symm i) (1 : ℂ)) (eqv.symm j)) =
          Pi.single i 1 := by
      ext j; simp [Pi.single_apply, eqv.symm.injective.eq_iff]
    exact heq_single ▸ hI

private lemma sunExtRep_ker_card {r m : ℕ} (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r + 1) (hlt : m <
  r + 1) :
    repKer (sunExtRep (r + 1) m) ≤ Subgroup.center (SUNGroup (r + 1)) ∧
    Nat.card (repKer (sunExtRep (r + 1) m)) = m := by
  let N := r + 1
  have hN2 : 2 ≤ N := by omega
  let C : CompactNonAbelianGaugeCarrier (SUNGroup N) (Nat.choose N m) :=
    { rep := sunExtRep N m
      two_le_dim := by
        have h := (CompactSimpleGaugeFamily.suQuot r m hr hm2 hmdvd).two_le_faithfulRepDim
        simpa [CompactSimpleGaugeFamily.faithfulRepDim, hlt] using h
      subspace_irred := sunExtRep_isSubspaceIrreducible (by omega) hlt }
  have hle : repKer (sunExtRep N m) ≤ Subgroup.center (SUNGroup N) :=
    (repKer_le_center_of_simple (sunIsCompactConnectedSimpleLieGroup N hN2) C).1
  refine ⟨hle, ?_⟩
  -- Pick one `I₀ : ExtIdx N m` (`{0, ..., m-1}` via `Fin.castLE`).
  let emb0 : Fin m ↪ Fin N := ⟨Fin.castLE (by omega : m ≤ N), Fin.castLE_injective _⟩
  let I₀ : ExtIdx N m := ⟨Finset.univ.map emb0, by simp⟩
  -- Characterize scalar action `compoundMat m (ζ • 1) = (ζ ^ m) • 1`!
  have hscalar_act : ∀ (ζ : ℂ) (hpow : ζ ^ N = 1) (hnorm : ‖ζ‖ = 1),
      sunScalarElem ζ hpow hnorm ∈ repKer (sunExtRep N m) ↔ ζ ^ m = 1 := by
    intro ζ hpow hnorm
    rw [mem_repKer_iff]
    have hcm : compoundMat m (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        (ζ ^ m) • (1 : Matrix (ExtIdx N m) (ExtIdx N m) ℂ) := by
      have hd : (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) = Matrix.diagonal (fun _ ↦ ζ) := by
        ext x y; by_cases h : x = y <;> simp [h]
      ext I J
      rw [hd, compoundMat_diagonal]
      by_cases hIJ : I = J
      · subst hIJ; simp [I.2]
      · simp [hIJ]
    constructor
    · intro hrep
      have h00 := congrFun (congrFun hrep (extIdxEquiv N m I₀)) (extIdxEquiv N m I₀)
      simpa [sunExtRep, sunScalarElem_val, hcm, Equiv.symm_apply_apply] using h00
    · intro hzm
      ext i j
      simp [sunExtRep, sunScalarElem_val, hcm, hzm, Matrix.one_apply]
  -- Biject `Fin m ≃ repKer (sunExtRep N m)` via `sunRoot m k`!
  obtain ⟨q, hq⟩ := hmdvd
  have hroot_N : ∀ k : Fin m, (sunRoot m k) ^ N = 1 := fun k ↦ by
    change (sunRoot m k) ^ (r + 1) = 1
    rw [hq, pow_mul, sunRoot_pow m k, one_pow]
  let toKer (k : Fin m) : repKer (sunExtRep N m) :=
    ⟨sunScalarElem (sunRoot m k) (hroot_N k) (sunRoot_norm m k),
      (hscalar_act _ _ _).mpr (sunRoot_pow m k)⟩
  have hbij : Function.Bijective toKer := by
    refine ⟨fun j k hjk ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have hmat := congrArg (fun x : repKer (sunExtRep N m) ↦
          (x.1.1.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩) hjk
      simp only [toKer, sunScalarElem_val, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at hmat
      exact sunRoot_injective m hmat
    · obtain ⟨ζ, hpowN, hnorm, hmat⟩ := (sun_mem_center_iff hN2 g).mp (hle hg)
      have hg_eq : g = sunScalarElem ζ hpowN hnorm := sun_ext hmat
      have hzm : ζ ^ m = 1 := (hscalar_act ζ hpowN hnorm).mp (hg_eq ▸ hg)
      obtain ⟨k, rfl⟩ := exists_sunRoot_of_pow_eq_one (by omega) hzm
      exact ⟨k, Subtype.ext (hg_eq.trans (sun_ext rfl)).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective toKer hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-! #### Adjoint Representation `sunAdjRep r` on Traceless `(r + 1) × (r + 1)` Matrices (`m = r +
  1`) -/

/-- Off-diagonal index pairs `{p : Fin N × Fin N // p.1 ≠ p.2}`. -/
abbrev OffDiagIdx (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≠ p.2}

private lemma card_offDiag_add_fin (r : ℕ) :
    Fintype.card (OffDiagIdx (r + 1) ⊕ Fin r) = r * (r + 2) := by
  let e : OffDiagIdx (r + 1) ⊕ Fin (r + 1) ≃ Fin (r + 1) × Fin (r + 1) :=
    { toFun
        | Sum.inl p => p.1
        | Sum.inr i => (i, i)
      invFun q := if h : q.1 = q.2 then Sum.inr q.1 else Sum.inl ⟨q, h⟩
      left_inv
        | Sum.inl ⟨p, hp⟩ => by simp [hp]
        | Sum.inr i => by simp
      right_inv := fun ⟨a, b⟩ ↦ by
        by_cases h : a = b
        · subst h; simp
        · simp [h] }
  have h1 : Fintype.card (OffDiagIdx (r + 1)) + (r + 1) = (r + 1) * (r + 1) := by
    have hc := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hc
  rw [Fintype.card_sum, Fintype.card_fin]
  nlinarith

/-- Canonical index equivalence `OffDiagIdx (r + 1) ⊕ Fin r ≃ Fin (r * (r + 2))`. -/
def adjIdxEquivSUN (r : ℕ) : OffDiagIdx (r + 1) ⊕ Fin r ≃ Fin (r * (r + 2)) :=
  Fintype.equivFinOfCardEq (card_offDiag_add_fin r)

/-- Real diagonal profile of the `k`-th orthonormal Cartan basis matrix in `𝔰𝔲(r + 1)_ℂ`:
`(1 / √((k+1)(k+2))) * (1, …, 1, -(k+1), 0, …, 0)`. -/
def cartanDiagSUN (r : ℕ) (k : Fin r) (x : Fin (r + 1)) : ℝ :=
  (1 / Real.sqrt (((k.val + 1) * (k.val + 2) : ℕ) : ℝ)) *
    (if x.val ≤ k.val then 1 else if x.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0)

private lemma cartanDiagSUN_sum_zero (r : ℕ) (k : Fin r) :
    ∑ x : Fin (r + 1), cartanDiagSUN r k x = 0 := by
  dsimp [cartanDiagSUN]
  rw [← Finset.mul_sum]
  suffices h0 : (∑ x : Fin (r + 1),
      (if x.val ≤ k.val then (1 : ℝ) else if x.val = k.val + 1 then -((k.val +
        1 : ℕ) : ℝ) else 0)) = 0 by
    rw [h0, mul_zero]
  let S_le := (Finset.univ : Finset (Fin (r + 1))).filter fun x ↦ x.val ≤ k.val
  let x_top : Fin (r + 1) := ⟨k.val + 1, by omega⟩
  have hx_not : x_top ∉ S_le := by simp [S_le, x_top]
  have hcard_le : S_le.card = k.val + 1 := by
    let emb : Fin (k.val + 1) ↪ Fin (r + 1) :=
      ⟨Fin.castLE (by have := k.isLt; omega), Fin.castLE_injective _⟩
    have heq : S_le = Finset.univ.map emb := by
      ext x
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hx; exact ⟨⟨x.val, Nat.lt_succ_of_le hx⟩, rfl⟩
      · rintro ⟨a, rfl⟩; exact Nat.le_of_lt_succ a.2
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hrest : ∑ x ∈ Finset.univ \ insert x_top S_le,
      (if x.val ≤ k.val then (1 : ℝ) else if x.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0) =
        0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot_ins := (Finset.mem_sdiff.mp hx).2
    have hnot_le : ¬(x.val ≤ k.val) := fun h ↦
      hnot_ins (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnot_eq : x.val ≠ k.val + 1 := fun h ↦ hnot_ins ((Fin.ext h : x =
      x_top) ▸ Finset.mem_insert_self x_top S_le)
    simp [hnot_le, hnot_eq]
  rw [← Finset.sum_sdiff (Finset.subset_univ (insert x_top S_le)), hrest, zero_add,
    Finset.sum_insert hx_not]
  have htop_val : (if x_top.val ≤ k.val then (1 : ℝ) else if x_top.val = k.val + 1 then -((k.val +
    1 : ℕ) : ℝ) else 0) =
      -((k.val + 1 : ℕ) : ℝ) := by simp [x_top]
  have hle_sum : ∑ x ∈ S_le,
      (if x.val ≤ k.val then (1 : ℝ) else if x.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0) =
      ((k.val + 1 : ℕ) : ℝ) := by
    have h1 : ∀ x ∈ S_le, (if x.val ≤ k.val then (1 : ℝ) else if x.val = k.val + 1 then -((k.val +
      1 : ℕ) : ℝ) else 0) = 1 :=
      fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard_le, nsmul_eq_mul, mul_one]
  rw [htop_val, hle_sum]; ring

private lemma cartanDiagSUN_orthonormal (r : ℕ) (k₁ k₂ : Fin r) :
    ∑ x : Fin (r + 1), cartanDiagSUN r k₁ x * cartanDiagSUN r k₂ x =
      if k₁ = k₂ then 1 else 0 := by
  have hlt_zero : ∀ {a b : Fin r}, a.val < b.val →
      ∑ x : Fin (r + 1), cartanDiagSUN r a x * cartanDiagSUN r b x = 0 := by
    intro a b hab
    let cb : ℝ := 1 / Real.sqrt (((b.val + 1) * (b.val + 2) : ℕ) : ℝ)
    have hterm : ∀ x : Fin (r + 1), cartanDiagSUN r a x * cartanDiagSUN r b x =
        cb * cartanDiagSUN r a x := by
      intro x
      by_cases hx : x.val ≤ a.val + 1
      · have hxb : x.val ≤ b.val := by omega
        have hb_val : cartanDiagSUN r b x = cb := by dsimp [cartanDiagSUN, cb]; simp [hxb]
        rw [hb_val, mul_comm]
      · have h1 : ¬(x.val ≤ a.val) := by omega
        have h2 : x.val ≠ a.val + 1 := by omega
        have ha0 : cartanDiagSUN r a x = 0 := by dsimp [cartanDiagSUN]; simp [h1, h2]
        rw [ha0, zero_mul, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum, cartanDiagSUN_sum_zero, mul_zero]
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · rw [ite_eq_right (fun h ↦ (Nat.ne_of_lt hlt) (congrArg Fin.val h))]
    exact hlt_zero hlt
  · have hk : k₁ = k₂ := Fin.ext heq
    subst hk
    rw [ite_eq_left rfl]
    let N_norm : ℝ := (((k₁.val + 1) * (k₁.val + 2) : ℕ) : ℝ)
    have hN_pos : 0 < N_norm := by dsimp [N_norm]; positivity
    have hs_sq : (1 / Real.sqrt N_norm) * (1 / Real.sqrt N_norm) = 1 / N_norm := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hN_pos.le]
    let raw (x : Fin (r + 1)) : ℝ :=
      if x.val ≤ k₁.val then 1 else if x.val = k₁.val + 1 then -((k₁.val + 1 : ℕ) : ℝ) else 0
    have hterm : ∀ x : Fin (r + 1), cartanDiagSUN r k₁ x * cartanDiagSUN r k₁ x =
        (1 / N_norm) * (raw x * raw x) := fun x ↦ by
      dsimp [cartanDiagSUN, N_norm, raw]
      calc ((1 / Real.sqrt N_norm) * raw x) * ((1 / Real.sqrt N_norm) * raw x)
          = ((1 / Real.sqrt N_norm) * (1 / Real.sqrt N_norm)) * (raw x * raw x) := by ring
        _ = (1 / N_norm) * (raw x * raw x) := by rw [hs_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    -- Compute `∑ x, raw x * raw x = (k₁ + 1)(k₁ + 2)`!
    let S_le := (Finset.univ : Finset (Fin (r + 1))).filter fun x ↦ x.val ≤ k₁.val
    let x_top : Fin (r + 1) := ⟨k₁.val + 1, by omega⟩
    have hx_not : x_top ∉ S_le := by simp [S_le, x_top]
    have hcard_le : S_le.card = k₁.val + 1 := by
      let emb : Fin (k₁.val + 1) ↪ Fin (r + 1) :=
        ⟨Fin.castLE (by have := k₁.isLt; omega), Fin.castLE_injective _⟩
      have heq : S_le = Finset.univ.map emb := by
        ext x
        simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hx ↦ ⟨⟨x.val, Nat.lt_succ_of_le hx⟩, rfl⟩, fun ⟨a, ha⟩ ↦
          ha ▸ Nat.le_of_lt_succ a.2⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hrest : ∑ x ∈ Finset.univ \ insert x_top S_le, raw x * raw x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hnot_ins := (Finset.mem_sdiff.mp hx).2
      have hnot_le : ¬(x.val ≤ k₁.val) := fun h ↦
        hnot_ins (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hnot_eq : x.val ≠ k₁.val + 1 := fun h ↦ hnot_ins ((Fin.ext h : x =
        x_top) ▸ Finset.mem_insert_self x_top S_le)
      simp [raw, hnot_le, hnot_eq]
    rw [← Finset.sum_sdiff (Finset.subset_univ (insert x_top S_le)), hrest, zero_add,
      Finset.sum_insert hx_not]
    have htop_sq : raw x_top * raw x_top = ((k₁.val + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [raw, x_top]; simp; ring
    have hle_sq : ∑ x ∈ S_le, raw x * raw x = ((k₁.val + 1 : ℕ) : ℝ) := by
      have h1 : ∀ x ∈ S_le, raw x * raw x = 1 := fun x hx ↦ by
        dsimp [raw]; simp [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard_le, nsmul_eq_mul, mul_one]
    rw [htop_sq, hle_sq]
    have hsum_eq : ((k₁.val + 1 : ℕ) : ℝ) ^ 2 + ((k₁.val + 1 : ℕ) : ℝ) = N_norm := by
      dsimp [N_norm]; push_cast; ring
    rw [hsum_eq, one_div_mul_cancel hN_pos.ne']
  · rw [ite_eq_right (fun h ↦ (Nat.ne_of_gt hgt) (congrArg Fin.val h))]
    have hcomm : (∑ x : Fin (r + 1), cartanDiagSUN r k₁ x * cartanDiagSUN r k₂ x) =
        ∑ x : Fin (r + 1), cartanDiagSUN r k₂ x * cartanDiagSUN r k₁ x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]; exact hlt_zero hgt

/-- Orthonormal basis of `{X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ | X.trace = 0}` indexed by
`Fin (r * (r + 2))`. -/
def adjBasisSUN (r : ℕ) (i : Fin (r * (r + 2))) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  match (adjIdxEquivSUN r).symm i with
  | Sum.inl p => Matrix.of fun x y ↦ if x = p.1.1 ∧ y = p.1.2 then 1 else 0
  | Sum.inr k => Matrix.diagonal fun x ↦ ((cartanDiagSUN r k x : ℝ) : ℂ)

private lemma adjBasisSUN_trace_zero (r : ℕ) (i : Fin (r * (r + 2))) :
    (adjBasisSUN r i).trace = 0 := by
  dsimp [adjBasisSUN]
  cases (adjIdxEquivSUN r).symm i with
  | inl p =>
      rw [Matrix.trace]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hnot : ¬(x = p.1.1 ∧ x = p.1.2) := fun ⟨h1, h2⟩ ↦ p.2 (h1.symm.trans h2)
        simp [hnot]
  | inr k =>
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
      exact_mod_cast cartanDiagSUN_sum_zero r k

/-- Coordinate functional `X ↦ ∑ x, ∑ y, conj (adjBasisSUN r i x y) * X x y` on `M_{r+1}(ℂ)`. -/
def adjCoordsSUN (r : ℕ) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i : Fin (r * (r + 2))) : ℂ :=
  ∑ x : Fin (r + 1), ∑ y : Fin (r + 1), conj (adjBasisSUN r i x y) * X x y

private lemma adjCoordsSUN_basis (r : ℕ) (i j : Fin (r * (r + 2))) :
    adjCoordsSUN r (adjBasisSUN r j) i = if i = j then 1 else 0 := by
  dsimp [adjCoordsSUN, adjBasisSUN]
  cases hi : (adjIdxEquivSUN r).symm i with
  | inl p =>
      cases hj : (adjIdxEquivSUN r).symm j with
      | inl q =>
          have hiff : i = j ↔ p = q :=
            ⟨fun h ↦ Sum.inl.inj (hi.symm.trans (h ▸ hj)),
             fun h ↦ (adjIdxEquivSUN r).symm.injective (hi.trans (h ▸ hj.symm))⟩
          rw [Finset.sum_eq_single p.1.1]
          · rw [Finset.sum_eq_single p.1.2]
            · simp only [Matrix.of_apply, and_self, ↓reduceIte, map_one, one_mul, hiff]
              by_cases hpq : p = q
              · subst hpq; simp
              · have hne : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨e1, e2⟩ ↦
                  hpq (Subtype.ext (Prod.ext e1 e2))
                simp [hpq, hne]
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      | inr k =>
          have hij : i ≠ j := fun h ↦ Sum.inl_ne_inr (hi.symm.trans (h ▸ hj))
          rw [ite_eq_right hij]
          refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hxy : x = y
          · subst hxy
            have hnot : ¬(x = p.1.1 ∧ x = p.1.2) := fun ⟨e1, e2⟩ ↦ p.2 (e1.symm.trans e2)
            simp [hnot]
          · simp [Matrix.diagonal_apply_ne _ hxy]
  | inr k₁ =>
      cases hj : (adjIdxEquivSUN r).symm j with
      | inl q =>
          have hij : i ≠ j := fun h ↦ Sum.inr_ne_inl (hi.symm.trans (h ▸ hj))
          rw [ite_eq_right hij]
          refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hxy : x = y
          · subst hxy
            have hnot : ¬(x = q.1.1 ∧ x = q.1.2) := fun ⟨e1, e2⟩ ↦ q.2 (e1.symm.trans e2)
            simp [hnot]
          · simp [Matrix.diagonal_apply_ne _ hxy]
      | inr k₂ =>
          have hiff : i = j ↔ k₁ = k₂ :=
            ⟨fun h ↦ Sum.inr.inj (hi.symm.trans (h ▸ hj)),
             fun h ↦ (adjIdxEquivSUN r).symm.injective (hi.trans (h ▸ hj.symm))⟩
          have hsum_d : (∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
              conj (Matrix.diagonal (fun z ↦ ((cartanDiagSUN r k₁ z : ℝ) : ℂ)) x y) *
                Matrix.diagonal (fun z ↦ ((cartanDiagSUN r k₂ z : ℝ) : ℂ)) x y) =
              ∑ x : Fin (r + 1), ((cartanDiagSUN r k₁ x * cartanDiagSUN r k₂ x : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_eq_single x]
            · simp [Complex.conj_ofReal]
            · intro y _ hyx; simp [Matrix.diagonal_apply_ne _ hyx.symm]
            · intro hm; exact absurd (Finset.mem_univ x) hm
          rw [hsum_d, ← Complex.ofReal_sum, cartanDiagSUN_orthonormal]
          by_cases hij : i = j <;> simp [hij, hiff.mp, mt hiff.mpr]

/-- Triple-sum reordering `∑ₓ ∑ᵧ aₓᵧ (∑ⱼ cⱼ bⱼₓᵧ) = ∑ⱼ ∑ₓ ∑ᵧ cⱼ (aₓᵧ bⱼₓᵧ)`. -/
private lemma sum3_swap_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (a : α → β → ℂ) (c : γ → ℂ) (b : γ → α → β → ℂ) :
    (∑ x, ∑ y, a x y * ∑ j, c j * b j x y) = ∑ j, ∑ x, ∑ y, c j * (a x y * b j x y) := by
  calc (∑ x, ∑ y, a x y * ∑ j, c j * b j x y)
      = ∑ x, ∑ y, ∑ j, c j * (a x y * b j x y) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ x, ∑ j, ∑ y, c j * (a x y * b j x y) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, c j * (a x y * b j x y) := Finset.sum_comm

private lemma adjBasisSUN_expansion_and_parseval (r : ℕ) :
    (∀ {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}, X.trace = 0 →
      ∑ i : Fin (r * (r + 2)), adjCoordsSUN r X i • adjBasisSUN r i = X) ∧
    (∀ {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}, A.trace = 0 → B.trace = 0 →
      ∑ i : Fin (r * (r + 2)), conj (adjCoordsSUN r A i) * adjCoordsSUN r B i =
        ∑ x : Fin (r + 1), ∑ y : Fin (r + 1), conj (A x y) * B x y) := by
  -- `V_tr := {X | X.trace = 0}` has `ℂ`-finrank `r * (r + 2)` because `V_tr × ℂ ≃ₗ[ℂ] M_{r+1}(ℂ)`!
  let V_tr : Submodule ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :=
    { carrier := {X | X.trace = 0}
      zero_mem' := Matrix.trace_zero _ _
      add_mem' := fun {a b} h1 h2 ↦ by
        change (a + b).trace = 0; rw [Matrix.trace_add, h1, h2, add_zero]
      smul_mem' := fun c {x} h ↦ by change (c • x).trace = 0; rw [Matrix.trace_smul, h, smul_zero] }
  let E00 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.of fun x y ↦ if x = 0 ∧ y = 0 then 1 else 0
  have hE00_tr : E00.trace = 1 := by
    rw [Matrix.trace, Finset.sum_eq_single 0]
    · simp [E00]
    · intro x _ hx; simp [E00, hx]
    · intro hm; exact absurd (Finset.mem_univ 0) hm
  let splitEquiv : (V_tr × ℂ) ≃ₗ[ℂ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    { toFun := fun p ↦ p.1.1 + p.2 • E00
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add]
      invFun := fun X ↦ (⟨X - X.trace • E00, by
        change (X - X.trace • E00).trace = 0
        rw [Matrix.trace_sub, Matrix.trace_smul, hE00_tr, smul_eq_mul, mul_one, sub_self]⟩, X.trace)
      left_inv := fun ⟨⟨Y, hY⟩, t⟩ ↦ by
        have htr : (Y + t • E00).trace = t := by
          rw [Matrix.trace_add, hY, zero_add, Matrix.trace_smul, hE00_tr, smul_eq_mul, mul_one]
        ext
        · simp [htr]
        · exact htr
      right_inv := fun X ↦ by simp }
  have hfinrank_V : Module.finrank ℂ V_tr = r * (r + 2) := by
    have hprod := LinearEquiv.finrank_eq splitEquiv
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_matrix,
      Fintype.card_fin, mul_one] at hprod
    nlinarith
  let bVec (i : Fin (r * (r + 2))) : V_tr := ⟨adjBasisSUN r i, adjBasisSUN_trace_zero r i⟩
  have hlin_ind : LinearIndependent ℂ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (∑ j : Fin (r * (r + 2)), c j • adjBasisSUN r j) = 0 := by
      simpa [bVec, AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hc
    have happ := congrArg (fun M ↦ adjCoordsSUN r M i) h0
    have happ2 : ∑ j : Fin (r * (r + 2)), c j * adjCoordsSUN r (adjBasisSUN r j) i = 0 := by
      have h1 : adjCoordsSUN r (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) i = 0 := by
        simp [adjCoordsSUN]
      rw [h1] at happ
      rw [← happ]
      simp only [adjCoordsSUN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      trans (∑ j : Fin (r * (r + 2)), ∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
          c j * (conj (adjBasisSUN r i x y) * adjBasisSUN r j x y))
      · exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_eq_single i] at happ2
    · simpa [adjCoordsSUN_basis] using happ2
    · intro j _ hji; rw [adjCoordsSUN_basis, ite_eq_right hji.symm, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hspan_top : Submodule.span ℂ (Set.range bVec) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hlin_ind, Fintype.card_fin, hfinrank_V]
  have hexp : ∀ {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}, X.trace = 0 →
      ∑ i : Fin (r * (r + 2)), adjCoordsSUN r X i • adjBasisSUN r i = X := by
    intro X hX
    have hmem : (⟨X, hX⟩ : V_tr) ∈ Submodule.span ℂ (Set.range bVec) := by rw [hspan_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hX_eq : X = ∑ j, c j • adjBasisSUN r j := by
      simpa [bVec, AddSubmonoidClass.coe_finsetSum] using (congrArg Subtype.val hc).symm
    have hci : ∀ i, adjCoordsSUN r X i = c i := fun i ↦ by
      rw [hX_eq]
      have hlin : adjCoordsSUN r (∑ j, c j • adjBasisSUN r j) i =
          ∑ j, c j * adjCoordsSUN r (adjBasisSUN r j) i := by
        simp only [adjCoordsSUN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hsw : (∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
            conj (adjBasisSUN r i x y) * ∑ j : Fin (r * (r + 2)), c j * adjBasisSUN r j x y) =
            ∑ j : Fin (r * (r + 2)), ∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
              c j * (conj (adjBasisSUN r i x y) * adjBasisSUN r j x y) :=
          sum3_swap_mul (fun x y ↦ conj (adjBasisSUN r i x y)) c (fun j x y ↦ adjBasisSUN r j x y)
        rw [hsw]
        exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.mul_sum]
      rw [hlin, Finset.sum_eq_single i]
      · simp [adjCoordsSUN_basis]
      · intro j _ hji; rw [adjCoordsSUN_basis, ite_eq_right hji.symm, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp_rw [hci]
    exact hX_eq.symm
  refine ⟨hexp, fun {A B} hA hB ↦ ?_⟩
  conv_rhs => rw [← hexp hB]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  trans (∑ i : Fin (r * (r + 2)), ∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
      adjCoordsSUN r B i * (conj (A x y) * adjBasisSUN r i x y))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [mul_comm]; rhs; unfold adjCoordsSUN
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Continuous `r(r + 2)`-dimensional traceless adjoint unitary representation of `SUNGroup (r +
  1)`. -/
def sunAdjRep (r : ℕ) : ContUnitaryRep (SUNGroup (r + 1)) (r * (r + 2)) where
  ρ u := Matrix.of fun i j ↦ adjCoordsSUN r (u.1.1 * adjBasisSUN r j * u.1.1ᴴ) i
  ρ_one := by
    ext i j; simp [adjCoordsSUN_basis, Matrix.one_apply]
  ρ_mul u v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, sun_coe_mul, Matrix.conjTranspose_mul]
    let B := adjBasisSUN r j
    have hvB_tr : (v.1.1 * B * v.1.1ᴴ).trace = 0 := by
      rw [Matrix.trace_mul_comm (v.1.1 * B) v.1.1ᴴ, ← Matrix.mul_assoc,
        sun_conjTranspose_mul v, Matrix.one_mul, adjBasisSUN_trace_zero]
    have hexp := (adjBasisSUN_expansion_and_parseval r).1 hvB_tr
    have hprod : u.1.1 * v.1.1 * B * (v.1.1ᴴ * u.1.1ᴴ) =
        ∑ k : Fin (r * (r + 2)), adjCoordsSUN r (v.1.1 * B * v.1.1ᴴ) k • (u.1.1 * adjBasisSUN r k *
          u.1.1ᴴ) := by
      have h1 : u.1.1 * v.1.1 * B * (v.1.1ᴴ * u.1.1ᴴ) = u.1.1 * (v.1.1 * B * v.1.1ᴴ) * u.1.1ᴴ := by
        simp only [Matrix.mul_assoc]
      conv_lhs => rw [h1, ← hexp]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hprod]
    change (∑ x : Fin (r + 1), ∑ y : Fin (r + 1), conj (adjBasisSUN r i x y) *
      (∑ k : Fin (r * (r + 2)), adjCoordsSUN r (v.1.1 * B * v.1.1ᴴ) k • (u.1.1 * adjBasisSUN r k *
        u.1.1ᴴ)) x y) = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsw : (∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
        conj (adjBasisSUN r i x y) *
          ∑ k : Fin (r * (r + 2)), adjCoordsSUN r (v.1.1 * B * v.1.1ᴴ) k *
            (u.1.1 * adjBasisSUN r k * u.1.1ᴴ) x y) =
        ∑ k : Fin (r * (r + 2)), ∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
          adjCoordsSUN r (v.1.1 * B * v.1.1ᴴ) k *
            (conj (adjBasisSUN r i x y) * (u.1.1 * adjBasisSUN r k * u.1.1ᴴ) x y) :=
      sum3_swap_mul (fun x y ↦ conj (adjBasisSUN r i x y))
        (fun k ↦ adjCoordsSUN r (v.1.1 * B * v.1.1ᴴ) k)
        (fun k x y ↦ (u.1.1 * adjBasisSUN r k * u.1.1ᴴ) x y)
    rw [hsw]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
    conv_rhs => rhs; unfold adjCoordsSUN
    dsimp only [B]
    simp only [Finset.mul_sum]
  ρ_unitary u := by
    have hu1 : u.1.1ᴴ * u.1.1 = 1 := sun_conjTranspose_mul u
    have hcol : ∀ i j : Fin (r * (r + 2)),
        (∑ k : Fin (r * (r + 2)),
          star (adjCoordsSUN r (u.1.1 * adjBasisSUN r i * u.1.1ᴴ) k) *
            adjCoordsSUN r (u.1.1 * adjBasisSUN r j * u.1.1ᴴ) k) =
        if i = j then 1 else 0 := by
      intro i j
      let A := adjBasisSUN r i
      let B := adjBasisSUN r j
      have hAu_tr : (u.1.1 * A * u.1.1ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_comm (u.1.1 * A) u.1.1ᴴ, ← Matrix.mul_assoc, hu1, Matrix.one_mul,
          adjBasisSUN_trace_zero]
      have hBu_tr : (u.1.1 * B * u.1.1ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_comm (u.1.1 * B) u.1.1ᴴ, ← Matrix.mul_assoc, hu1, Matrix.one_mul,
          adjBasisSUN_trace_zero]
      change (∑ k, conj (adjCoordsSUN r (u.1.1 * A * u.1.1ᴴ) k) *
        adjCoordsSUN r (u.1.1 * B * u.1.1ᴴ) k) = _
      rw [(adjBasisSUN_expansion_and_parseval r).2 hAu_tr hBu_tr]
      have htr1 : (∑ x, ∑ y, conj ((u.1.1 * A * u.1.1ᴴ) x y) * (u.1.1 * B * u.1.1ᴴ) x y) =
          Matrix.trace ((u.1.1 * A * u.1.1ᴴ)ᴴ * (u.1.1 * B * u.1.1ᴴ)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def]
        exact Finset.sum_comm
      have htr2 : Matrix.trace ((u.1.1 * A * u.1.1ᴴ)ᴴ * (u.1.1 * B * u.1.1ᴴ)) = Matrix.trace (Aᴴ *
        B) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hm : (u.1.1 * (Aᴴ * u.1.1ᴴ)) * (u.1.1 * B * u.1.1ᴴ) = u.1.1 * (Aᴴ * B) * u.1.1ᴴ := by
          calc (u.1.1 * (Aᴴ * u.1.1ᴴ)) * (u.1.1 * B * u.1.1ᴴ)
              = u.1.1 * Aᴴ * (u.1.1ᴴ * u.1.1) * B * u.1.1ᴴ := by simp only [Matrix.mul_assoc]
            _ = u.1.1 * (Aᴴ * B) * u.1.1ᴴ := by
                rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hm, Matrix.trace_mul_comm (u.1.1 * (Aᴴ * B)) u.1.1ᴴ, ← Matrix.mul_assoc, hu1,
          Matrix.one_mul]
      have htr3 : Matrix.trace (Aᴴ * B) = ∑ k, conj (adjCoordsSUN r A k) * adjCoordsSUN r B k := by
        rw [(adjBasisSUN_expansion_and_parseval r).2 (adjBasisSUN_trace_zero r i)
          (adjBasisSUN_trace_zero r j)]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def]
        exact Finset.sum_comm
      rw [htr1, htr2, htr3, Finset.sum_eq_single i]
      · rw [adjCoordsSUN_basis, ite_eq_left rfl, map_one, one_mul, adjCoordsSUN_basis]
      · intro k _ hki; rw [adjCoordsSUN_basis, ite_eq_right hki, map_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    let M : Matrix (Fin (r * (r + 2))) (Fin (r * (r + 2))) ℂ :=
      Matrix.of fun i j ↦ adjCoordsSUN r (u.1.1 * adjBasisSUN r j * u.1.1ᴴ) i
    have hHM : Mᴴ * M = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
        Matrix.one_apply]
      exact hcol i j
    exact mul_eq_one_comm.mp hHM
  ρ_cont i j := by
    have hv : Continuous (fun u : SUNGroup (r + 1) ↦ (u.1.1 : Matrix (Fin (r + 1)) (Fin (r +
      1)) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hvH : Continuous (fun u : SUNGroup (r + 1) ↦ (u.1.1 : Matrix (Fin (r + 1)) (Fin (r +
      1)) ℂ)ᴴ) :=
      continuous_pi fun a ↦ continuous_pi fun b ↦
        Complex.continuous_conj.comp ((continuous_apply a).comp ((continuous_apply b).comp hv))
    have hprod : Continuous (fun u : SUNGroup (r + 1) ↦ u.1.1 * adjBasisSUN r j * u.1.1ᴴ) :=
      (hv.mul continuous_const).mul hvH
    dsimp [adjCoordsSUN]
    exact continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
      continuous_const.mul ((continuous_apply y).comp ((continuous_apply x).comp hprod))

private abbrev sunMatUnit {n : ℕ} (x y : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec (Pi.single x 1) (Pi.single y 1)

private lemma sunAdj_exists_offDiag {r : ℕ}
    {inMW : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → Prop}
    (hm_tr : ∀ {X}, inMW X → X.trace = 0)
    (hm_act : ∀ (g : SUNGroup (r + 1)) {A}, inMW A → inMW (g.1.1 * A * g.1.1ᴴ))
    {X₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hX₀_in : inMW X₀) (hX₀_ne : X₀ ≠ 0) :
    ∃ (a₀ b₀ : Fin (r + 1)) (_ : a₀ ≠ b₀) (X₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
      inMW X₁ ∧ X₁ a₀ b₀ ≠ 0 := by
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have huRot_norm : Complex.normSq (s2inv : ℂ) + Complex.normSq (-(s2inv : ℂ)) = 1 := by
    rw [Complex.normSq_neg, Complex.normSq_ofReal]; linarith [hs2_sq]
  let uRot : SU2Group := su2OfPair (s2inv : ℂ) (-(s2inv : ℂ)) huRot_norm
  by_cases hoff : ∃ a b : Fin (r + 1), a ≠ b ∧ X₀ a b ≠ 0
  · rcases hoff with ⟨a, b, hab, hne⟩; exact ⟨a, b, hab, X₀, hX₀_in, hne⟩
  · push Not at hoff
    have hdiag_diff : ∃ b : Fin (r + 1), X₀ b b ≠ X₀ 0 0 := by
      by_contra hall; push Not at hall
      have htr : X₀.trace = ((r + 1 : ℕ) : ℂ) * X₀ 0 0 := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, hall, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [(hm_tr hX₀_in)] at htr
      have h00 : X₀ 0 0 = 0 := (mul_eq_zero.mp htr.symm).resolve_left (Nat.cast_ne_zero.mpr (by
        omega))
      apply hX₀_ne; ext x y
      by_cases hxy : x = y
      · subst hxy; rw [hall x, h00]; rfl
      · exact hoff x y hxy
    obtain ⟨b, hbb⟩ := hdiag_diff
    have h0b_ne : (0 : Fin (r + 1)) ≠ b := fun h ↦ hbb (h ▸ rfl)
    have h0b_lt : (0 : Fin (r + 1)) < b := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0b_ne.symm)
    let g := embedSU2InSUN 0 b h0b_lt uRot
    refine ⟨0, b, h0b_ne, g.1.1 * X₀ * g.1.1ᴴ, hm_act g hX₀_in, ?_⟩
    -- Compute `(g * X₀ * gᴴ) 0 b = (1/2) * (X₀ 0 0 - X₀ b b) ≠ 0`!
    have hrow0 : ∀ q, g.1.1 0 q = if q = 0 then (s2inv : ℂ) else if q =
      b then (s2inv : ℂ) else 0 := by
      intro q; rw [embedSU2InSUN_val, embedMat2x2_apply]
      by_cases hq0 : q = 0
      · subst hq0; simp [uRot, su2OfPair]
      · by_cases hqb : q = b
        · subst hqb; simp [h0b_ne.symm, uRot, su2OfPair]
        · simp [hq0, hqb]
    have hrowb : ∀ q, g.1.1 b q = if q = 0 then -(s2inv : ℂ) else if q =
      b then (s2inv : ℂ) else 0 := by
      intro q; rw [embedSU2InSUN_val, embedMat2x2_apply]
      by_cases hq0 : q = 0
      · subst hq0; simp [h0b_ne.symm, uRot, su2OfPair]
      · by_cases hqb : q = b
        · subst hqb; simp [h0b_ne.symm, uRot, su2OfPair]
        · simp [hq0, hqb, h0b_ne.symm]
    have heval : (g.1.1 * X₀ * g.1.1ᴴ) 0 b = (1 / 2 : ℂ) * (X₀ b b - X₀ 0 0) := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0b_ne.symm, Finset.mem_univ b⟩)]
      have hr0 : ∑ k ∈ (Finset.univ.erase 0).erase b, (g.1.1 * X₀) 0 k * g.1.1ᴴ k b = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Matrix.conjTranspose_apply, hrowb k]
          simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
      rw [hr0, add_zero]
      have hm0 : (g.1.1 * X₀) 0 0 = (s2inv : ℂ) * X₀ 0 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · rw [hrow0 0]; simp
        · intro k _ hk0; rw [hoff k 0 hk0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hmb : (g.1.1 * X₀) 0 b = (s2inv : ℂ) * X₀ b b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single b]
        · rw [hrow0 b]; simp [h0b_ne.symm]
        · intro k _ hkb; rw [hoff k b hkb, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hm0, hmb, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hrowb 0, hrowb b]
      simp only [↓reduceIte, h0b_ne.symm, Complex.star_def, map_neg, Complex.conj_ofReal]
      have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
        calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) :=
               (Complex.ofReal_mul _ _).symm
          _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
      linear_combination (X₀ b b - X₀ 0 0) * hc2
    rw [heval]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hbb)

private lemma sunAdj_isolate_matUnit {r : ℕ}
    {inMW : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → Prop}
    (hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B))
    (hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B))
    (hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A))
    (hm_act : ∀ (g : SUNGroup (r + 1)) {A}, inMW A → inMW (g.1.1 * A * g.1.1ᴴ))
    {a₀ b₀ : Fin (r + 1)} (hab₀ : a₀ ≠ b₀)
    {X₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hX₁_in : inMW X₁) (hX₁_ne : X₁ a₀ b₀ ≠ 0) :
    inMW (sunMatUnit a₀ b₀) := by
  let matUnit (x y : Fin (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.vecMulVec (Pi.single x 1) (Pi.single y 1)
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  let ω8 : ℂ := (s2inv : ℂ) + (s2inv : ℂ) * Complex.I
  have hω8_sq : ω8 * ω8 = Complex.I := by
    dsimp [ω8]
    have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
      calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
        _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
    calc ((s2inv : ℂ) + (s2inv : ℂ) * Complex.I) * ((s2inv : ℂ) + (s2inv : ℂ) * Complex.I)
        = ((s2inv : ℂ) * (s2inv : ℂ)) * (1 + Complex.I ^ 2) + 2 * ((s2inv : ℂ) * (s2inv : ℂ)) *
          Complex.I := by ring
      _ = Complex.I := by rw [hc2, Complex.I_sq]; ring
  have hω8_norm : Complex.normSq ω8 + Complex.normSq (0 : ℂ) = 1 := by
    rw [Complex.normSq_zero, add_zero, Complex.normSq_apply]
    have hre : ω8.re = s2inv := by simp [ω8]
    have him : ω8.im = s2inv := by simp [ω8]
    rw [hre, him]; linarith [hs2_sq]
  let i_min : Fin (r + 1) := if a₀ < b₀ then a₀ else b₀
  let i_max : Fin (r + 1) := if a₀ < b₀ then b₀ else a₀
  have hlt_mm : i_min < i_max := by
    dsimp [i_min, i_max]; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hab₀.symm
  let g8 := embedSU2InSUN i_min i_max hlt_mm (su2OfPair ω8 0 hω8_norm)
  let d8 (x : Fin (r + 1)) : ℂ :=
    if x = i_min then ω8 else if x = i_max then star ω8 else 1
  have hg8_diag : g8.1.1 = Matrix.diagonal d8 := by
    ext x y
    rw [embedSU2InSUN_val, embedMat2x2_apply, Matrix.diagonal_apply]
    dsimp [d8]
    by_cases hx1 : x = i_min
    · subst hx1; by_cases hy1 : i_min = y
      · subst hy1; simp
      · by_cases hy2 : y = i_max
        · subst hy2; simp [hlt_mm.ne, hlt_mm.ne.symm]
        · simp [hy1, Ne.symm hy1, hy2]
    · by_cases hx2 : x = i_max
      · subst hx2; by_cases hy1 : y = i_min
        · subst hy1; simp [hlt_mm.ne.symm]
        · by_cases hy2 : i_max = y
          · subst hy2; simp [hlt_mm.ne.symm]
          · simp [hy1, hy2, Ne.symm hy2, hlt_mm.ne.symm]
      · simp [hx1, hx2]
  let T8 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := g8.1.1 * M * g8.1.1ᴴ
  have hT8_in : ∀ {M}, inMW M → inMW (T8 M) := fun {M} hM ↦ hm_act g8 hM
  have hT8_entry : ∀ M x y, T8 M x y = (d8 x * star (d8 y)) * M x y := fun M x y ↦ by
    dsimp [T8]
    rw [hg8_diag, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [Pi.star_apply, mul_assoc, mul_comm]
  let μ₀ : ℂ := d8 a₀ * star (d8 b₀)
  have hωbar_sq : star ω8 * star ω8 = -Complex.I := by simpa using congrArg star hω8_sq
  have hωconj_sq : conj ω8 * conj ω8 = -Complex.I := by
    simpa [Complex.star_def] using hωbar_sq
  have hω_mul : ω8 * star ω8 = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    have h0 : Complex.normSq ω8 = 1 := by simpa using hω8_norm
    exact_mod_cast h0
  have hμ₀_val : μ₀ = if a₀ < b₀ then Complex.I else -Complex.I := by
    dsimp [μ₀, d8, i_min, i_max]
    by_cases h : a₀ < b₀ <;> simp [h, hab₀, hab₀.symm, hω8_sq, hωconj_sq]
  have hμ₀_sq : μ₀ ^ 2 = -1 := by rw [hμ₀_val]; split_ifs <;> simp [sq, Complex.I_mul_I]
  let P1 := X₁ - T8 X₁
  have hP1 : inMW P1 := hm_sub hX₁_in (hT8_in hX₁_in)
  let P2 := P1 + T8 (T8 (T8 (T8 P1)))
  have hP2 : inMW P2 := hm_add hP1 (hT8_in (hT8_in (hT8_in (hT8_in hP1))))
  let P3 := T8 P2 + μ₀ • P2
  have hP3 : inMW P3 := hm_add (hT8_in hP2) (hm_smul μ₀ hP2)
  have hP3_eq : P3 = ((4 * μ₀ * (1 - μ₀)) * X₁ a₀ b₀) • matUnit a₀ b₀ := by
    have hd8_min : d8 i_min = ω8 := by simp [d8]
    have hd8_max : d8 i_max = star ω8 := by simp [d8, hlt_mm.ne.symm]
    have hd8_other : ∀ z : Fin (r + 1), z ≠ i_min → z ≠ i_max → d8 z = 1 :=
      fun z h1 h2 ↦ by simp [d8, h1, h2]
    have hω4 : ω8 ^ 4 = -1 := by
      calc ω8 ^ 4 = (ω8 * ω8) * (ω8 * ω8) := by ring
        _ = -1 := by rw [hω8_sq]; exact Complex.I_mul_I
    have hωbar4 : (star ω8) ^ 4 = -1 := by
      calc (star ω8) ^ 4 = (star ω8 * star ω8) * (star ω8 * star ω8) := by ring
        _ = -1 := by rw [hωbar_sq]; simp [Complex.I_mul_I]
    ext x y
    dsimp only [P3, P2, P1, matUnit]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, smul_eq_mul, hT8_entry]
    let lam := d8 x * star (d8 y)
    have hpoly : lam * ((X₁ x y - lam * X₁ x y) +
          lam * (lam * (lam * (lam * (X₁ x y - lam * X₁ x y))))) +
        μ₀ * ((X₁ x y - lam * X₁ x y) +
          lam * (lam * (lam * (lam * (X₁ x y - lam * X₁ x y))))) =
        ((1 - lam) * (1 + lam ^ 4) * (lam + μ₀)) * X₁ x y := by ring
    change lam * ((X₁ x y - lam * X₁ x y) +
          lam * (lam * (lam * (lam * (X₁ x y - lam * X₁ x y))))) +
        μ₀ * ((X₁ x y - lam * X₁ x y) +
          lam * (lam * (lam * (lam * (X₁ x y - lam * X₁ x y))))) = _
    rw [hpoly]
    by_cases hxy_ab : x = a₀ ∧ y = b₀
    · rcases hxy_ab with ⟨hxa, hyb⟩
      subst x; subst y
      dsimp only [lam]
      change ((1 - μ₀) * (1 + μ₀ ^ 4) * (μ₀ + μ₀)) * X₁ a₀ b₀ =
        ((4 * μ₀ * (1 - μ₀)) * X₁ a₀ b₀) * ((if a₀ = a₀ then 1 else 0) * (if b₀ =
          b₀ then 1 else 0))
      have h4 : μ₀ ^ 4 = 1 := by
        calc μ₀ ^ 4 = (μ₀ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hμ₀_sq]; norm_num
      rw [h4]; simp only [↓reduceIte, mul_one]; ring
    · have hrhs0 : (if x = a₀ then (1 : ℂ) else 0) * (if y = b₀ then 1 else 0) = 0 := by
        by_cases hx : x = a₀ <;> by_cases hy : y = b₀
        · exact absurd ⟨hx, hy⟩ hxy_ab
        all_goals simp [hx, hy]
      rw [hrhs0, mul_zero]
      -- Show `(1 - lam) * (1 + lam ^ 4) * (lam + μ₀) = 0` for all `(x, y) ≠ (a₀, b₀)`!
      by_cases hxy_ba : x = b₀ ∧ y = a₀
      · rcases hxy_ba with ⟨hxb, hya⟩
        subst x; subst y
        have hlam_neg : d8 b₀ * star (d8 a₀) = -μ₀ := by
          dsimp [μ₀, d8, i_min, i_max]
          by_cases h : a₀ < b₀ <;> simp [h, hab₀, hab₀.symm, hω8_sq, hωconj_sq]
        dsimp only [lam]; rw [hlam_neg]; ring
      · dsimp only [lam]
        rcases eq_or_ne x i_min with rfl | hx1
        · rcases eq_or_ne y i_min with rfl | hy1
          · rw [hd8_min, hω_mul]; ring
          · rcases eq_or_ne y i_max with rfl | hy2
            · exfalso
              by_cases h : a₀ < b₀
              · exact hxy_ab ⟨by simp [i_min, h], by simp [i_max, h]⟩
              · exact hxy_ba ⟨by simp [i_min, h], by simp [i_max, h]⟩
            · rw [hd8_min, hd8_other y hy1 hy2, star_one, mul_one, hω4]; ring
        · rcases eq_or_ne x i_max with rfl | hx2
          · rcases eq_or_ne y i_min with rfl | hy1
            · exfalso
              by_cases h : a₀ < b₀
              · exact hxy_ba ⟨by simp [i_max, h], by simp [i_min, h]⟩
              · exact hxy_ab ⟨by simp [i_max, h], by simp [i_min, h]⟩
            · rcases eq_or_ne y i_max with rfl | hy2
              · rw [hd8_max, star_star, mul_comm (star ω8) ω8, hω_mul]; ring
              · rw [hd8_max, hd8_other y hy1 hy2, star_one, mul_one, hωbar4]; ring
          · rcases eq_or_ne y i_min with rfl | hy1
            · rw [hd8_other x hx1 hx2, hd8_min, one_mul, hωbar4]; ring
            · rcases eq_or_ne y i_max with rfl | hy2
              · rw [hd8_other x hx1 hx2, hd8_max, star_star, one_mul, hω4]; ring
              · rw [hd8_other x hx1 hx2, hd8_other y hy1 hy2, star_one, mul_one]; ring
  have hc_ne : (4 * μ₀ * (1 - μ₀)) * X₁ a₀ b₀ ≠ 0 := by
    have hμ_ne : μ₀ ≠ 0 := by rw [hμ₀_val]; split_ifs <;> simp [Complex.I_ne_zero]
    have h1_ne : 1 - μ₀ ≠ 0 := by
      intro h0
      have heq1 : μ₀ = 1 := (sub_eq_zero.mp h0).symm
      rw [heq1] at hμ₀_sq; norm_num at hμ₀_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ_ne) h1_ne) hX₁_ne
  have hunit_a0b0 : inMW (matUnit a₀ b₀) := by
    have h := hm_smul ((4 * μ₀ * (1 - μ₀)) * X₁ a₀ b₀)⁻¹ hP3
    rwa [hP3_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h
  exact hunit_a0b0

private lemma sunAdj_all_matUnit_and_diagDiff {r : ℕ}
    {inMW : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → Prop}
    (hm_zero : inMW 0)
    (hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B))
    (hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B))
    (hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A))
    (hm_act : ∀ (g : SUNGroup (r + 1)) {A}, inMW A → inMW (g.1.1 * A * g.1.1ᴴ))
    {a₀ b₀ : Fin (r + 1)} (hab₀ : a₀ ≠ b₀) (hunit_a0b0 : inMW (sunMatUnit a₀ b₀)) :
    (∀ (x y : Fin (r + 1)), x ≠ y → inMW (sunMatUnit x y)) ∧
      (∀ x : Fin (r + 1), inMW (sunMatUnit x x - sunMatUnit 0 0)) := by
  let matUnit (x y : Fin (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.vecMulVec (Pi.single x 1) (Pi.single y 1)
  let s2inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2inv * s2inv = 1 / 2 := by
    dsimp [s2inv]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have huRot_norm : Complex.normSq (s2inv : ℂ) + Complex.normSq (-(s2inv : ℂ)) = 1 := by
    rw [Complex.normSq_neg, Complex.normSq_ofReal]; linarith [hs2_sq]
  let uRot : SU2Group := su2OfPair (s2inv : ℂ) (-(s2inv : ℂ)) huRot_norm
  let uSwap : SU2Group := su2OfPair 0 1 (by simp)
  have hconjH_vecMulVec : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (u v : Fin (r + 1) → ℂ),
      M * Matrix.vecMulVec u v * Mᴴ = Matrix.vecMulVec (M *ᵥ u) (star (M *ᵥ star v)) := by
    intro M u v; ext x y
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hstar_single : ∀ z : Fin (r + 1),
      star (Pi.single (M := fun _ : Fin (r + 1) ↦ ℂ) z (1 : ℂ)) =
        Pi.single (M := fun _ : Fin (r + 1) ↦ ℂ) z (1 : ℂ) := fun z ↦ by
    ext s; by_cases h : s = z <;> simp [h]
  have hswap_transpose : ∀ {x y : Fin (r + 1)} (hxy : x ≠ y),
      inMW (matUnit x y) → inMW (matUnit y x) := by
    intro x y hxy hxy_in
    let imin : Fin (r + 1) := if x < y then x else y
    let imax : Fin (r + 1) := if x < y then y else x
    have hlt : imin < imax := by
      dsimp [imin, imax]; split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) hxy.symm
    let g := embedSU2InSUN imin imax hlt uSwap
    have hgx : g.1.1 *ᵥ Pi.single x (1 : ℂ) = (if x < y then (1 : ℂ) else -1) •
      Pi.single y (1 : ℂ) := by
      ext s; rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply, Pi.smul_apply]
      have hyx : y ≠ x := hxy.symm
      dsimp [imin, imax, uSwap, su2OfPair]
      by_cases hlt2 : x < y <;> simp only [hlt2, ↓reduceIte, Pi.single_apply] <;>
        by_cases hs1 : s = x <;> by_cases hs2 : s = y <;> simp_all
    have hgy : g.1.1 *ᵥ Pi.single y (1 : ℂ) = (if x < y then (-1 : ℂ) else 1) •
      Pi.single x (1 : ℂ) := by
      ext s; rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply, Pi.smul_apply]
      have hyx : y ≠ x := hxy.symm
      dsimp [imin, imax, uSwap, su2OfPair]
      by_cases hlt2 : x < y <;> simp only [hlt2, ↓reduceIte, Pi.single_apply] <;>
        by_cases hs1 : s = x <;> by_cases hs2 : s = y <;> simp_all
    have hact_eq : g.1.1 * matUnit x y * g.1.1ᴴ = -matUnit y x := by
      dsimp [matUnit]
      rw [hconjH_vecMulVec, hstar_single, hgx, hgy]
      ext p q
      simp only [Matrix.vecMulVec_apply, Matrix.neg_apply, Pi.smul_apply, Pi.star_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases hqx : q = x
      · rw [hqx]
        by_cases hpy : p = y
        · rw [hpy]; by_cases hlt2 : x < y <;> simp [hlt2]
        · simp [hpy]
      · simp [hqx]
    have h := hm_smul (-1 : ℂ) (hm_act g hxy_in)
    rwa [hact_eq, neg_one_smul, neg_neg] at h
  have hswap_second : ∀ {x y z : Fin (r + 1)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      inMW (matUnit x y) → inMW (matUnit x z) := by
    intro x y z hxy hxz hyz hxy_in
    let imin : Fin (r + 1) := if y < z then y else z
    let imax : Fin (r + 1) := if y < z then z else y
    have hlt : imin < imax := by
      dsimp [imin, imax]; split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) hyz.symm
    let g := embedSU2InSUN imin imax hlt uSwap
    have hgx : g.1.1 *ᵥ Pi.single x (1 : ℂ) = Pi.single x (1 : ℂ) := by
      ext s; rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
      have hyx : y ≠ x := hxy.symm
      have hzx : z ≠ x := hxz.symm
      dsimp [imin, imax]
      by_cases hlt2 : y < z <;> simp only [hlt2, ↓reduceIte, Pi.single_apply] <;>
        by_cases hs1 : s = y <;> by_cases hs2 : s = z <;> simp_all
    have hgy : g.1.1 *ᵥ Pi.single y (1 : ℂ) = (if y < z then (1 : ℂ) else -1) •
      Pi.single z (1 : ℂ) := by
      ext s; rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply, Pi.smul_apply]
      have hzy : z ≠ y := hyz.symm
      dsimp [imin, imax, uSwap, su2OfPair]
      by_cases hlt2 : y < z <;> simp only [hlt2, ↓reduceIte, Pi.single_apply] <;>
        by_cases hs1 : s = y <;> by_cases hs2 : s = z <;> simp_all
    let c_sgn : ℂ := if y < z then 1 else -1
    have hc_inv : c_sgn * c_sgn = 1 := by dsimp [c_sgn]; split_ifs <;> norm_num
    have hact_eq : g.1.1 * matUnit x y * g.1.1ᴴ = c_sgn • matUnit x z := by
      dsimp [matUnit]
      rw [hconjH_vecMulVec, hstar_single, hgx, hgy]
      ext p q
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
        Pi.single_apply, smul_eq_mul, c_sgn]
      by_cases hqz : q = z
      · rw [hqz]
        by_cases hpx : p = x
        · rw [hpx]; by_cases hlt2 : y < z <;> simp [hlt2]
        · simp [hpx]
      · simp [hqz]
    have h := hm_smul c_sgn (hm_act g hxy_in)
    rwa [hact_eq, smul_smul, hc_inv, one_smul] at h
  have hall_a0 : ∀ y : Fin (r + 1), y ≠ a₀ → inMW (matUnit a₀ y) := fun y hya ↦ by
    by_cases hyb : y = b₀
    · subst hyb; exact hunit_a0b0
    · exact hswap_second hab₀ (Ne.symm hya) (Ne.symm hyb) hunit_a0b0
  have hall_off : ∀ (x y : Fin (r + 1)), x ≠ y → inMW (matUnit x y) := fun x y hxy ↦ by
    by_cases hxa : x = a₀
    · subst hxa; exact hall_a0 y (Ne.symm hxy)
    · by_cases hya : y = a₀
      · subst hya; exact hswap_transpose (Ne.symm hxy) (hall_a0 x hxy)
      · exact hswap_transpose (Ne.symm hxy)
          (hswap_second hya (Ne.symm hxy) (Ne.symm hxa) (hswap_transpose (Ne.symm hya) (hall_a0 y
            hya)))
  -- Diagonal differences `matUnit x x - matUnit 0 0 ∈ inMW`!
  have hall_diag_diff : ∀ x : Fin (r + 1), inMW (matUnit x x - matUnit 0 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; rw [sub_self]; exact hm_zero
    · have h0x_lt : (0 : Fin (r + 1)) < x := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
      let g := embedSU2InSUN 0 x h0x_lt uRot
      have hg0 : g.1.1 *ᵥ Pi.single (0 : Fin (r + 1)) (1 : ℂ) =
          (s2inv : ℂ) • Pi.single 0 1 - (s2inv : ℂ) • Pi.single x 1 := by
        ext s; rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
        by_cases hs0 : s = 0
        · subst hs0; simp [hx0, Ne.symm hx0, uRot, su2OfPair]
        · by_cases hsx : s = x
          · subst hsx; simp [hs0, uRot, su2OfPair]
          · simp [hs0, hsx]
      have hgx : g.1.1 *ᵥ Pi.single x (1 : ℂ) =
          (s2inv : ℂ) • Pi.single 0 1 + (s2inv : ℂ) • Pi.single x 1 := by
        ext s; rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
        by_cases hs0 : s = 0
        · subst hs0; simp [Ne.symm hx0, uRot, su2OfPair]
        · by_cases hsx : s = x
          · subst hsx; simp [hs0, Ne.symm hs0, uRot, su2OfPair]
          · simp [hs0, hsx]
      have hact_clean : -(2 : ℂ) • (g.1.1 * matUnit 0 x * g.1.1ᴴ) + (matUnit 0 x - matUnit x 0) =
          matUnit x x - matUnit 0 0 := by
        have hc2 : (s2inv : ℂ) * (s2inv : ℂ) = 1 / 2 := by
          calc (s2inv : ℂ) * (s2inv : ℂ) = ((s2inv * s2inv : ℝ) : ℂ) :=
                 (Complex.ofReal_mul _ _).symm
            _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
        dsimp [matUnit]
        rw [hconjH_vecMulVec, hstar_single, hg0, hgx]
        ext p q
        simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply,
          Pi.single_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
          smul_eq_mul]
        by_cases hp0 : p = 0 <;> by_cases hpx : p = x <;>
          by_cases hq0 : q = 0 <;> by_cases hqx : q = x
        all_goals try (exfalso; exact (Ne.symm hx0) (hp0.symm.trans hpx))
        all_goals try (exfalso; exact (Ne.symm hx0) (hq0.symm.trans hqx))
        · rw [hp0, hq0]; simp only [Ne.symm hx0, ↓reduceIte, map_zero, map_one]
          linear_combination -2 * hc2
        · rw [hp0, hqx]; simp only [hx0, Ne.symm hx0, ↓reduceIte, map_zero, map_one]
          linear_combination -2 * hc2
        · simp [hp0, hq0, hqx]
        · rw [hpx, hq0]; simp only [hx0, Ne.symm hx0, ↓reduceIte, map_zero, map_one]
          linear_combination 2 * hc2
        · rw [hpx, hqx]; simp only [hx0, ↓reduceIte, map_zero, map_one]
          linear_combination 2 * hc2
        · simp [hpx, hq0, hqx]
        · simp [hp0, hpx, hq0]
        · simp [hp0, hpx, hqx]
        · simp [hp0, hpx, hq0, hqx]
      rw [← hact_clean]
      exact hm_add (hm_smul (-2) (hm_act g (hall_off 0 x (Ne.symm hx0))))
        (hm_sub (hall_off 0 x (Ne.symm hx0)) (hall_off x 0 hx0))
  exact ⟨hall_off, hall_diag_diff⟩

/-- Full `ℂ`-subspace irreducibility of `sunAdjRep r` (`PSU(r+1)` traceless adjoint) for all `1 ≤
  r`. -/
private theorem sunAdjRep_isSubspaceIrreducible (r : ℕ) (hr : 1 ≤ r) :
    IsSubspaceIrreducible (sunAdjRep r) := by
  refine ⟨by nlinarith, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    let vecToMat (v : Fin (r * (r + 2)) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      ∑ i : Fin (r * (r + 2)), v i • adjBasisSUN r i
    let matToVec (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Fin (r * (r + 2)) → ℂ :=
      fun i ↦ adjCoordsSUN r X i
    have hvec_tr : ∀ v, (vecToMat v).trace = 0 := fun v ↦ by
      dsimp [vecToMat]; rw [Matrix.trace_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Matrix.trace_smul, adjBasisSUN_trace_zero, smul_zero]
    have hmat_vec : ∀ v, matToVec (vecToMat v) = v := fun v ↦ by
      ext i; dsimp [matToVec, vecToMat]
      have hlin : adjCoordsSUN r (∑ j, v j • adjBasisSUN r j) i =
          ∑ j, v j * adjCoordsSUN r (adjBasisSUN r j) i := by
        simp only [adjCoordsSUN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hsw : (∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
            conj (adjBasisSUN r i x y) * ∑ j : Fin (r * (r + 2)), v j * adjBasisSUN r j x y) =
            ∑ j : Fin (r * (r + 2)), ∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
              v j * (conj (adjBasisSUN r i x y) * adjBasisSUN r j x y) :=
          sum3_swap_mul (fun x y ↦ conj (adjBasisSUN r i x y)) v (fun j x y ↦ adjBasisSUN r j x y)
        rw [hsw]
        exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.mul_sum]
      rw [hlin, Finset.sum_eq_single i]
      · simp [adjCoordsSUN_basis]
      · intro j _ hji; rw [adjCoordsSUN_basis, ite_eq_right hji.symm, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hvec_mat : ∀ {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}, X.trace = 0 →
        vecToMat (matToVec X) = X := fun {X} hX ↦ (adjBasisSUN_expansion_and_parseval r).1 hX
    have hact_compat : ∀ (g : SUNGroup (r + 1)) {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ},
      X.trace = 0 →
        (sunAdjRep r).ρ g *ᵥ matToVec X = matToVec (g.1.1 * X * g.1.1ᴴ) := by
      intro g X hX; ext i
      simp only [sunAdjRep, Matrix.mulVec, dotProduct, Matrix.of_apply, matToVec]
      conv_rhs => rw [← hvec_mat hX]
      dsimp only [vecToMat, matToVec]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      change (∑ j : Fin (r * (r + 2)), adjCoordsSUN r (g.1.1 * adjBasisSUN r j * g.1.1ᴴ) i *
        adjCoordsSUN r X j) =
        ∑ x : Fin (r + 1), ∑ y : Fin (r + 1), conj (adjBasisSUN r i x y) *
          (∑ j : Fin (r * (r + 2)), g.1.1 * (adjCoordsSUN r X j • adjBasisSUN r j) * g.1.1ᴴ) x y
      simp only [Matrix.sum_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.smul_apply,
        smul_eq_mul]
      trans (∑ j : Fin (r * (r + 2)), ∑ x : Fin (r + 1), ∑ y : Fin (r + 1),
          adjCoordsSUN r X j * (conj (adjBasisSUN r i x y) * (g.1.1 * adjBasisSUN r j *
            g.1.1ᴴ) x y))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm]
        conv_lhs => rhs; unfold adjCoordsSUN
        simp only [Finset.mul_sum]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    let inMW (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Prop := X.trace = 0 ∧ matToVec X ∈ W
    have hm_add : ∀ {A B}, inMW A → inMW B → inMW (A + B) := fun {A B} hA hB ↦
      ⟨by rw [Matrix.trace_add, hA.1, hB.1, add_zero], by
        have hlin : matToVec (A + B) = matToVec A + matToVec B := by
          ext i; simp [matToVec, adjCoordsSUN, mul_add, Finset.sum_add_distrib]
        rw [hlin]; exact W.add_mem hA.2 hB.2⟩
    have hm_sub : ∀ {A B}, inMW A → inMW B → inMW (A - B) := fun {A B} hA hB ↦
      ⟨by rw [Matrix.trace_sub, hA.1, hB.1, sub_self], by
        have hlin : matToVec (A - B) = matToVec A - matToVec B := by
          ext i; simp [matToVec, adjCoordsSUN, mul_sub, Finset.sum_sub_distrib]
        rw [hlin]; exact W.sub_mem hA.2 hB.2⟩
    have hm_smul : ∀ (c : ℂ) {A}, inMW A → inMW (c • A) := fun c {A} hA ↦
      ⟨by rw [Matrix.trace_smul, hA.1, smul_zero], by
        have hlin : matToVec (c • A) = c • matToVec A := by
          ext i
          simp only [matToVec, adjCoordsSUN, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hlin]; exact W.smul_mem c hA.2⟩
    have hm_act : ∀ (g : SUNGroup (r + 1)) {A}, inMW A → inMW (g.1.1 * A * g.1.1ᴴ) := fun g {A} hA ↦
      ⟨by rw [Matrix.trace_mul_comm (g.1.1 * A) g.1.1ᴴ, ← Matrix.mul_assoc,
            sun_conjTranspose_mul g, Matrix.one_mul, hA.1],
       by rw [← hact_compat g hA.1]; exact hW g (matToVec A) hA.2⟩
    -- Step 1: Produce `X₁` with `inMW X₁` and `X₁ a₀ b₀ ≠ 0` for some `a₀ ≠ b₀`!
    obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let X₀ := vecToMat v₀
    have hX₀_in : inMW X₀ := ⟨hvec_tr v₀, by dsimp [X₀]; rwa [hmat_vec]⟩
    have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ hv₀_ne (by
      rw [← hmat_vec v₀, show vecToMat v₀ = X₀ from rfl, h0]; ext i; simp [matToVec, adjCoordsSUN])
    have hm_zero : inMW 0 := ⟨Matrix.trace_zero _ _, by
      have h0 : matToVec 0 = 0 := by ext i; simp [matToVec, adjCoordsSUN]
      rw [h0]; exact W.zero_mem⟩
    obtain ⟨a₀, b₀, hab₀, X₁, hX₁_in, hX₁_ne⟩ :=
      sunAdj_exists_offDiag (fun h ↦ h.1) hm_act hX₀_in hX₀_ne
    have hunit_a0b0 : inMW (sunMatUnit a₀ b₀) :=
      sunAdj_isolate_matUnit hm_add hm_sub hm_smul hm_act hab₀ hX₁_in hX₁_ne
    obtain ⟨hall_off, hall_diag_diff⟩ :=
      sunAdj_all_matUnit_and_diagDiff hm_zero hm_add hm_sub hm_smul hm_act hab₀ hunit_a0b0
    let matUnit (x y : Fin (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      Matrix.vecMulVec (Pi.single x 1) (Pi.single y 1)
    -- Every `X` with `X.trace = 0` lies in `inMW`, so `W = ⊤`!
    have hall_tr : ∀ {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}, X.trace = 0 → inMW X := by
      intro X hX
      have hdecomp : X =
          (∑ p : OffDiagIdx (r + 1), X p.1.1 p.1.2 • matUnit p.1.1 p.1.2) +
          (∑ x : Fin (r + 1), X x x • (matUnit x x - matUnit 0 0)) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
          matUnit, Matrix.vecMulVec_apply, Pi.single_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab
          have hoff0 : ∑ p : OffDiagIdx (r + 1),
              X p.1.1 p.1.2 * ((if a = p.1.1 then (1 : ℂ) else 0) * (if a = p.1.2 then 1 else 0)) =
                0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              by_cases h1 : a = p.1.1
              · subst h1; simp [p.2]
              · simp [h1]
          rw [hoff0, zero_add]
          have hsplit : (∑ x : Fin (r + 1), X x x *
              ((if a = x then (1 : ℂ) else 0) * (if a = x then 1 else 0) -
               (if a = 0 then 1 else 0) * (if a = 0 then 1 else 0))) =
              (∑ x : Fin (r + 1), X x x * (if a = x then 1 else 0)) -
              (∑ x : Fin (r + 1), X x x) * (if a = 0 then 1 else 0) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by
              split_ifs <;> ring
          have htr0 : (∑ x : Fin (r + 1), X x x) = 0 := hX
          rw [hsplit, htr0, zero_mul, sub_zero, Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [Ne.symm hxa]
          · intro hm; exact absurd (Finset.mem_univ a) hm
        · have hdiag0 : ∑ x : Fin (r + 1), X x x *
              ((if a = x then (1 : ℂ) else 0) * (if b = x then 1 else 0) -
               (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              have hnot_x : ¬(a = x ∧ b = x) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
              have hnot_0 : ¬(a = 0 ∧ b = 0) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
              by_cases ha : a = x <;> by_cases hb : b = x <;>
                by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
              all_goals try (exfalso; exact hnot_x ⟨ha, hb⟩)
              all_goals try (exfalso; exact hnot_0 ⟨ha0, hb0⟩)
              all_goals simp [ha, hb, ha0, hb0, eq_comm]
          rw [hdiag0, add_zero, Finset.sum_eq_single (⟨(a, b), hab⟩ : OffDiagIdx (r + 1))]
          · simp
          · intro p _ hpne
            have hnot : ¬(a = p.1.1 ∧ b = p.1.2) := fun ⟨h1,
              h2⟩ ↦ hpne (Subtype.ext (Prod.ext h1.symm h2.symm))
            by_cases h1 : a = p.1.1 <;> by_cases h2 : b = p.1.2
            · exact absurd ⟨h1, h2⟩ hnot
            all_goals simp [h1, h2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hdecomp]
      have hsum_in : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
          (∀ k ∈ s, inMW (f k)) → inMW (∑ k ∈ s, f k) := by
        classical
        intro ι s f hf
        refine Finset.induction_on s (fun _ ↦ by
          rw [Finset.sum_empty]
          exact ⟨Matrix.trace_zero _ _, by
            have h0 : matToVec 0 = 0 := by ext i; simp [matToVec, adjCoordsSUN]
            rw [h0]; exact W.zero_mem⟩) ?_ hf
        intro k t hkt ih hft
        rw [Finset.sum_insert hkt]
        exact hm_add (hft k (Finset.mem_insert_self k t))
          (ih fun j hj ↦ hft j (Finset.mem_insert_of_mem hj))
      exact hm_add
        (hsum_in Finset.univ _ fun p _ ↦ hm_smul _ (hall_off p.1.1 p.1.2 p.2))
        (hsum_in Finset.univ _ fun x _ ↦ hm_smul _ (hall_diag_diff x))
    rw [eq_top_iff]; intro u _
    have hu_in := (hall_tr (hvec_tr u)).2
    rwa [hmat_vec] at hu_in

/-- Traceless-adjoint `CompactNonAbelianGaugeCarrier (SUNGroup (r + 1)) (r * (r + 2))` (`1 ≤ r`). -/
def sunAdjCarrier (r : ℕ) (hr : 1 ≤ r) : CompactNonAbelianGaugeCarrier (SUNGroup (r + 1)) (r * (r +
  2)) where
  rep := sunAdjRep r
  two_le_dim := by nlinarith
  subspace_irred := sunAdjRep_isSubspaceIrreducible r hr

private lemma sunAdjRep_ker_card (r : ℕ) (hr : 1 ≤ r) :
    repKer (sunAdjRep r) = Subgroup.center (SUNGroup (r + 1)) ∧
    Nat.card (repKer (sunAdjRep r)) = r + 1 := by
  have hle : repKer (sunAdjRep r) ≤ Subgroup.center (SUNGroup (r + 1)) :=
    (repKer_le_center_of_simple (sunIsCompactConnectedSimpleLieGroup (r + 1) (by
      omega)) (sunAdjCarrier r hr)).1
  have hge : Subgroup.center (SUNGroup (r + 1)) ≤ repKer (sunAdjRep r) := by
    intro z hz
    obtain ⟨ζ, _, hnorm, hmat⟩ := (sun_mem_center_iff (by omega) z).mp hz
    have hmul : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    have hmul2 : star ζ * ζ = 1 := mul_comm (star ζ) ζ ▸ hmul
    rw [mem_repKer_iff]
    ext i j
    simp only [sunAdjRep, Matrix.of_apply, hmat, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,
      Algebra.smul_mul_assoc, Matrix.one_mul, Algebra.mul_smul_comm, Matrix.mul_one, smul_smul,
      hmul2, one_smul, adjCoordsSUN_basis, Matrix.one_apply]
  have heq : repKer (sunAdjRep r) = Subgroup.center (SUNGroup (r + 1)) := le_antisymm hle hge
  exact ⟨heq, heq ▸ sun_center_card (by omega)⟩

/-- Unified unitary representation of `SUNGroup (r + 1)` of dimension
`if m < r + 1 then Nat.choose (r + 1) m else r * (r + 2)` (`= (suQuot r m ...).faithfulRepDim`):
exterior power `Λ^m(ℂ^{r+1})` when `m < r + 1`, and traceless adjoint when `m = r + 1`. -/
def sunQuotRep (r m : ℕ) :
    ContUnitaryRep (SUNGroup (r + 1)) (if m < r + 1 then Nat.choose (r + 1) m else r * (r + 2)) :=
  if hlt : m < r + 1 then
    castContUnitaryRep (ite_eq_left hlt).symm (sunExtRep (r + 1) m)
  else
    castContUnitaryRep (ite_eq_right hlt).symm (sunAdjRep r)

/-- Unified `CompactNonAbelianGaugeCarrier` for `SUNGroup (r + 1)` realizing `suQuot r m`. -/
def sunQuotCarrier (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r + 1) :
    CompactNonAbelianGaugeCarrier (SUNGroup (r + 1))
      (if m < r + 1 then Nat.choose (r + 1) m else r * (r + 2)) where
  rep := sunQuotRep r m
  two_le_dim := (CompactSimpleGaugeFamily.suQuot r m hr hm2 hmdvd).two_le_faithfulRepDim
  subspace_irred := by
    unfold sunQuotRep
    split_ifs with hlt
    · rw [castContUnitaryRep_irred]
      exact sunExtRep_isSubspaceIrreducible (by omega) hlt
    · rw [castContUnitaryRep_irred]
      exact sunAdjRep_isSubspaceIrreducible r hr

private lemma sunQuotRep_ker_spec (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r + 1) :
    repKer (sunQuotRep r m) ≤ Subgroup.center (SUNGroup (r + 1)) ∧
    Nat.card (repKer (sunQuotRep r m)) = m := by
  unfold sunQuotRep
  split_ifs with hlt
  · rw [castContUnitaryRep_ker]
    exact sunExtRep_ker_card hr hm2 hmdvd hlt
  · rw [castContUnitaryRep_ker]
    have hm_le : m ≤ r + 1 := Nat.le_of_dvd (by omega) hmdvd
    have hm_eq : m = r + 1 := by omega
    subst hm_eq
    exact ⟨(sunAdjRep_ker_card r hr).1.le, (sunAdjRep_ker_card r hr).2⟩

/-- Normal central subgroup `ker(sunQuotRep r m) ◁ SUNGroup (r + 1)` defined uniformly for all `r, m
  : ℕ`. -/
def sunQuotKer (r m : ℕ) : Subgroup (SUNGroup (r + 1)) :=
  if 1 ≤ r ∧ 2 ≤ m ∧ m ∣ r + 1 then repKer (sunQuotRep r m) else ⊥

instance instNormalSUNQuotKer (r m : ℕ) : (sunQuotKer r m).Normal := by
  unfold sunQuotKer; split_ifs <;> infer_instance

private lemma isClosed_sunQuotKer (r m : ℕ) : IsClosed (sunQuotKer r m : Set (SUNGroup (r + 1))) :=
  by
  unfold sunQuotKer
  by_cases h : 1 ≤ r ∧ 2 ≤ m ∧ m ∣ r + 1 <;> simp only [h, ↓reduceIte]
  · exact isClosed_repKer _
  · rw [Subgroup.coe_bot]; exact isClosed_singleton

private lemma finite_sunQuotKer (r m : ℕ) : (sunQuotKer r m : Set (SUNGroup (r + 1))).Finite := by
  unfold sunQuotKer
  by_cases h : 1 ≤ r ∧ 2 ≤ m ∧ m ∣ r + 1 <;> simp only [h, ↓reduceIte]
  · exact (repKer_le_center_of_simple
      (sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega))
      (sunQuotCarrier r m h.1 h.2.1 h.2.2)).2
  · rw [Subgroup.coe_bot]; exact Set.finite_singleton 1

/-- The concrete cyclic-quotient compact Lie group `SUNQuotientGroup r m = SU(r+1) ⧸ ℤ_m`
(`1 ≤ r`, `2 ≤ m`, `m ∣ r + 1`), realizing the entire parameterized `suQuot` family (`A_r`). -/
def SUNQuotientGroup (r m : ℕ) : Type :=
  SUNGroup (r + 1) ⧸ sunQuotKer r m

instance instGroupSUNQuotientGroup (r m : ℕ) : Group (SUNQuotientGroup r m) :=
  QuotientGroup.Quotient.group (sunQuotKer r m)
instance instTopologicalSpaceSUNQuotientGroup (r m : ℕ) : TopologicalSpace (SUNQuotientGroup r m) :=
  QuotientGroup.instTopologicalSpace (sunQuotKer r m)
instance instIsTopologicalGroupSUNQuotientGroup (r m : ℕ) : IsTopologicalGroup (SUNQuotientGroup r
  m) :=
  QuotientGroup.instIsTopologicalGroup (sunQuotKer r m)
instance instCompactSpaceSUNQuotientGroup (r m : ℕ) : CompactSpace (SUNQuotientGroup r m) :=
  Quotient.compactSpace
instance instT2SpaceSUNQuotientGroup (r m : ℕ) : T2Space (SUNQuotientGroup r m) :=
  t2Space_quotient_of_isClosed (sunQuotKer r m) (isClosed_sunQuotKer r m)
instance instSecondCountableSUNQuotientGroup (r m : ℕ) : SecondCountableTopology (SUNQuotientGroup r
  m) :=
  secondCountable_quotient (sunQuotKer r m)
instance instMeasurableSpaceSUNQuotientGroup (r m : ℕ) : MeasurableSpace (SUNQuotientGroup r m) :=
  QuotientGroup.measurableSpace (sunQuotKer r m)
instance instBorelSpaceSUNQuotientGroup (r m : ℕ) : BorelSpace (SUNQuotientGroup r m) :=
  borelSpace_quotient_of_finite (sunQuotKer r m) (finite_sunQuotKer r m)

/-- Canonical continuous surjective `m`-sheeted central cover `sunQuotCover r m : SUNGroup (r + 1)
  →* SUNQuotientGroup r m`. -/
def sunQuotCover (r m : ℕ) : SUNGroup (r + 1) →* SUNQuotientGroup r m :=
  QuotientGroup.mk' (sunQuotKer r m)

private lemma continuous_sunQuotCover (r m : ℕ) : Continuous (sunQuotCover r m) :=
  continuous_quotient_mk'
private lemma surjective_sunQuotCover (r m : ℕ) : Function.Surjective (sunQuotCover r m) :=
  QuotientGroup.mk_surjective

private lemma sunQuotCover_ker_spec (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r + 1) :
    (sunQuotCover r m).ker ≤ Subgroup.center (SUNGroup (r + 1)) ∧
    Nat.card (sunQuotCover r m).ker = m := by
  have h1 : (sunQuotCover r m).ker = sunQuotKer r m := QuotientGroup.ker_mk' _
  have h2 : sunQuotKer r m = repKer (sunQuotRep r m) := ite_eq_left ⟨hr, hm2, hmdvd⟩
  rw [h1, h2]
  exact sunQuotRep_ker_spec r m hr hm2 hmdvd

/-- For every `1 ≤ r`, `2 ≤ m`, `m ∣ r + 1`, `SUNQuotientGroup r m` inhabits
`IsCompactConnectedSimpleLieGroup` with `quotientDatum = (CompactSimpleGaugeFamily.suQuot r m hr hm2
hmdvd).toCentralQuotientDatum`. -/
def sunQuotIsCompactConnectedSimpleLieGroup (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r +
  1) :
    IsCompactConnectedSimpleLieGroup (SUNQuotientGroup r m) := by
  let C := sunQuotCarrier r m hr hm2 hmdvd
  have heq_ker : sunQuotKer r m = repKer C.rep := ite_eq_left ⟨hr, hm2, hmdvd⟩
  let eG : (SUNGroup (r + 1) ⧸ repKer C.rep) ≃* SUNQuotientGroup r m :=
    QuotientGroup.quotientMulEquivOfEq heq_ker.symm
  let : T2Space (SUNGroup (r + 1) ⧸ repKer C.rep) :=
    t2Space_quotient_of_isClosed _ (isClosed_repKer _)
  let : SecondCountableTopology (SUNGroup (r + 1) ⧸ repKer C.rep) := secondCountable_quotient _
  let : BorelSpace (SUNGroup (r + 1) ⧸ repKer C.rep) := borelSpace_quotient_of_finite _
    (repKer_le_center_of_simple (sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega)) C).2
  have hcard_m : Nat.card (repKer C.rep) = m := (sunQuotRep_ker_spec r m hr hm2 hmdvd).2
  have hmul_eq : Nat.card (repKer C.rep) *
    (CompactSimpleGaugeFamily.suQuot r m hr hm2 hmdvd).centerOrder =
      (sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega)).quotientDatum.centerOrder := by
    rw [hcard_m]
    simpa [CompactSimpleGaugeFamily.centerOrder, sunIsCompactConnectedSimpleLieGroup,
      sunCentralQuotientDatum] using Nat.mul_div_cancel' hmdvd
  let L0 := centralQuotientIsCompactConnectedSimpleLieGroup
    (sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega))
    C
    (CompactSimpleGaugeFamily.suQuot r m hr hm2 hmdvd)
    hmul_eq (by omega)
  obtain ⟨hcont_fwd, hcont_inv⟩ := continuous_quotientMulEquivOfEq heq_ker.symm
  exact transportSimpleLieGroupOfMulEquiv L0 eG hcont_fwd hcont_inv

/-- Concrete faithful gauge carrier on `SUNQuotientGroup r m` (`1 ≤ r`, `2 ≤ m`, `m ∣ r + 1`). -/
def sunQuotFaithfulGaugeCarrier (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r + 1) :
    FaithfulGaugeCarrier (SUNQuotientGroup r m)
      (if m < r + 1 then Nat.choose (r + 1) m else r * (r + 2)) :=
  FaithfulGaugeCarrier.ofSimpleLieGroup (sunQuotIsCompactConnectedSimpleLieGroup r m hr hm2 hmdvd)
    (by
    let C := sunQuotCarrier r m hr hm2 hmdvd
    have heq_ker : sunQuotKer r m = repKer C.rep := ite_eq_left ⟨hr, hm2, hmdvd⟩
    let eG : (SUNGroup (r + 1) ⧸ repKer C.rep) ≃* SUNQuotientGroup r m :=
      QuotientGroup.quotientMulEquivOfEq heq_ker.symm
    have hinj0 := quotientContUnitaryRep_injective_of_eq_ker C.rep (repKer C.rep)
      (fun n hn ↦ (mem_repKer_iff _ n).mp hn)
      (fun g hg ↦ (mem_repKer_iff _ g).mpr hg)
    exact hinj0.comp eG.symm.injective)

/-!
## Section 7: Complete 13-Family Classical Synthesis & Sharp 4D Even-Box Large-Field Bound

We now assemble all `13` classical families of `CompactSimpleGaugeFamily` — the four simply
connected
series `SU(r+1)`, `Spin(2r+1)`, `Sp(r)`, `Spin(4k+2)`, `Spin(4k)` together with every non-trivial
central quotient `SU(r+1)/ℤ_m`, `SO(2r+1)`, `PSp(r)`, `SO(4k+2)`, `PSO(4k+2)`, `SO(4k)`, `Ss(4k)`,
and `PSO(4k)` — into a uniform concrete realization and universal-cover theorem, and record the
sharp four-dimensional even-box Wilson plaquette large-field bound for chiral Weyl `Spin(4k+2)`.
-/

/-- Predicate distinguishing the `7` exceptional constructors from the `13` classical constructors
of `CompactSimpleGaugeFamily`. -/
def isClassicalFamily : CompactSimpleGaugeFamily → Bool
  | .g2 | .f4 | .e6Sc | .e6Ad | .e7Sc | .e7Ad | .e8 => false
  | _ => true

private lemma son_quotientDatum_soOdd (r : ℕ) (hr : 2 ≤ r) :
    (sonIsCompactConnectedSimpleLieGroup (2 * r + 1) (by omega) (by omega)).quotientDatum =
      (CompactSimpleGaugeFamily.soOdd r hr).toCentralQuotientDatum := by
  have hne3 : 2 * r + 1 ≠ 3 := by omega
  have hnot_ev : ¬Even (2 * r + 1) := by
    rintro ⟨m, hm⟩; omega
  unfold sonIsCompactConnectedSimpleLieGroup
  rw [dite_eq_right hne3]
  dsimp only
  rw [dite_eq_right hnot_ev]
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  congr 1; simp

private lemma son_quotientDatum_soDodd (k : ℕ) (hk : 2 ≤ k) :
    (sonIsCompactConnectedSimpleLieGroup (4 * k + 2) (by omega) (by omega)).quotientDatum =
      (CompactSimpleGaugeFamily.soDodd k hk).toCentralQuotientDatum := by
  have hne3 : 4 * k + 2 ≠ 3 := by omega
  have hev : Even (4 * k + 2) := ⟨2 * k + 1, by omega⟩
  have hnot_ev2 : ¬Even ((4 * k + 2) / 2) := by
    have hd : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    rw [hd]; rintro ⟨m, hm⟩; omega
  have hne6 : 4 * k + 2 ≠ 6 := by omega
  unfold sonIsCompactConnectedSimpleLieGroup
  rw [dite_eq_right hne3]
  dsimp only
  rw [dite_eq_left hev, dite_eq_right hnot_ev2, dite_eq_right hne6]
  have hdiv : 2 * ((4 * k + 2) / 2 - 1) / 2 + 1 = 2 * k + 1 := by omega
  have hdiv2 : ((4 * k + 2) / 2 - 1) / 2 = k := by omega
  have hdiv4 : 4 * k / 2 / 2 = k := by omega
  simp [CompactSimpleGaugeFamily.toCentralQuotientDatum, CompactSimpleGaugeFamily.rootType, hdiv4]

private lemma son_quotientDatum_soDeven (k : ℕ) (hk : 2 ≤ k) :
    (sonIsCompactConnectedSimpleLieGroup (4 * k) (by omega) (by omega)).quotientDatum =
      (CompactSimpleGaugeFamily.soDeven k hk).toCentralQuotientDatum := by
  have hne3 : 4 * k ≠ 3 := by omega
  have hev : Even (4 * k) := ⟨2 * k, by omega⟩
  have hev2 : Even ((4 * k) / 2) := ⟨k, by omega⟩
  unfold sonIsCompactConnectedSimpleLieGroup
  rw [dite_eq_right hne3]
  dsimp only
  rw [dite_eq_left hev, dite_eq_left hev2]
  have hdiv : 4 * k / 4 = k := by omega
  simp [CompactSimpleGaugeFamily.toCentralQuotientDatum, CompactSimpleGaugeFamily.rootType, hdiv]

/-- **Complete 13-Family Classical Realization & Universal-Cover Theorem
(`classical13_universal_cover_and_faithful_complete`):**
For every classical constructor `F : CompactSimpleGaugeFamily` (`isClassicalFamily F = true`), there
exist:
1. A concrete compact connected simple Lie group `(G_F, L_F)` with exact quotient datum
   `L_F.quotientDatum = F.toCentralQuotientDatum` and faithful gauge carrier
   `FC_F : FaithfulGaugeCarrier G_F F.faithfulRepDim`;
2. A concrete simply-connected universal cover `(G̃_F, L̃_F)` with `L̃_F.quotientDatum.root =
   F.rootType`,
   `L̃_F.quotientDatum.pi1Order = 1`, and faithful gauge carrier `FC̃_F : FaithfulGaugeCarrier G̃_F
   d̃_F`;
3. A continuous surjective central covering homomorphism `π_F : G̃_F →* G_F` satisfying
   `π_F.ker ≤ Subgroup.center G̃_F`, `Nat.card π_F.ker = F.pi1Order`, and Haar pushforward
   `Measure.map π_F (probHaar G̃_F) = probHaar G_F`. -/
theorem classical13_universal_cover_and_faithful_complete
    (F : CompactSimpleGaugeFamily) (hclass : isClassicalFamily F = true) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc) (d_sc : ℕ)
      (_ : FaithfulGaugeCarrier G_sc d_sc)
      (π : G_sc →* G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      L_sc.quotientDatum.root = F.rootType ∧
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π ∧
      Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      Nat.card π.ker = F.pi1Order ∧
      Measure.map π (probHaar G_sc) = probHaar G_F := by
  have hid_cover : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G],
      Continuous (MonoidHom.id G) ∧ Function.Surjective (MonoidHom.id G) ∧
      (MonoidHom.id G).ker ≤ Subgroup.center G ∧ Nat.card (MonoidHom.id G).ker = 1 ∧
      Measure.map (MonoidHom.id G) (probHaar G) = probHaar G := by
    intro G _ _ _ _ _ _ _ _
    refine ⟨continuous_id, Function.surjective_id, ?_, ?_, Measure.map_id⟩
    · rw [MonoidHom.ker_id]; exact bot_le
    · rw [MonoidHom.ker_id]; simp
  cases F with
  | suSC r hr =>
      refine ⟨SUNGroup (r + 1), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega),
        sunFaithfulGaugeCarrier (r + 1) (by omega),
        SUNGroup (r + 1), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega), r + 1,
        sunFaithfulGaugeCarrier (r + 1) (by omega),
        MonoidHom.id _, ?_, rfl, rfl, ?_⟩
      · simp [sunIsCompactConnectedSimpleLieGroup, sunCentralQuotientDatum,
          CompactSimpleGaugeFamily.toCentralQuotientDatum, CompactSimpleGaugeFamily.rootType,
          CompactSimpleGaugeFamily.pi1Order, CompactSimpleGaugeFamily.centerOrder]
      · exact hid_cover (SUNGroup (r + 1))
  | suQuot r m hr hm2 hmdvd =>
      have hk := sunQuotCover_ker_spec r m hr hm2 hmdvd
      exact ⟨SUNQuotientGroup r m, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sunQuotIsCompactConnectedSimpleLieGroup r m hr hm2 hmdvd,
        sunQuotFaithfulGaugeCarrier r m hr hm2 hmdvd,
        SUNGroup (r + 1), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega), r + 1,
        sunFaithfulGaugeCarrier (r + 1) (by omega),
        sunQuotCover r m, rfl, rfl, rfl,
        continuous_sunQuotCover r m, surjective_sunQuotCover r m,
        hk.1, hk.2,
        probHaar_map_of_surjective (sunQuotCover r m) (continuous_sunQuotCover r m)
          (surjective_sunQuotCover r m)⟩
  | spinOdd r hr =>
      exact ⟨SpinOddGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spinOddIsCompactConnectedSimpleLieGroup r hr,
        spinOddFaithfulGaugeCarrier r hr,
        SpinOddGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spinOddIsCompactConnectedSimpleLieGroup r hr, 2 ^ r,
        spinOddFaithfulGaugeCarrier r hr,
        MonoidHom.id _, rfl, rfl, rfl, hid_cover (SpinOddGroup r)⟩
  | soOdd r hr =>
      have hk := spinOdd_center_and_ker_card r (by omega)
      exact ⟨SONGroup (2 * r + 1), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sonIsCompactConnectedSimpleLieGroup (2 * r + 1) (by omega) (by omega),
        sonFaithfulGaugeCarrier (2 * r + 1) (by omega),
        SpinOddGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spinOddIsCompactConnectedSimpleLieGroup r hr, 2 ^ r,
        spinOddFaithfulGaugeCarrier r hr,
        spinOddToSO r, son_quotientDatum_soOdd r hr, rfl, rfl,
        continuous_spinOddToSO r, surjective_spinOddToSO r (by omega),
        hk.1.le, hk.2.2,
        probHaar_map_of_surjective (spinOddToSO r) (continuous_spinOddToSO r)
          (surjective_spinOddToSO r (by omega))⟩
  | sp r hr =>
      exact ⟨SpGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spIsCompactConnectedSimpleLieGroup r hr,
        spFaithfulGaugeCarrier r hr,
        SpGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spIsCompactConnectedSimpleLieGroup r hr, 2 * r,
        spFaithfulGaugeCarrier r hr,
        MonoidHom.id _, rfl, rfl, rfl, hid_cover (SpGroup r)⟩
  | psp r hr =>
      have hk := pspCover_ker_spec r hr
      exact ⟨PSpGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        pspIsCompactConnectedSimpleLieGroup r hr,
        pspFaithfulGaugeCarrier r hr,
        SpGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spIsCompactConnectedSimpleLieGroup r hr, 2 * r,
        spFaithfulGaugeCarrier r hr,
        pspCover r, rfl, rfl, rfl,
        continuous_pspCover r, surjective_pspCover r,
        hk.1, hk.2,
        probHaar_map_of_surjective (pspCover r) (continuous_pspCover r) (surjective_pspCover r)⟩
  | spinDodd k hk =>
      exact ⟨Spin4k2Group k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4k2IsCompactConnectedSimpleLieGroup k hk,
        spin4k2FaithfulGaugeCarrier k hk,
        Spin4k2Group k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4k2IsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4k2FaithfulGaugeCarrier k hk,
        MonoidHom.id _, rfl, rfl, rfl, hid_cover (Spin4k2Group k)⟩
  | soDodd k hk =>
      have hk_spec := spin4k2ToSO_ker_spec k hk
      exact ⟨SONGroup (4 * k + 2), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sonIsCompactConnectedSimpleLieGroup (4 * k + 2) (by omega) (by omega),
        sonFaithfulGaugeCarrier (4 * k + 2) (by omega),
        Spin4k2Group k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4k2IsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4k2FaithfulGaugeCarrier k hk,
        spin4k2ToSO k hk, son_quotientDatum_soDodd k hk, rfl, rfl,
        continuous_spin4k2ToSO k hk, surjective_spin4k2ToSO k hk,
        hk_spec.1, hk_spec.2,
        probHaar_map_of_surjective (spin4k2ToSO k hk) (continuous_spin4k2ToSO k hk)
          (surjective_spin4k2ToSO k hk)⟩
  | psoDodd k hk =>
      have hk_spec := spin4k2ToPSO_spec k hk
      exact ⟨PSOGroup (4 * k + 2), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        psoDoddIsCompactConnectedSimpleLieGroup k hk,
        psoDoddFaithfulGaugeCarrier k hk,
        Spin4k2Group k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4k2IsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4k2FaithfulGaugeCarrier k hk,
        spin4k2ToPSO k hk, rfl, rfl, rfl,
        hk_spec.1, hk_spec.2.1, hk_spec.2.2.1, hk_spec.2.2.2,
        probHaar_map_of_surjective (spin4k2ToPSO k hk) hk_spec.1 hk_spec.2.1⟩
  | spinDeven k hk =>
      exact ⟨Spin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4kIsCompactConnectedSimpleLieGroup k hk,
        spin4kDiracFaithfulCarrier k hk,
        Spin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4kIsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4kDiracFaithfulCarrier k hk,
        MonoidHom.id _, rfl, rfl, rfl, hid_cover (Spin4kGroup k)⟩
  | soDeven k hk =>
      have hk_spec := spin4kToSO_ker_spec k hk
      exact ⟨SONGroup (4 * k), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sonIsCompactConnectedSimpleLieGroup (4 * k) (by omega) (by omega),
        sonFaithfulGaugeCarrier (4 * k) (by omega),
        Spin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4kIsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4kDiracFaithfulCarrier k hk,
        spin4kToSO k hk, son_quotientDatum_soDeven k hk, rfl, rfl,
        continuous_spin4kToSO hk, (spin4kToSO_surjective_and_center k hk).1,
        hk_spec.1, hk_spec.2,
        probHaar_map_of_surjective (spin4kToSO k hk) (continuous_spin4kToSO hk)
          (spin4kToSO_surjective_and_center k hk).1⟩
  | ssDeven k hk =>
      have hk_spec := semiSpin4kCover_ker_spec k hk
      exact ⟨SemiSpin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        semiSpin4kIsCompactConnectedSimpleLieGroup k hk,
        semiSpin4kFaithfulGaugeCarrier k hk,
        Spin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4kIsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4kDiracFaithfulCarrier k hk,
        semiSpin4kCover k, rfl, rfl, rfl,
        continuous_semiSpin4kCover k, surjective_semiSpin4kCover k,
        hk_spec.1, hk_spec.2,
        probHaar_map_of_surjective (semiSpin4kCover k) (continuous_semiSpin4kCover k)
          (surjective_semiSpin4kCover k)⟩
  | psoDeven k hk =>
      have hk_spec := spin4kToPSO_spec k hk
      exact ⟨PSOGroup (4 * k), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        psoDevenIsCompactConnectedSimpleLieGroup k hk,
        psoDevenFaithfulGaugeCarrier k hk,
        Spin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4kIsCompactConnectedSimpleLieGroup k hk, 2 ^ (2 * k),
        spin4kDiracFaithfulCarrier k hk,
        spin4kToPSO k hk, rfl, rfl, rfl,
        hk_spec.1, hk_spec.2.1, hk_spec.2.2.1, hk_spec.2.2.2,
        probHaar_map_of_surjective (spin4kToPSO k hk) hk_spec.1 hk_spec.2.1⟩
  | g2 | f4 | e6Sc | e6Ad | e7Sc | e7Ad | e8 =>
      simp [isClassicalFamily] at hclass

/-- Staked alias (`CS7`) for `classical13_universal_cover_and_faithful_complete`. -/
alias classical13_universal_cover_and_cp9_complete :=
  classical13_universal_cover_and_faithful_complete

/-- **Sharp 4D Even-Box Wilson Plaquette Large-Field Bound for Chiral Weyl `Spin(4k+2)`
(`spin4k2_plaquette_largeField_sharp_evenBox`):**
Applies `simple_lie_plaquette_largeField_evenBox` to the chiral Weyl gauge group `Spin4k2Group k`
(`k ≥ 2`, `Spin(10)` Grand Unification at `k = 2`), yielding a box-uniform `C_rate > 0` bounding
`wilsonProb4D` of single-plaquette action deficit `≥ δ` by
`C_rate * β ^ (8 * simpleLieDim (spin4k2IsCompactConnectedSimpleLieGroup k hk)) * exp (-(β * δ))`
on every four-dimensional periodic torus with four even side lengths. -/
theorem spin4k2_plaquette_largeField_sharp_evenBox (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D (Spin4k2Group k)
            (spin4k2IsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β N
            {U | δ ≤ ((spin4k2IsCompactConnectedSimpleLieGroup k hk).repDim : ℝ) -
              (spin4k2IsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq (plaquetteHolonomy4D
                U p)} ≤
          C_rate * β ^ (8 * simpleLieDim (spin4k2IsCompactConnectedSimpleLieGroup k hk)) *
            Real.exp (-(β * δ)) :=
  simple_lie_plaquette_largeField_evenBox (spin4k2IsCompactConnectedSimpleLieGroup k hk)

end

end Aperanton.ClassicalSpAndSpinGroups4D
