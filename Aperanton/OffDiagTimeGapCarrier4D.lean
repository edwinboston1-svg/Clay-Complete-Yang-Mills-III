/-
  Aperanton/OffDiagTimeGapCarrier4D.lean -- W1 FOR THE FAMILY ITSELF, AND FOR THE LIMIT OF A3
  (the second half of row G12, row G0a and row G12c of the page's section 50).

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 50.6 (rows
  G0a and G12) and 50.15 (staked alone, `57b4f4cfc8`, before any line of this file).

  What is proved.
   `timeGapWall_of_kern`: W1 for the form of the datum is W1 for the family itself when the
      kernel of the datum is the value of the family on the reflected products.
   G12, its second half  `timeGapWall_of_laws`: the laws of a limit, the invariance under `O(4)`
      and the reality on the real functions give `TimeGapWall S` (by `kern_eq_pairVal`,
      `pairVal_symm_of_perm_o4` and `pairVal_im_eq_zero_of_real` of section 40).
   G12c  `coin_timeGapWallKern`, `coin_timeGapWall`: the fair sign of section 34, a family with no
      time evolution, has both.  The hypotheses of `timeGapWallKern_of_laws` are inhabited, and W1
      is no sign of a dynamics.
   G0a  `carrier_cube_laws_ball`: A2 (`carrier_cube_euclideanFields_ball`) with what its proof
      holds and does not return, the laws of the limit and its invariance under `O(4)`.
      `carrier_cube_laws_gap_ball`: A3 (`carrier_cube_euclidean_gap_ball`) the same way, with the
      reality of the limit on the real functions.
   G12 at A3  `carrier_cube_timeGapWall_ball`: on A3's hypotheses, `TimeGapWall S` for the limit.

  The three hypotheses of A3 on the lattice (`hoffB`, `hrot`, `hgap`) are carried as hypotheses,
  word for word as in A3.  No statement about a lattice is derived in this file, and none of the
  three is proved.

  NOT proved here: W0, for any family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeGapLimit4D
import Aperanton.OffDiagCoinControl4D
import Aperanton.OffDiagCompactnessBall4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagTimeGap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime

noncomputable section

/-! ## W1 for the family itself -/

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- W1 for the form of the datum is W1 for the family itself, when the kernel of the datum is the
value of the family on the reflected products. -/
theorem timeGapWall_of_kern (h : TimeGapWallKern S)
    (hk : ∀ P Q : PChain, ((kern S P Q : ℝ) : ℂ) = pairVal S P Q) : TimeGapWall S := by
  intro m μ hμ
  obtain ⟨Kc, κ, hK⟩ := h m μ hμ
  refine ⟨Kc, κ, fun L hL ↦ ?_⟩
  obtain ⟨G, hG1, hG2, hG3⟩ := hK L hL
  exact ⟨G, hG1, fun t ht ↦ (hG2 t ht).trans (hk vac (wordChain m L t)), hG3⟩

/-- **ROW G12, ITS SECOND HALF: W1 FOR THE FAMILY ITSELF**, from the laws of a limit, the
invariance under `O(4)` and the reality on the real functions. -/
theorem timeGapWall_of_laws {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0) : TimeGapWall S :=
  timeGapWall_of_kern (timeGapWallKern_of_laws hC₀ hlaws)
    (kern_eq_pairVal (pairVal_symm_of_perm_o4 hlaws.perm ho4)
      (pairVal_im_eq_zero_of_real hreal))

end Family

/-! ## Row G12c: the hypotheses are inhabited -/

/-- **ROW G12c**: the fair sign of section 34, a family with no time evolution, has W1 for the
form of its datum. -/
theorem coin_timeGapWallKern : TimeGapWallKern modelS :=
  timeGapWallKern_of_laws le_rfl coin_limitLaws

/-- **ROW G12c**: and W1 for the family itself. -/
theorem coin_timeGapWall : TimeGapWall modelS :=
  timeGapWall_of_kern coin_timeGapWallKern coin_kern_eq_pairVal

/-! ## Row G0a: A2 and A3 with the laws exported -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **ROW G0a, FOR A2**: on the hypotheses of `carrier_cube_euclideanFields_ball`, its subsequence
and its limit with the laws of the limit and its invariance under `O(4)`, which that proof holds
and does not return.  `hoffB` and `hrot` are hypotheses; neither is proved. -/
theorem carrier_cube_laws_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        OffDiagLimitLaws C₀ S ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F) = S n F) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
          inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  obtain ⟨ν, hν, S, hconv, hlaws, hpv, hS, hψ⟩ :=
    exists_limit_with_excited_ball N_lat hN_even a_lat ha_pos ha_zero hIR β_lat
      C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv
      (fun _ ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq) (fun _ ↦ 1) hr
      (fun m y U V h ↦
        Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_local C.wilsonPlaq y U V h)
      (fun m y ↦
        Aperanton.ContinuumO4Restoration4D.continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
      (fun m y v U ↦
        Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_shift C.wilsonPlaq y v U)
      (fun m y U ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_cellRefl0 C.wilsonPlaq
        C.wilsonPlaq_conj C.wilsonPlaq_inv y U)
      R hR t₀ ht₀ f hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F :=
    Aperanton.ContinuumO4Restoration4D.continuum_o4_of_lattice_perm_and_asymptotic_rot01
      N_lat a_lat β_lat C.wilsonPlaq_conj C.wilsonPlaq_inv
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)
      (fun m σ y U ↦ Aperanton.ContinuumO4Restoration4D.selfNorm_ofPerm_invariant σ C.wilsonPlaq
        (β_lat m) (a_lat m) (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        (fun z W ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_ofPerm σ C.wilsonPlaq
          C.wilsonPlaq_inv z W) R hR t₀ ht₀ f hf_bdd hf_pos y U)
      ν S hconv hS.l1 (fun n F ↦ (hrot n F).comp hν.tendsto_atTop)
  exact ⟨ν, hν, S, hconv, hlaws, ho4,
    hlaws.euclideanFields hC₀ ho4 ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpv⟩, hS, hψ⟩

/-- **ROW G0a, FOR A3**: on the hypotheses of A3 (`carrier_cube_euclidean_gap_ball`) and nothing
more, A3's subsequence and limit with the convergence at every order, the laws of the limit, its
invariance under `O(4)`, the record `EuclideanFields`, its reality on the real functions, the gap
`Δ` of its datum, and a vector orthogonal to the vacuum and not 0.  `hoffB`, `hrot` and `hgap`
are hypotheses; none of the three is proved. -/
theorem carrier_cube_laws_gap_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        OffDiagLimitLaws C₀ S ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F) = S n F) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hS, hψ⟩ :=
    carrier_cube_laws_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot
  have hreal : ∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
      (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0 := fun r F hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos) ν S hconv r F hF
  exact ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, hS,
    offDiag_hasMassGap_of_lattice_contraction N_lat a_lat β_lat
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos) ν hν S hconv hS hΔ hgap, hψ⟩

/-- **ROW G12 AT A3: W1 FOR THE LIMIT OF A3.**  On the hypotheses of A3 and nothing more, A3's
subsequence and limit with the conclusions of row G0a and `TimeGapWall S`: for every `m`, every
`μ > 0` and all letters of margin at least `μ`, the function of the gaps
`t ↦ S (m + 1) (the product of the word)` is the restriction to the positive reals of a function
differentiable over `ℂ` on the product of right half-planes, with the bound of W1.  `hoffB`, `hrot`
and `hgap` are hypotheses; none of the three is proved. -/
theorem carrier_cube_timeGapWall_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        OffDiagLimitLaws C₀ S ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F) = S n F) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
        TimeGapWall S ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, hS, hgapD, hψ⟩ :=
    carrier_cube_laws_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, timeGapWall_of_laws hC₀ hlaws ho4 hreal,
    hS, hgapD, hψ⟩

end Lattice

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.timeGapWall_of_kern
#print axioms Aperanton.OffDiagTimeGap.timeGapWall_of_laws
#print axioms Aperanton.OffDiagTimeGap.coin_timeGapWallKern
#print axioms Aperanton.OffDiagTimeGap.coin_timeGapWall
#print axioms Aperanton.OffDiagTimeGap.carrier_cube_laws_ball
#print axioms Aperanton.OffDiagTimeGap.carrier_cube_laws_gap_ball
#print axioms Aperanton.OffDiagTimeGap.carrier_cube_timeGapWall_ball
