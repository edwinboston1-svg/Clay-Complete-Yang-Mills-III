/-
  Aperanton/CubeFieldStaticResponse4D.lean -- THE COVARIANCE OF THE CUBE FIELD WITH THE PLAQUETTE
  SUM OF EACH COORDINATE PLANE IS ONE SIXTH OF ITS COVARIANCE WITH THE ACTION, AND THAT HAS A FLOOR
  THAT DOES NOT DEPEND ON THE BOX.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 78 (staked before this module, commit 455a6e311e); it is H5b and the row "in 2" of the
  chain of section 77 for the record's 5.1 (ii).  Seat iii-6f, 2026-11-18.

  `planeSum s pq U` is the sum of the plaquette values of ONE coordinate plane `pq`;
  `plaqSum s = Σ_pq planeSum s pq` is the action at the coupling one; `φ_x = plaqCubeCellField s x`
  the average of `s` over the 24 faces of the cube at `x`, divided by `s 1`.

   SR1  `plaqSum_eq_sum_planeSum`.
   SR2  `planeSum_shiftConfig`, `plaqSum_shiftConfig`: invariance under the translations.
   SR3  `planeSum_actConfIso_ofPerm`: on `cube4 L` a permutation `σ` of the axes carries the sum of
        the plane `pq` to the sum of the plane `permPlane σ pq`.
   SR4  `expect_cube_mul_invariant`: `E[φ_x T] = E[φ_0 T]` for `T` invariant under the translations.
   SR5  `expect_cube_mul_planeSum_perm`, `expect_planeSum_perm`: on `cube4 L` the expectations of
        `φ_x · planeSum` and of `planeSum` do not see a permutation of the axes.
   SR6  `exists_permPlane_eq`: the permutations of the axes are transitive on the six planes.
   SR7  `sum_plaqCubeCellField`: `Σ_x φ_x U = plaqSum s U / (6 s 1)`.
   SR8  `card_mul_cov_cube_plaqSum`: `card(sites) · Cov(φ_x, plaqSum) = actionVariance / (6 s 1)`;
        `card(sites) = ∏ N μ` is the kernel's `card_site4D` (`card_site4D_real` is its cast).
   SR9  `cov_cube_planeSum`: on `cube4 L`, `Cov(φ_x, planeSum pq) = Cov(φ_x, plaqSum) / 6`.
   SR10 `cov_cube_planeSum_ge`: on `cube4 L`, `L ≥ 2`, `|s| ≤ B`, `0 < s 1`:
        `exp (-48 B |β|) · haarVar s / (2916 s 1) ≤ Cov(φ_x, planeSum pq)` for every plane.

  WHAT IS NOT PROVED.  The 24-face form of the symmetry (`Cov(φ_x, s_f) = Var(φ_x)` for one face).
  The tube and its tail.  The reflection through a layer.  The regrouping of `latVar` by layers.
  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ActionVarianceFloor4D
import Aperanton.ContinuumO4Restoration4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.CubeFieldStaticResponse4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys Aperanton.ActionVarianceFloor4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4

noncomputable section

set_option quotPrecheck false in
local notation "Pl4" => { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-! ## Part 0. The six planes and the 24 faces -/

/-- Each coordinate plane holds four of the 24 faces of the unit cube.  (That there are six planes
is the kernel's `card_orientedPlanes4D`.) -/
lemma card_faces_of_plane (pq : Pl4) :
    (Finset.univ.filter (fun f : CubeFace4D ↦ f.1.2 = pq)).card = 4 := by
  revert pq
  decide +kernel

/-- A function of the plane of a face, summed over the 24 faces. -/
lemma sum_cubeFace_plane (g : Pl4 → ℝ) :
    ∑ f : CubeFace4D, g f.1.2 = 4 * ∑ pq : Pl4, g pq := by
  have hfib := Finset.sum_fiberwise' (Finset.univ : Finset CubeFace4D)
    (fun f : CubeFace4D ↦ f.1.2) g
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [Finset.sum_const, card_faces_of_plane pq, nsmul_eq_mul]
  norm_num

/-- Two distinct axes are carried to two distinct axes by a permutation. -/
lemma exists_perm_two {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin 4), σ a = a' ∧ σ b = b' := by
  have h1 : Equiv.swap a a' a = a' := Equiv.swap_apply_left a a'
  have h2 : a' ≠ Equiv.swap a a' b := by
    intro h
    have h3 : Equiv.swap a a' a = Equiv.swap a a' b := h1.trans h
    exact hab ((Equiv.swap a a').injective h3)
  refine ⟨Equiv.swap (Equiv.swap a a' b) b' * Equiv.swap a a', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne h2 hab'
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

/-- **SR6. THE PERMUTATIONS OF THE AXES ARE TRANSITIVE ON THE SIX PLANES.** -/
theorem exists_permPlane_eq (pq pq' : Pl4) :
    ∃ σ : Equiv.Perm (Fin 4), permPlane σ pq = pq' := by
  rcases pq with ⟨⟨a, b⟩, hab⟩
  rcases pq' with ⟨⟨a', b'⟩, hab'⟩
  have hab1 : a < b := hab
  have hab1' : a' < b' := hab'
  obtain ⟨σ, hσa, hσb⟩ := exists_perm_two (ne_of_lt hab1) (ne_of_lt hab1')
  refine ⟨σ, ?_⟩
  have h : σ a < σ b := by
    rw [hσa, hσb]
    exact hab1'
  unfold permPlane
  simp only [h, ↓reduceDIte]
  exact Subtype.ext (Prod.ext hσa hσb)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. The plaquette sum of a plane, in every periodic box -/

section Box

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The sum of the plaquette values of one coordinate plane. -/
def planeSum (s : G → ℝ) (pq : Pl4) (U : Link4D N → G) : ℝ :=
  ∑ w : Site4D N, s (plaquetteHolonomy4D U (w, pq))

lemma continuous_planeSum {s : G → ℝ} (hs : Continuous s) (pq : Pl4) :
    Continuous (fun U : Link4D N → G ↦ planeSum s pq U) := by
  unfold planeSum
  exact continuous_finsetSum _ fun w _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (w, pq))

/-- **SR1. THE ACTION IS THE SUM OF THE SIX PLANE SUMS.** -/
theorem plaqSum_eq_sum_planeSum (s : G → ℝ) (U : Link4D N → G) :
    plaqSum s U = ∑ pq : Pl4, planeSum s pq U := by
  unfold plaqSum planeSum
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **SR2. THE SUM OF A PLANE IS INVARIANT UNDER THE TRANSLATIONS.** -/
theorem planeSum_shiftConfig (s : G → ℝ) (pq : Pl4) (v : Site4D N) (U : Link4D N → G) :
    planeSum s pq (shiftConfig v U) = planeSum s pq U := by
  unfold planeSum
  have h := Equiv.sum_comp (Equiv.addRight v)
    (fun w : Site4D N ↦ s (plaquetteHolonomy4D (shiftConfig v U) (w, pq)))
  refine h.symm.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  change s (plaquetteHolonomy4D (shiftConfig v U) (w + v, pq)) =
    s (plaquetteHolonomy4D U (w, pq))
  rw [plaquetteHolonomy4D_shiftConfig]

/-- The action is invariant under the translations. -/
theorem plaqSum_shiftConfig (s : G → ℝ) (v : Site4D N) (U : Link4D N → G) :
    plaqSum s (shiftConfig v U) = plaqSum s U := by
  rw [plaqSum_eq_sum_planeSum s (shiftConfig v U), plaqSum_eq_sum_planeSum s U]
  exact Finset.sum_congr rfl fun pq _ ↦ planeSum_shiftConfig s pq v U

/-- **SR4. THE CUBE FIELD AGAINST A TRANSLATION-INVARIANT FUNCTION: THE SAME AT EVERY SITE.** -/
theorem expect_cube_mul_invariant (s : G → ℝ) (β : ℝ) (T : (Link4D N → G) → ℝ)
    (hT : ∀ (v : Site4D N) (U : Link4D N → G), T (shiftConfig v U) = T U) (x : Site4D N) :
    ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * T U) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s 0 U * T U) :=
  ymExpect4D_site_const (G := G) (N := N) s β (fun y U ↦ plaqCubeCellField s y U * T U)
    (fun y v U ↦ by rw [plaqCubeCellField_shift, hT]) x

/-- **SR7. THE SUM OF THE CUBE FIELD OVER THE SITES IS THE ACTION OVER `6 s 1`.** -/
theorem sum_plaqCubeCellField (s : G → ℝ) (U : Link4D N → G) :
    ∑ x : Site4D N, plaqCubeCellField s x U = plaqSum s U / (6 * s 1) := by
  have hface : ∀ f : CubeFace4D,
      ∑ x : Site4D N, s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) =
        planeSum s f.1.2 U := by
    intro f
    unfold planeSum
    have hshift : ∀ x : Site4D N, cubeShiftSite x f.1.1 =
        (Equiv.addRight (fun ν : Fin 4 ↦ if f.1.1 ν then (1 : ZMod (N ν)) else 0)) x := by
      intro x
      funext ν
      rfl
    simp only [hshift]
    exact Equiv.sum_comp
      (Equiv.addRight (fun ν : Fin 4 ↦ if f.1.1 ν then (1 : ZMod (N ν)) else 0))
      (fun w : Site4D N ↦ s (plaquetteHolonomy4D U (w, f.1.2)))
  have hsum : ∑ x : Site4D N, ∑ f : CubeFace4D,
      s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) = 4 * plaqSum s U := by
    calc ∑ x : Site4D N, ∑ f : CubeFace4D,
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))
        = ∑ f : CubeFace4D, ∑ x : Site4D N,
            s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) := Finset.sum_comm
      _ = ∑ f : CubeFace4D, planeSum s f.1.2 U := Finset.sum_congr rfl fun f _ ↦ hface f
      _ = 4 * ∑ pq : Pl4, planeSum s pq U := sum_cubeFace_plane (fun pq ↦ planeSum s pq U)
      _ = 4 * plaqSum s U := by rw [plaqSum_eq_sum_planeSum s U]
  unfold plaqCubeCellField
  rw [← Finset.sum_div, hsum]
  by_cases h1 : s 1 = 0
  · simp [h1]
  · have h24 : (24 : ℝ) * s 1 ≠ 0 := mul_ne_zero (by norm_num) h1
    have h6 : (6 : ℝ) * s 1 ≠ 0 := mul_ne_zero (by norm_num) h1
    rw [div_eq_div_iff h24 h6]
    ring

/-- The number of sites of a periodic box, as a real number (the kernel's `card_site4D`, cast). -/
lemma card_site4D_real : (Fintype.card (Site4D N) : ℝ) = ∏ μ : Fin 4, (N μ : ℝ) := by
  rw [card_site4D N, Nat.cast_prod]

/-- **SR8. THE COVARIANCE OF THE CUBE FIELD WITH THE ACTION IS THE VARIANCE OF THE ACTION PER
SITE, OVER `6 s 1`.** -/
theorem card_mul_cov_cube_plaqSum {s : G → ℝ} (hs : Continuous s) (β : ℝ) (x : Site4D N) :
    (Fintype.card (Site4D N) : ℝ) *
        (ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * plaqSum s U) -
          ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) *
            ymExpect4D G s β N (plaqSum s)) =
      actionVariance s β N / (6 * s 1) := by
  have hS : ∀ (v : Site4D N) (U : Link4D N → G), plaqSum s (shiftConfig v U) = plaqSum s U :=
    fun v U ↦ plaqSum_shiftConfig s v U
  have hcS : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have hcφ : ∀ y : Site4D N, Continuous (fun U : Link4D N → G ↦ plaqCubeCellField s y U) :=
    fun y ↦ continuous_plaqCubeCellField hs y
  have h2 : ∀ y : Site4D N,
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U * plaqSum s U) =
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * plaqSum s U) := fun y ↦
    (expect_cube_mul_invariant s β (plaqSum s) hS y).trans
      (expect_cube_mul_invariant s β (plaqSum s) hS x).symm
  have h1 : ∀ y : Site4D N,
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U) =
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) := fun y ↦
    (ymExpect4D_site_const (G := G) (N := N) s β (fun z U ↦ plaqCubeCellField s z U)
      (fun z v U ↦ plaqCubeCellField_shift s z v U) y).trans
    (ymExpect4D_site_const (G := G) (N := N) s β (fun z U ↦ plaqCubeCellField s z U)
      (fun z v U ↦ plaqCubeCellField_shift s z v U) x).symm
  have e2 : ∑ y : Site4D N,
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U * plaqSum s U) =
      1 / (6 * s 1) * ymExpect4D G s β N (fun U ↦ plaqSum s U ^ 2) := by
    have hsumE := ymExpect4D_sum (G := G) (N := N) hs β Finset.univ
      (fun (y : Site4D N) (U : Link4D N → G) ↦ plaqCubeCellField s y U * plaqSum s U)
      (fun y _ ↦ (hcφ y).mul hcS)
    have hpt : (fun U : Link4D N → G ↦
        ∑ y : Site4D N, plaqCubeCellField s y U * plaqSum s U) =
        fun U ↦ 1 / (6 * s 1) * plaqSum s U ^ 2 := by
      funext U
      rw [← Finset.sum_mul, sum_plaqCubeCellField]
      ring
    calc ∑ y : Site4D N, ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U * plaqSum s U)
        = ymExpect4D G s β N
            (fun U ↦ ∑ y : Site4D N, plaqCubeCellField s y U * plaqSum s U) := hsumE.symm
      _ = ymExpect4D G s β N (fun U ↦ 1 / (6 * s 1) * plaqSum s U ^ 2) := by rw [hpt]
      _ = 1 / (6 * s 1) * ymExpect4D G s β N (fun U ↦ plaqSum s U ^ 2) :=
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (1 / (6 * s 1))
            (fun U ↦ plaqSum s U ^ 2)
  have e1 : ∑ y : Site4D N, ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U) =
      1 / (6 * s 1) * ymExpect4D G s β N (plaqSum s) := by
    have hsumE := ymExpect4D_sum (G := G) (N := N) hs β Finset.univ
      (fun (y : Site4D N) (U : Link4D N → G) ↦ plaqCubeCellField s y U) (fun y _ ↦ hcφ y)
    have hpt : (fun U : Link4D N → G ↦ ∑ y : Site4D N, plaqCubeCellField s y U) =
        fun U ↦ 1 / (6 * s 1) * plaqSum s U := by
      funext U
      rw [sum_plaqCubeCellField]
      ring
    calc ∑ y : Site4D N, ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U)
        = ymExpect4D G s β N (fun U ↦ ∑ y : Site4D N, plaqCubeCellField s y U) := hsumE.symm
      _ = ymExpect4D G s β N (fun U ↦ 1 / (6 * s 1) * plaqSum s U) := by rw [hpt]
      _ = 1 / (6 * s 1) * ymExpect4D G s β N (plaqSum s) :=
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (1 / (6 * s 1))
            (plaqSum s)
  have c2 : (Fintype.card (Site4D N) : ℝ) *
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * plaqSum s U) =
      1 / (6 * s 1) * ymExpect4D G s β N (fun U ↦ plaqSum s U ^ 2) := by
    calc (Fintype.card (Site4D N) : ℝ) *
          ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * plaqSum s U)
        = ∑ _y : Site4D N,
            ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * plaqSum s U) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ y : Site4D N,
            ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U * plaqSum s U) :=
          Finset.sum_congr rfl fun y _ ↦ (h2 y).symm
      _ = 1 / (6 * s 1) * ymExpect4D G s β N (fun U ↦ plaqSum s U ^ 2) := e2
  have c1 : (Fintype.card (Site4D N) : ℝ) *
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) =
      1 / (6 * s 1) * ymExpect4D G s β N (plaqSum s) := by
    calc (Fintype.card (Site4D N) : ℝ) * ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U)
        = ∑ _y : Site4D N, ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ y : Site4D N, ymExpect4D G s β N (fun U ↦ plaqCubeCellField s y U) :=
          Finset.sum_congr rfl fun y _ ↦ (h1 y).symm
      _ = 1 / (6 * s 1) * ymExpect4D G s β N (plaqSum s) := e1
  unfold actionVariance
  linear_combination c2 - ymExpect4D G s β N (plaqSum s) * c1

end Box

/-! ## Part 2. The cubic box: the six planes are one orbit -/

section Cube

variable {L : ℕ} [NeZero L]

/-- **SR3. A PERMUTATION OF THE AXES CARRIES THE SUM OF A PLANE TO THE SUM OF ITS IMAGE.** -/
theorem planeSum_actConfIso_ofPerm (σ : Equiv.Perm (Fin 4)) (s : G → ℝ)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (pq : Pl4) (U : Link4D (cube4 L) → G) :
    planeSum s pq (actConfIso G (ofPerm σ) U) = planeSum s (permPlane σ pq) U := by
  unfold planeSum
  have h := Equiv.sum_comp
    (actSiteEquiv (N := fun _ : Fin 4 ↦ L) (N' := fun _ : Fin 4 ↦ L) (ofPerm σ)
      (isoCompat L (ofPerm σ)))
    (fun w : Site4D (fun _ : Fin 4 ↦ L) ↦
      s (plaquetteHolonomy4D (actConfIso G (ofPerm σ) U) (w, pq)))
  refine h.symm.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  exact s_plaquetteHolonomy4D_actConfIso_ofPerm σ s hs_inv w pq U

/-- **SR5 (the mean).** -/
theorem expect_planeSum_perm (σ : Equiv.Perm (Fin 4)) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (pq : Pl4) :
    ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s (permPlane σ pq) U) =
      ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) := by
  have hinv := ymExpect4D_actConfIso G (L := L) (ofPerm σ) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦ planeSum s pq U)
  have hpt : (fun U : Link4D (cube4 L) → G ↦ planeSum s pq (actConfIso G (ofPerm σ) U)) =
      fun U ↦ planeSum s (permPlane σ pq) U := by
    funext U
    exact planeSum_actConfIso_ofPerm σ s hs_inv pq U
  have hE := congrArg (fun F : (Link4D (cube4 L) → G) → ℝ ↦ ymExpect4D G s β (cube4 L) F) hpt
  exact hE.symm.trans hinv

/-- **SR5. THE CUBE FIELD AGAINST THE SUM OF A PLANE DOES NOT SEE A PERMUTATION OF THE AXES.** -/
theorem expect_cube_mul_planeSum_perm (σ : Equiv.Perm (Fin 4)) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (x : Site4D (cube4 L)) (pq : Pl4) :
    ymExpect4D G s β (cube4 L)
        (fun U ↦ plaqCubeCellField s x U * planeSum s (permPlane σ pq) U) =
      ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) := by
  have hinv := ymExpect4D_actConfIso G (L := L) (ofPerm σ) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      plaqCubeCellField s (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) U * planeSum s pq U)
  have hpt : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField s (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x)
          (actConfIso G (ofPerm σ) U) * planeSum s pq (actConfIso G (ofPerm σ) U)) =
      fun U ↦ plaqCubeCellField s x U * planeSum s (permPlane σ pq) U := by
    funext U
    have ha := plaqCubeCellField_ofPerm σ s hs_inv x U
    have hb := planeSum_actConfIso_ofPerm σ s hs_inv pq U
    exact congrArg₂ (fun p q : ℝ ↦ p * q) ha hb
  have hE := congrArg (fun F : (Link4D (cube4 L) → G) → ℝ ↦ ymExpect4D G s β (cube4 L) F) hpt
  have h1 : ymExpect4D G s β (cube4 L)
      (fun U ↦ plaqCubeCellField s x U * planeSum s (permPlane σ pq) U) =
      ymExpect4D G s β (cube4 L) (fun U ↦
        plaqCubeCellField s (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) U *
          planeSum s pq U) := hE.symm.trans hinv
  have h2 := expect_cube_mul_invariant (N := cube4 L) s β (planeSum s pq)
    (fun v U ↦ planeSum_shiftConfig s pq v U) (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x)
  have h3 := expect_cube_mul_invariant (N := cube4 L) s β (planeSum s pq)
    (fun v U ↦ planeSum_shiftConfig s pq v U) x
  exact h1.trans (h2.trans h3.symm)

/-- **SR9. THE COVARIANCE OF THE CUBE FIELD WITH THE SUM OF EACH PLANE IS ONE SIXTH OF ITS
COVARIANCE WITH THE ACTION.** -/
theorem cov_cube_planeSum {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (x : Site4D (cube4 L)) (pq : Pl4) :
    ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) -
        ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) =
      (ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * plaqSum s U) -
        ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β (cube4 L) (plaqSum s)) / 6 := by
  have ha : ∀ pq' : Pl4,
      ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * planeSum s pq' U) =
        ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) := by
    intro pq'
    obtain ⟨σ, hσ⟩ := exists_permPlane_eq pq pq'
    subst hσ
    exact expect_cube_mul_planeSum_perm σ hs_conj hs_inv β x pq
  have hb : ∀ pq' : Pl4,
      ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq' U) =
        ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) := by
    intro pq'
    obtain ⟨σ, hσ⟩ := exists_permPlane_eq pq pq'
    subst hσ
    exact expect_planeSum_perm σ hs_conj hs_inv β pq
  have hA : ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * plaqSum s U) =
      6 * ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) := by
    have hpt : (fun U : Link4D (cube4 L) → G ↦ plaqCubeCellField s x U * plaqSum s U) =
        fun U ↦ ∑ pq' : Pl4, plaqCubeCellField s x U * planeSum s pq' U := by
      funext U
      rw [plaqSum_eq_sum_planeSum s U, Finset.mul_sum]
    have hsumE := ymExpect4D_sum (G := G) (N := cube4 L) hs β Finset.univ
      (fun (pq' : Pl4) (U : Link4D (cube4 L) → G) ↦
        plaqCubeCellField s x U * planeSum s pq' U)
      (fun pq' _ ↦ (continuous_plaqCubeCellField hs x).mul (continuous_planeSum hs pq'))
    calc ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * plaqSum s U)
        = ymExpect4D G s β (cube4 L)
            (fun U ↦ ∑ pq' : Pl4, plaqCubeCellField s x U * planeSum s pq' U) := by rw [hpt]
      _ = ∑ pq' : Pl4, ymExpect4D G s β (cube4 L)
            (fun U ↦ plaqCubeCellField s x U * planeSum s pq' U) := hsumE
      _ = ∑ _pq' : Pl4, ymExpect4D G s β (cube4 L)
            (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) :=
          Finset.sum_congr rfl fun pq' _ ↦ ha pq'
      _ = 6 * ymExpect4D G s β (cube4 L)
            (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) := by
          rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
          norm_num
  have hB : ymExpect4D G s β (cube4 L) (plaqSum s) =
      6 * ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) := by
    have hpt : (plaqSum s : (Link4D (cube4 L) → G) → ℝ) =
        fun U ↦ ∑ pq' : Pl4, planeSum s pq' U := by
      funext U
      exact plaqSum_eq_sum_planeSum s U
    have hsumE := ymExpect4D_sum (G := G) (N := cube4 L) hs β Finset.univ
      (fun (pq' : Pl4) (U : Link4D (cube4 L) → G) ↦ planeSum s pq' U)
      (fun pq' _ ↦ continuous_planeSum hs pq')
    calc ymExpect4D G s β (cube4 L) (plaqSum s)
        = ymExpect4D G s β (cube4 L) (fun U ↦ ∑ pq' : Pl4, planeSum s pq' U) := by rw [hpt]
      _ = ∑ pq' : Pl4, ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq' U) := hsumE
      _ = ∑ _pq' : Pl4, ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) :=
          Finset.sum_congr rfl fun pq' _ ↦ hb pq'
      _ = 6 * ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) := by
          rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
          norm_num
  linear_combination (-(1 : ℝ) / 6) * hA +
    (ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U) / 6) * hB

/-- **SR10. THE FLOOR.**  On a cubic box of side at least two, at every coupling, for every
plane: the covariance of the cube field with the sum of the plane is at least
`exp (-48 B |β|) · haarVar s / (2916 s 1)`. -/
theorem cov_cube_planeSum_ge {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hs1 : 0 < s 1) (hL : 2 ≤ L) (β : ℝ)
    (x : Site4D (cube4 L)) (pq : Pl4) :
    Real.exp (-(48 * B * |β|)) * haarVar s / (2916 * s 1) ≤
      ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) -
        ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β (cube4 L) (fun U ↦ planeSum s pq U) := by
  rw [cov_cube_planeSum hs hs_conj hs_inv β x pq]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C =
      ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * plaqSum s U) -
        ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β (cube4 L) (plaqSum s) := ⟨_, rfl⟩
  rw [← hC]
  have hcard : (Fintype.card (Site4D (cube4 L)) : ℝ) * C =
      actionVariance s β (cube4 L) / (6 * s 1) := by
    rw [hC]
    exact card_mul_cov_cube_plaqSum (N := cube4 L) hs β x
  have hVn : 0 < Fintype.card (Site4D (cube4 L)) :=
    Fintype.card_pos_iff.mpr ⟨(0 : Site4D (cube4 L))⟩
  have hV : (0 : ℝ) < (Fintype.card (Site4D (cube4 L)) : ℝ) := Nat.cast_pos.mpr hVn
  have hfloor := actionVariance_ge_volume (N := cube4 L) (fun _ ↦ hL) hs hB β
  rw [← card_site4D_real (N := cube4 L)] at hfloor
  have h6 : (0 : ℝ) < 6 * s 1 := mul_pos (by norm_num) hs1
  have hAV : (Fintype.card (Site4D (cube4 L)) : ℝ) * C * (6 * s 1) =
      actionVariance s β (cube4 L) := (eq_div_iff h6.ne').mp hcard
  rw [← hAV] at hfloor
  have hmul : (Fintype.card (Site4D (cube4 L)) : ℝ) *
      (Real.exp (-(48 * B * |β|)) * haarVar s / 81) ≤
      (Fintype.card (Site4D (cube4 L)) : ℝ) * (C * (6 * s 1)) := by
    linarith [hfloor]
  have hdiv : Real.exp (-(48 * B * |β|)) * haarVar s / 81 ≤ C * (6 * s 1) :=
    le_of_mul_le_mul_left hmul hV
  have h2916 : (0 : ℝ) < 2916 * s 1 := mul_pos (by norm_num) hs1
  rw [div_le_iff₀ h2916]
  linarith [hdiv]

end Cube

end

end Aperanton.CubeFieldStaticResponse4D

#print axioms Aperanton.CubeFieldStaticResponse4D.exists_permPlane_eq
#print axioms Aperanton.CubeFieldStaticResponse4D.sum_plaqCubeCellField
#print axioms Aperanton.CubeFieldStaticResponse4D.card_mul_cov_cube_plaqSum
#print axioms Aperanton.CubeFieldStaticResponse4D.planeSum_actConfIso_ofPerm
#print axioms Aperanton.CubeFieldStaticResponse4D.expect_cube_mul_planeSum_perm
#print axioms Aperanton.CubeFieldStaticResponse4D.cov_cube_planeSum
#print axioms Aperanton.CubeFieldStaticResponse4D.cov_cube_planeSum_ge
