/-
  Aperanton/WilsonTimeSymmetries4D.lean -- the time symmetries of the 4D Wilson expectation.

  For every compact group `G`, every continuous class function `s` with `s u⁻¹ = s u`, every
  coupling `β` and every periodic lattice `Site4D N`:
    1. `ymExpect4D` is linear, monotone and bounded by the supremum on continuous observables
       (`ymExpect4D_add`, `ymExpect4D_const_mul`, `ymExpect4D_sub`, `abs_ymExpect4D_le`,
       `ymExpect4D_const`);
    2. `ymExpect4D` is invariant under the shift of the time coordinate (axis `0`) by any integer
       (`ymExpect4D_shift0Conf`);
    3. `ymExpect4D` is invariant under the site time reflection `reflLinkConfig0`
       (`ymExpect4D_reflLinkConfig0`); the Wilson action is invariant
       (`wilsonAction4D_reflLinkConfig0`) and the product Haar measure is preserved
       (`measurePreserving_reflLinkConfig0`);
    4. on the lattices `cons4 L Ms` the spatial links of the time slice `t` (`sliceAt t`) are
       carried to those of the slice `t + j` by the shift and of the slice `-t` by the reflection
       (`sliceAt_shift0Conf`, `sliceAt_reflLinkConfig0`).
  Nothing is assumed: no hypothesis on the coupling, the group or the side.
-/
import Aperanton.ContinuumRungBridge4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.WilsonTimeSymmetries4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D

noncomputable section

/-! ## Part 1. Linearity and bounds of `ymExpect4D` on continuous observables -/

section Linear

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem integrable_boltzmann_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U) (linkHaar4D G N) :=
  integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G (N := N) hs β).mul hF)

theorem ymExpect4D_add {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F F' : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hF' : Continuous F') :
    ymExpect4D G s β N (fun U ↦ F U + F' U) = ymExpect4D G s β N F + ymExpect4D G s β N F' := by
  unfold ymExpect4D
  rw [← add_div]
  congr 1
  rw [← integral_add (integrable_boltzmann_mul G hs β N hF) (integrable_boltzmann_mul G hs β N hF')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show wilsonBoltzmann4D s β U * (F U + F' U) =
    wilsonBoltzmann4D s β U * F U + wilsonBoltzmann4D s β U * F' U
  ring

theorem ymExpect4D_const_mul (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (c : ℝ) (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ c * F U) = c * ymExpect4D G s β N F := by
  unfold ymExpect4D
  rw [← mul_div_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show wilsonBoltzmann4D s β U * (c * F U) = c * (wilsonBoltzmann4D s β U * F U)
  ring

theorem ymExpect4D_neg (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ -F U) = -ymExpect4D G s β N F := by
  have h := ymExpect4D_const_mul G s β N (-1) F
  simpa using h

theorem ymExpect4D_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F F' : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hF' : Continuous F') :
    ymExpect4D G s β N (fun U ↦ F U - F' U) = ymExpect4D G s β N F - ymExpect4D G s β N F' := by
  have h := ymExpect4D_add G hs β N hF hF'.neg
  have h2 := ymExpect4D_neg G s β N F'
  have hfun : (fun U : Link4D N → G ↦ F U - F' U) = fun U ↦ F U + (-F') U := by
    funext U
    simp [sub_eq_add_neg]
  rw [hfun, h]
  have h3 : ymExpect4D G s β N (-F') = -ymExpect4D G s β N F' := h2
  rw [h3]
  ring

theorem ymExpect4D_const {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (c : ℝ) :
    ymExpect4D G s β N (fun _ ↦ c) = c := by
  have h := ymExpect4D_const_mul G s β N c (fun _ ↦ (1 : ℝ))
  rw [ymExpect4D_one G hs β N] at h
  simpa using h

theorem ymExpect4D_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF0 : ∀ U, 0 ≤ F U) :
    0 ≤ ymExpect4D G s β N F := by
  unfold ymExpect4D
  refine div_nonneg ?_ (wilsonPartition4D_pos G hs β N).le
  exact integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (hF0 U)

theorem ymExpect4D_mono {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F F' : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hle : ∀ U, F U ≤ F' U) :
    ymExpect4D G s β N F ≤ ymExpect4D G s β N F' := by
  have h := ymExpect4D_nonneg G hs β N (F := fun U ↦ F' U - F U) (fun U ↦ sub_nonneg.mpr (hle U))
  rw [ymExpect4D_sub G hs β N hF' hF] at h
  linarith

theorem abs_ymExpect4D_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : ∀ U, |F U| ≤ B) :
    |ymExpect4D G s β N F| ≤ B := by
  have hup : ymExpect4D G s β N F ≤ B := by
    have h := ymExpect4D_mono G hs β N hF (continuous_const (y := B))
      (fun U ↦ (abs_le.mp (hB U)).2)
    rwa [ymExpect4D_const G hs β N B] at h
  have hlo : -B ≤ ymExpect4D G s β N F := by
    have h := ymExpect4D_mono G hs β N (continuous_const (y := -B)) hF
      (fun U ↦ (abs_le.mp (hB U)).1)
    rwa [ymExpect4D_const G hs β N (-B)] at h
  exact abs_le.mpr ⟨hlo, hup⟩

theorem abs_ymExpect4D_sub_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F F' : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hF' : Continuous F') {B : ℝ} (hB : ∀ U, |F U - F' U| ≤ B) :
    |ymExpect4D G s β N F - ymExpect4D G s β N F'| ≤ B := by
  rw [← ymExpect4D_sub G hs β N hF hF']
  exact abs_ymExpect4D_le G hs β N (hF.sub hF') hB

end Linear

/-! ## Part 2. The shift of the time coordinate -/

section Shift

/-- The shift of the time coordinate (axis `0`) of a site by the integer `j`. -/
def shift0Site {N : Fin 4 → ℕ} (j : ℤ) (x : Site4D N) : Site4D N :=
  Function.update x 0 (x 0 + (j : ZMod (N 0)))

lemma shift0Site_neg_shift0Site {N : Fin 4 → ℕ} (j : ℤ) (x : Site4D N) :
    shift0Site (-j) (shift0Site j x) = x := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [shift0Site, Function.update_self, Int.cast_neg]
    ring
  · simp only [shift0Site, Function.update_of_ne hμ]

/-- The shift of the time coordinate as a permutation of the sites. -/
def shift0SiteEquiv {N : Fin 4 → ℕ} (j : ℤ) : Site4D N ≃ Site4D N where
  toFun := shift0Site j
  invFun := shift0Site (-j)
  left_inv x := shift0Site_neg_shift0Site j x
  right_inv x := by
    have h := shift0Site_neg_shift0Site (-j) x
    rwa [neg_neg] at h

/-- The shift of the time coordinate as a permutation of the links. -/
def shift0LinkEquiv {N : Fin 4 → ℕ} (j : ℤ) : Link4D N ≃ Link4D N where
  toFun e := (shift0Site j e.1, e.2)
  invFun e := (shift0Site (-j) e.1, e.2)
  left_inv e := Prod.ext (shift0Site_neg_shift0Site j e.1) rfl
  right_inv e := Prod.ext ((shift0SiteEquiv j).right_inv e.1) rfl

/-- The shift of the time coordinate as a permutation of the plaquettes. -/
def shift0PlaqEquiv {N : Fin 4 → ℕ} (j : ℤ) : Plaquette4D N ≃ Plaquette4D N where
  toFun p := (shift0Site j p.1, p.2)
  invFun p := (shift0Site (-j) p.1, p.2)
  left_inv p := Prod.ext (shift0Site_neg_shift0Site j p.1) rfl
  right_inv p := Prod.ext ((shift0SiteEquiv j).right_inv p.1) rfl

/-- The configuration shifted in time: `(shift0Conf j U)(x, μ) = U(x + j e₀, μ)`. -/
def shift0Conf {N : Fin 4 → ℕ} {G : Type*} (j : ℤ) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ U (shift0Site j e.1, e.2)

lemma shiftSite4D_shift0Site {N : Fin 4 → ℕ} (j : ℤ) (x : Site4D N) (μ : Fin 4) :
    shiftSite4D (shift0Site j x) μ = shift0Site j (shiftSite4D x μ) := by
  funext ν
  by_cases hμ : μ = 0
  · subst hμ
    by_cases hν : ν = 0
    · subst hν
      simp only [shiftSite4D, shift0Site, Function.update_self]
      ring
    · simp only [shiftSite4D, shift0Site, Function.update_of_ne hν]
  · have h0μ : (0 : Fin 4) ≠ μ := fun h ↦ hμ h.symm
    by_cases hν : ν = 0
    · subst hν
      simp only [shiftSite4D, shift0Site, Function.update_self, Function.update_of_ne h0μ]
    · by_cases hνμ : ν = μ
      · subst hνμ
        simp only [shiftSite4D, shift0Site, Function.update_self, Function.update_of_ne hν]
      · simp only [shiftSite4D, shift0Site, Function.update_of_ne hν, Function.update_of_ne hνμ]

lemma plaquetteHolonomy4D_shift0Conf {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (j : ℤ) (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (shift0Conf j U) p = plaquetteHolonomy4D U (shift0PlaqEquiv j p) := by
  unfold plaquetteHolonomy4D shift0Conf shift0PlaqEquiv
  simp only [shiftSite4D_shift0Site, Equiv.coe_fn_mk]

theorem wilsonAction4D_shift0Conf {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (j : ℤ) (U : Link4D N → G) :
    wilsonAction4D s β (shift0Conf j U) = wilsonAction4D s β U := by
  unfold wilsonAction4D
  congr 1
  simp_rw [plaquetteHolonomy4D_shift0Conf]
  exact Equiv.sum_comp (shift0PlaqEquiv j) (fun p ↦ s (plaquetteHolonomy4D U p))

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The time shift of configurations as a measurable equivalence. -/
def shift0ConfEquiv (N : Fin 4 → ℕ) (j : ℤ) : (Link4D N → G) ≃ᵐ (Link4D N → G) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D N ↦ G) (shift0LinkEquiv (N := N) j).symm

lemma shift0ConfEquiv_apply (N : Fin 4 → ℕ) (j : ℤ) (U : Link4D N → G) :
    shift0ConfEquiv G N j U = shift0Conf j U := by
  funext b
  obtain ⟨a, rfl⟩ := (shift0LinkEquiv (N := N) j).symm.surjective b
  change Equiv.piCongrLeft (fun _ : Link4D N ↦ G) (shift0LinkEquiv (N := N) j).symm U
    ((shift0LinkEquiv (N := N) j).symm a) = _
  rw [Equiv.piCongrLeft_apply_apply]
  change U a = U (shift0LinkEquiv j ((shift0LinkEquiv (N := N) j).symm a))
  rw [Equiv.apply_symm_apply]

lemma measurePreserving_shift0ConfEquiv (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (j : ℤ) :
    MeasurePreserving (shift0ConfEquiv G N j) (linkHaar4D G N) (linkHaar4D G N) :=
  MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
    (shift0LinkEquiv (N := N) j).symm

/-- **TIME-TRANSLATION INVARIANCE OF THE WILSON EXPECTATION**: on every periodic lattice, at every
coupling and for every single-plaquette function, `ymExpect4D` is invariant under the shift of the
time coordinate by any integer. -/
theorem ymExpect4D_shift0Conf (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (j : ℤ) (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (shift0Conf j U)) = ymExpect4D G s β N F := by
  unfold ymExpect4D
  congr 1
  have hmp := measurePreserving_shift0ConfEquiv G N j
  rw [← hmp.integral_comp' (fun V ↦ wilsonBoltzmann4D s β V * F V)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show wilsonBoltzmann4D s β U * F (shift0Conf j U) =
    wilsonBoltzmann4D s β (shift0ConfEquiv G N j U) * F (shift0ConfEquiv G N j U)
  rw [shift0ConfEquiv_apply]
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_shift0Conf]

end Shift

/-! ## Part 3. The site time reflection -/

section Reflection

/-- The involution of the plaquettes under the site time reflection. -/
def reflPlaq0 {N : Fin 4 → ℕ} : Plaquette4D N ≃ Plaquette4D N where
  toFun := fun ⟨x, pq⟩ ↦
    if pq.1.1 = 0 then (Function.update x 0 (-x 0 - 1), pq)
    else (reflSite0 x, pq)
  invFun := fun ⟨x, pq⟩ ↦
    if pq.1.1 = 0 then (Function.update x 0 (-x 0 - 1), pq)
    else (reflSite0 x, pq)
  left_inv := fun ⟨x, pq⟩ ↦ by
    by_cases ha : pq.1.1 = 0
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, and_true]
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp only [Function.update_self]; ring
      · simp [hν]
    · simp [ha, reflSite0_involutive]
  right_inv := fun ⟨x, pq⟩ ↦ by
    by_cases ha : pq.1.1 = 0
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, and_true]
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp only [Function.update_self]; ring
      · simp [hν]
    · simp [ha, reflSite0_involutive]

lemma reflPlaq0_apply {N : Fin 4 → ℕ} (x : Site4D N)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    reflPlaq0 (x, pq) =
      if pq.1.1 = 0 then (Function.update x 0 (-x 0 - 1), pq)
      else (reflSite0 x, pq) := rfl

/-- **THE WILSON ACTION IS INVARIANT UNDER THE SITE TIME REFLECTION**, on every periodic lattice. -/
theorem wilsonAction4D_reflLinkConfig0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (U : Link4D N → G) :
    wilsonAction4D s β (reflLinkConfig0 U) = wilsonAction4D s β U := by
  unfold wilsonAction4D
  congr 1
  rw [← Equiv.sum_comp reflPlaq0
    (fun p ↦ s (plaquetteHolonomy4D (reflLinkConfig0 U) p))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    set x : Site4D N := Function.update y 0 (-y 0 - 1)
    have hperm : reflPlaq0 (y, ⟨(0, b), hab⟩) = (x, ⟨(0, b), hab⟩) := by
      simp only [reflPlaq0_apply, ↓reduceIte]; rfl
    rw [hperm]
    have hyx : Function.update x 0 (-x 0 - 1) = y := by
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp only [x, Function.update_self]; ring
      · simp [x, hν]
    have hs1 : reflSite0 (shiftSite4D x 0) = y := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [reflSite0, shiftSite4D, x, Function.update_self]
        ring
      · simp [reflSite0, shiftSite4D, x, hν]
    have hs2 : Function.update (shiftSite4D x b) 0 (-(shiftSite4D x b 0) - 1) = shiftSite4D y b := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [shiftSite4D, Function.update_of_ne hb0.symm, Function.update_self, x]
        ring
      · by_cases hνb : ν = b
        · subst hνb
          simp [shiftSite4D, hb0, x]
        · simp [shiftSite4D, hν, hνb, x]
    have hs3 : reflSite0 x = shiftSite4D y 0 := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [reflSite0, shiftSite4D, x, Function.update_self]
        ring
      · simp [reflSite0, shiftSite4D, x, hν]
    have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (x, ⟨(0, b), hab⟩) =
        (U (y, 0))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(0, b), hab⟩))⁻¹ * (U (y, 0))⁻¹⁻¹ := by
      unfold plaquetteHolonomy4D reflLinkConfig0
      simp only [reflLinkPerm0_apply, hb0, ↓reduceIte, hyx, hs1, hs2, hs3]
      group
    rw [hhol, hs_conj (U (y, 0))⁻¹, hs_inv]
  · have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
    set x : Site4D N := reflSite0 y
    have hperm : reflPlaq0 (y, ⟨(a, b), hab⟩) = (x, ⟨(a, b), hab⟩) := by
      simp only [reflPlaq0_apply, ha, ↓reduceIte]; rfl
    rw [hperm]
    have hsa : reflSite0 (shiftSite4D x a) = shiftSite4D y a := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp [reflSite0, shiftSite4D, Ne.symm ha, x]
      · by_cases hνa : ν = a
        · subst hνa; simp [reflSite0, shiftSite4D, hν, x]
        · simp [reflSite0, shiftSite4D, hν, hνa, x]
    have hsb : reflSite0 (shiftSite4D x b) = shiftSite4D y b := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp [reflSite0, shiftSite4D, hb0.symm, x]
      · by_cases hνb : ν = b
        · subst hνb; simp [reflSite0, shiftSite4D, hν, x]
        · simp [reflSite0, shiftSite4D, hν, hνb, x]
    have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (x, ⟨(a, b), hab⟩) =
        plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩) := by
      unfold plaquetteHolonomy4D reflLinkConfig0
      simp only [reflLinkPerm0_apply, ha, hb0, ↓reduceIte, hsa, hsb, x, reflSite0_involutive]
    rw [hhol]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_reflLinkConfig0 {N : Fin 4 → ℕ} :
    Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases hμ : e.2 = 0
  · have hfn : (fun U : Link4D N → G ↦ reflLinkConfig0 U e) =
        fun U ↦ (U (reflLinkPerm0 e))⁻¹ := by
      ext U; simp only [reflLinkConfig0, hμ, ↓reduceIte]
    rw [hfn]
    exact (continuous_apply (reflLinkPerm0 e)).inv
  · have hfn : (fun U : Link4D N → G ↦ reflLinkConfig0 U e) =
        fun U ↦ U (reflLinkPerm0 e) := by
      ext U; simp only [reflLinkConfig0, hμ, ↓reduceIte]
    rw [hfn]
    exact continuous_apply (reflLinkPerm0 e)

/-- The site time reflection of configurations as a measurable equivalence. -/
def reflConfEquiv (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : (Link4D N → G) ≃ᵐ (Link4D N → G) where
  toFun := reflLinkConfig0
  invFun := reflLinkConfig0
  left_inv U := reflLinkConfig0_involutive U
  right_inv U := reflLinkConfig0_involutive U
  measurable_toFun := (continuous_reflLinkConfig0 G).measurable
  measurable_invFun := (continuous_reflLinkConfig0 G).measurable

lemma reflConfEquiv_apply (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    reflConfEquiv G N U = reflLinkConfig0 U := rfl

omit [T2Space G] in
/-- **THE PRODUCT HAAR MEASURE IS INVARIANT UNDER THE SITE TIME REFLECTION.** -/
theorem measurePreserving_reflLinkConfig0 (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    MeasurePreserving (reflConfEquiv G N) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    (continuous_reflLinkConfig0 G).measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  change Measure.map reflLinkConfig0 (Measure.pi fun _ : Link4D N ↦ probHaar G) (Set.univ.pi s) = _
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦
        if e.2 = 0 then Inv.inv ⁻¹' (s (reflLinkPerm0 e)) else s (reflLinkPerm0 e)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h e
      have he := h (reflLinkPerm0 e)
      unfold reflLinkConfig0 at he
      rw [reflLinkPerm0_invol, reflLinkPerm0_snd] at he
      by_cases hμ : e.2 = 0
      · simp only [hμ, ↓reduceIte] at he ⊢
        exact he
      · simp only [hμ, ↓reduceIte] at he ⊢
        exact he
    · intro h e
      have he := h (reflLinkPerm0 e)
      rw [reflLinkPerm0_invol, reflLinkPerm0_snd] at he
      unfold reflLinkConfig0
      by_cases hμ : e.2 = 0
      · simp only [hμ, ↓reduceIte] at he ⊢
        exact he
      · simp only [hμ, ↓reduceIte] at he ⊢
        exact he
  rw [hpre, Measure.pi_pi]
  rw [← Equiv.prod_comp (reflLinkPerm0 (N := N)) (fun e ↦ probHaar G (s e))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases hμ : e.2 = 0
  · simp only [hμ, ↓reduceIte]
    have hinv : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
      ⟨continuous_inv.measurable, probHaar_inv G⟩
    exact hinv.measure_preimage (hs (reflLinkPerm0 e)).nullMeasurableSet
  · simp only [hμ, ↓reduceIte]

omit [T2Space G] in
/-- **REFLECTION INVARIANCE OF THE WILSON EXPECTATION**: on every periodic lattice, at every
coupling, for every class function `s` with `s u⁻¹ = s u`, `ymExpect4D` is invariant under the
site time reflection. -/
theorem ymExpect4D_reflLinkConfig0 {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U)) = ymExpect4D G s β N F := by
  unfold ymExpect4D
  congr 1
  have hmp := measurePreserving_reflLinkConfig0 G N
  rw [← hmp.integral_comp' (fun V ↦ wilsonBoltzmann4D s β V * F V)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show wilsonBoltzmann4D s β U * F (reflLinkConfig0 U) =
    wilsonBoltzmann4D s β (reflLinkConfig0 U) * F (reflLinkConfig0 U)
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_reflLinkConfig0 s hs_conj hs_inv]

end Reflection

/-! ## Part 4. Time slices on the lattices `cons4 L Ms` -/

section Slices

/-- The spatial links of the time slice `t` of a configuration on `cons4 L Ms`. -/
def sliceAt {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) : Link3D Ms → G :=
  fun e ↦ U (consSite4D t e.1, Fin.succ e.2)

lemma continuous_sliceAt {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [TopologicalSpace G] (t : ZMod L) :
    Continuous (sliceAt t : (Link4D (cons4 L Ms) → G) → (Link3D Ms → G)) :=
  continuous_pi fun e ↦ continuous_apply (consSite4D t e.1, Fin.succ e.2)

lemma shift0Site_consSite4D {L : ℕ} {Ms : Fin 3 → ℕ} (j : ℤ) (t : ZMod L) (x : Site3D Ms) :
    shift0Site j (consSite4D t x) = consSite4D (t + (j : ZMod L)) x := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · simp only [shift0Site, Function.update_self]
    rfl
  · have h : shift0Site j (consSite4D t x) (Fin.succ a) = consSite4D t x (Fin.succ a) := by
      unfold shift0Site
      exact Function.update_of_ne (Fin.succ_ne_zero a) _ _
    rw [h]
    rfl

lemma sliceAt_shift0Conf {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} (j : ℤ) (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    sliceAt t (shift0Conf j U) = sliceAt (t + (j : ZMod L)) U := by
  funext e
  simp only [sliceAt, shift0Conf, shift0Site_consSite4D]

lemma reflSite0_consSite4D {L : ℕ} {Ms : Fin 3 → ℕ} (t : ZMod L) (x : Site3D Ms) :
    reflSite0 (consSite4D t x) = consSite4D (-t) x := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · simp only [reflSite0, Function.update_self]
    rfl
  · have h : reflSite0 (consSite4D t x) (Fin.succ a) = consSite4D t x (Fin.succ a) := by
      unfold reflSite0
      exact Function.update_of_ne (Fin.succ_ne_zero a) _ _
    rw [h]
    rfl

lemma sliceAt_reflLinkConfig0 {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G] (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    sliceAt t (reflLinkConfig0 U) = sliceAt (-t) U := by
  funext e
  have hne : (Fin.succ e.2 : Fin 4) ≠ 0 := Fin.succ_ne_zero e.2
  simp only [sliceAt, reflLinkConfig0, reflLinkPerm0_apply, hne, ↓reduceIte, reflSite0_consSite4D]

end Slices

end

end Aperanton.WilsonTimeSymmetries4D

#print axioms Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le
#print axioms Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_sub_le
#print axioms Aperanton.WilsonTimeSymmetries4D.ymExpect4D_shift0Conf
#print axioms Aperanton.WilsonTimeSymmetries4D.wilsonAction4D_reflLinkConfig0
#print axioms Aperanton.WilsonTimeSymmetries4D.measurePreserving_reflLinkConfig0
#print axioms Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0
#print axioms Aperanton.WilsonTimeSymmetries4D.sliceAt_shift0Conf
#print axioms Aperanton.WilsonTimeSymmetries4D.sliceAt_reflLinkConfig0
