/-
  EvenBoxPlaquetteChessboard4D: the chessboard estimate for one plaquette, the exponential
  moment, the large-field bound and the rate of SU(2), on every box of four even sides (the
  slope page's section 116; the operator's roadmap of 2026-11-20 02:3x, Step B, second item,
  the plaquette half; seat iii-5e, 2026-11-20).

  `PlaquetteChessboard4D` and `PlaquetteLargeFieldRate4D` state their rows on dyadic boxes
  (`N μ = 2 ^ k μ`).  Here the class is `N μ = 2 * n μ` at the four axes (the sides are not
  zero, so `n μ ≥ 1`): the full box of the swap defect at every side, the cubes
  `2 * (2 ^ k * nb)` of the schedule of `unboundedCold_cube_meshContraction_witness`, the cubes
  `2 * 13 ^ m * M`.  The two dyadic modules are imported and not edited; only what names the box
  is written again.  The four steps use `ymExpect4D_even_slab_axis0` and
  `ymExpect4D_even_odd_slice_axis0` of `EvenSideChessboard4D`.

  * EB1 `evenOrbitProd`, `evenOrbit_sum_le`: the orbit of the plaquette of the plane `(0, 1)` at
    the site `(0, 0, 1, 1)` and its distinct plaquettes.
  * EB2 `ymExpect4D_chessboard_plaquette_even`: `E[h (s (U_p₀))] ^ (2 n₀ * (2 n₁) * n₂ * n₃)
    ≤ E[evenOrbitProd h s n]`.
  * EB3 `ymExpect4D_exp_plaquette_deficit_le_evenBox`: the exponential moment of the deficit at
    every plaquette, through `ymExpect4D_exp_plaquette_deficit_le_even` (the base plaquette) and
    `ymExpect4D_plaquette_le_of_evenBase` (from the base plaquettes to every plaquette).
  * EB4 `plaquette_largeField_bound_evenBox`: the large-field bound at every plaquette, with a
    constant free of the box, of the plaquette and of the coupling.
  * EB5 `su2_exp_plaquette_deficit_le_evenBox`, `su2_plaquette_largeField_evenBox`: the rate
    `su2RateConst * β ^ 24` of SU(2), through `su2_rate_of_ballMoment`, a step free of the box.

  WHAT IT IS NOT.  The half box `(L, 2L, 2L, 2L)` at odd `L` and every box with an odd side are
  not reached.  No rate for a group other than SU(2).  EB1 to EB4 hold for every compact group,
  the circle among them, and EB5 is the circle's with another exponent: nothing here is a step
  to `(UNB)`.  `(UNB)` is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.PlaquetteLargeFieldRate4D
import Aperanton.EvenSideChessboard4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenSideChessboard4D

namespace Aperanton.EvenBoxPlaquetteChessboard4D

noncomputable section

/-! ## 0. The class of boxes -/

/-- A half side of a box with nonzero even sides is positive. -/
theorem half_side_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : Fin 4 → ℕ}
    (hN : ∀ μ, N μ = 2 * n μ) (μ : Fin 4) : 0 < n μ := by
  have h := NeZero.ne (N μ)
  have h2 := hN μ
  omega

/-- The full box of the swap defect has four even sides, at every `L`. -/
theorem boxFull4D_even_sides (L : ℕ) :
    ∀ μ : Fin 4, boxFull4D L μ = 2 * (fun _ : Fin 4 ↦ L) μ := by
  intro μ
  fin_cases μ <;> rfl

/-- A cube of an even side has four even sides. -/
theorem cube4_even_sides (m : ℕ) :
    ∀ μ : Fin 4, Aperanton.Peristrophe.cube4 (2 * m) μ = 2 * (fun _ : Fin 4 ↦ m) μ :=
  fun _ ↦ rfl

/-! ## 1. EB1: the orbit -/

section Algebra

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The product of `h` of the plaquette function over the orbit of the plaquette of the plane
`(0, 1)` at the site `(0, 0, 1, 1)` under the site reflections of a box with the half sides `n`:
every time, every first coordinate, the odd second and third coordinates. -/
def evenOrbitProd [∀ μ, NeZero (N μ)] (h : ℝ → ℝ) (s : G → ℝ) (n : Fin 4 → ℕ)
    (U : Link4D N → G) : ℝ :=
  ∏ j₃ ∈ Finset.range (n 3), ∏ j₂ ∈ Finset.range (n 2),
    ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
      h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
        ((2 * j₃ + 1 : ℕ) : ZMod (N 3))))

/-- The sum over the same orbit of `θ` times the deficit `s 1 - s (U_p)`. -/
def evenOrbitDeficit [∀ μ, NeZero (N μ)] (θ : ℝ) (s : G → ℝ) (n : Fin 4 → ℕ)
    (U : Link4D N → G) : ℝ :=
  ∑ j₃ ∈ Finset.range (n 3), ∑ j₂ ∈ Finset.range (n 2),
    ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
      θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
        ((2 * j₃ + 1 : ℕ) : ZMod (N 3))))

/-- The orbit product of the exponential of the deficit is the exponential of the orbit's
deficit sum. -/
theorem evenOrbitProd_exp_eq [∀ μ, NeZero (N μ)] (θ : ℝ) (s : G → ℝ) (n : Fin 4 → ℕ)
    (U : Link4D N → G) :
    evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U =
      Real.exp (evenOrbitDeficit θ s n U) := by
  unfold evenOrbitProd evenOrbitDeficit
  simp only [Real.exp_sum]

/-- With the half sides `2 ^ (k μ - 1)` the orbit product is the one of
`PlaquetteChessboard4D`, by definition. -/
theorem evenOrbitProd_dyadic [∀ μ, NeZero (N μ)] (h : ℝ → ℝ) (s : G → ℝ) (k : Fin 4 → ℕ)
    (U : Link4D N → G) :
    evenOrbitProd h s (fun μ ↦ 2 ^ (k μ - 1)) U = orbitProd h s k U := rfl

end Algebra

section Orbit

variable {N : Fin 4 → ℕ}

/-- The plaquettes of the orbit are distinct. -/
theorem orbitPlaq_injOn_even [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) :
    Set.InjOn (orbitPlaq N)
      (↑(Finset.range (n 3) ×ˢ (Finset.range (n 2) ×ˢ
        ((Finset.univ : Finset (ZMod (N 1))) ×ˢ (Finset.univ : Finset (ZMod (N 0)))))) :
          Set (ℕ × ℕ × ZMod (N 1) × ZMod (N 0))) := by
  have hN2 : N 2 = 2 * n 2 := hN 2
  have hN3 : N 3 = 2 * n 3 := hN 3
  intro x hx y hy hxy
  have hxS := Finset.mem_coe.mp hx
  have hyS := Finset.mem_coe.mp hy
  have hx3 : x.1 < n 3 := Finset.mem_range.mp (Finset.mem_product.mp hxS).1
  have hx2 : x.2.1 < n 2 :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hxS).2).1
  have hy3 : y.1 < n 3 := Finset.mem_range.mp (Finset.mem_product.mp hyS).1
  have hy2 : y.2.1 < n 2 :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hyS).2).1
  have hsite : mkSite4D (N := N) x.2.2.2 x.2.2.1 ((2 * x.2.1 + 1 : ℕ) : ZMod (N 2))
        ((2 * x.1 + 1 : ℕ) : ZMod (N 3)) =
      mkSite4D (N := N) y.2.2.2 y.2.2.1 ((2 * y.2.1 + 1 : ℕ) : ZMod (N 2))
        ((2 * y.1 + 1 : ℕ) : ZMod (N 3)) :=
    congrArg (fun p : Plaquette4D N ↦ p.1) hxy
  have h0 : x.2.2.2 = y.2.2.2 := congrFun hsite 0
  have h1 : x.2.2.1 = y.2.2.1 := congrFun hsite 1
  have h2 : ((2 * x.2.1 + 1 : ℕ) : ZMod (N 2)) = ((2 * y.2.1 + 1 : ℕ) : ZMod (N 2)) :=
    congrFun hsite 2
  have h3 : ((2 * x.1 + 1 : ℕ) : ZMod (N 3)) = ((2 * y.1 + 1 : ℕ) : ZMod (N 3)) :=
    congrFun hsite 3
  have hx2' : 2 * x.2.1 + 1 < N 2 := by omega
  have hy2' : 2 * y.2.1 + 1 < N 2 := by omega
  have hx3' : 2 * x.1 + 1 < N 3 := by omega
  have hy3' : 2 * y.1 + 1 < N 3 := by omega
  have h2v := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt hx2', ZMod.val_natCast_of_lt hy2'] at h2v
  have h3v := congrArg ZMod.val h3
  rw [ZMod.val_natCast_of_lt hx3', ZMod.val_natCast_of_lt hy3'] at h3v
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext h1 h0))

/-- **EB1.**  The sum of a nonnegative function of the plaquettes over the orbit is at most its
sum over all the plaquettes. -/
theorem evenOrbit_sum_le [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    (f : Plaquette4D N → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ j₃ ∈ Finset.range (n 3), ∑ j₂ ∈ Finset.range (n 2),
        ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
          f (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
            ((2 * j₃ + 1 : ℕ) : ZMod (N 3)), ⟨(0, 1), lt01⟩) ≤
      ∑ p : Plaquette4D N, f p := by
  classical
  have hflat := sum_nested_eq_sum_product (α := ZMod (N 1)) (γ := ZMod (N 0))
    (n 3) (n 2)
    (fun j₃ j₂ t₁ t₀ ↦ f (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
      ((2 * j₃ + 1 : ℕ) : ZMod (N 3)), ⟨(0, 1), lt01⟩))
  have himg := Finset.sum_image (f := f) (orbitPlaq_injOn_even n hN)
  have huniv : ∑ p ∈ (Finset.range (n 3) ×ˢ (Finset.range (n 2) ×ˢ
      ((Finset.univ : Finset (ZMod (N 1))) ×ˢ (Finset.univ : Finset (ZMod (N 0)))))).image
        (orbitPlaq N), f p ≤ ∑ p : Plaquette4D N, f p :=
    Finset.sum_le_univ_sum_of_nonneg hf
  exact (hflat.trans himg.symm).le.trans huniv

end Orbit

section OrbitDeficit

variable {G : Type*} [Group G]

/-- The orbit's deficit sum is at most `β` times the deficit of the whole action. -/
theorem evenOrbitDeficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hmax : ∀ g, s g ≤ s 1)
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (U : Link4D N → G) :
    evenOrbitDeficit θ s n U ≤
      β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ)) - β * plaqSum s U := by
  have hβ : 0 ≤ β := hθ0.trans hθβ
  have horb := evenOrbit_sum_le n hN
    (fun p : Plaquette4D N ↦ β * (s 1 - s (plaquetteHolonomy4D U p)))
    (fun p ↦ mul_nonneg hβ (sub_nonneg.mpr (hmax _)))
  have h1 : ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)) =
      s 1 * (Fintype.card (Plaquette4D N) : ℝ) -
        ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hall : ∑ p : Plaquette4D N, β * (s 1 - s (plaquetteHolonomy4D U p)) =
      β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ)) -
        β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) := by
    rw [← Finset.mul_sum, h1, mul_sub]
  refine le_trans ?_ (horb.trans (le_of_eq hall))
  unfold evenOrbitDeficit
  exact Finset.sum_le_sum fun j₃ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
    Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₀ _ ↦
      mul_le_mul_of_nonneg_right hθβ (sub_nonneg.mpr (hmax _))

end OrbitDeficit

/-! ## 2. Continuity -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Fin 4 → ℕ}

/-- The orbit product of a continuous `h` of a continuous plaquette function is continuous. -/
theorem continuous_evenOrbitProd [∀ μ, NeZero (N μ)] {h : ℝ → ℝ} (hh : Continuous h)
    {s : G → ℝ} (hs : Continuous s) (n : Fin 4 → ℕ) :
    Continuous (fun U : Link4D N → G ↦ evenOrbitProd h s n U) := by
  unfold evenOrbitProd
  exact continuous_finsetProd _ fun j₃ _ ↦ continuous_finsetProd _ fun j₂ _ ↦
    continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun t₀ _ ↦
      hh.comp (continuous_plaqVal hs 0 1 lt01 _)

end Continuity

/-! ## 3. From the base plaquettes to every plaquette -/

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **EB3, second step (the slot of the first forgery).**  For a plaquette function invariant
under inverse: a bound `K` of `E[f (s (U_p))]` at the base plaquette (the plane `(0, 1)` at the
site `(0, 0, 1, 1)`) of EVERY box of four even sides at the coupling `β` holds at every plaquette
of every box of four even sides at the coupling `β`. -/
theorem ymExpect4D_plaquette_le_of_evenBase {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (f : ℝ → ℝ) {K : ℝ}
    (hbase : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)] (n' : Fin 4 → ℕ),
      (∀ μ, N' μ = 2 * n' μ) →
      ymExpect4D G s β N' (fun U ↦ f (plaqVal s 0 1 lt01 U (mkSite4D (N := N') 0 0 1 1))) ≤ K)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    (p : Plaquette4D N) :
    ymExpect4D G s β N (fun U ↦ f (s (plaquetteHolonomy4D U p))) ≤ K := by
  obtain ⟨y, ⟨⟨a, b⟩, hab⟩⟩ := p
  obtain ⟨σ, ha, hb⟩ := exists_perm_plane a b hab
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have h1 : ymExpect4D G s β N (fun U ↦ f (s (plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩)))) =
      ymExpect4D G s β (N ∘ σ) (fun U ↦ f (plaqVal s 0 1 lt01 U (permSitePull σ y))) := by
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    have hpt : ∀ U : Link4D (N ∘ σ) → G,
        s (plaquetteHolonomy4D (permLinkConfig G σ U) (y, ⟨(a, b), hab⟩)) =
          plaqVal s 0 1 lt01 U (permSitePull σ y) :=
      fun U ↦ plaqVal_perm_rev hs_inv σ U y hab lt01 ha hb
    simp only [hpt]
  have h2 := ymExpect4D_plaqVal_site_indep (N := N ∘ σ) s β f 0 1 lt01 (permSitePull σ y)
    (mkSite4D (N := N ∘ σ) 0 0 1 1)
  rw [h1, h2]
  exact hbase (N ∘ σ) (n ∘ σ) (fun μ ↦ hN (σ μ))

end Transport

/-! ## 4. The four steps -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Step 0: the slabs along the axis `0` (the plaquette has a time side). -/
theorem even_step0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ^ (2 * n 0) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ t₀ : ZMod (N 0), h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ 0 1 1))) := by
  let g0 : (Link4D N → G) → ZMod (N 0) → ℝ :=
    fun U t₀ ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ 0 1 1))
  have hN0 : N 0 = 2 * n 0 := hN 0
  have hn0 : 0 < n 0 := half_side_pos hN 0
  exact ymExpect4D_even_slab_axis0 (N := N) (n := n 0) hN0 hn0
    hs hs_conj hs_inv β g0
    (fun t₀ ↦ hh.comp (continuous_plaqVal hs 0 1 lt01 _))
    (fun U t₀ ↦ hh0 _)
    (fun t ht U V hUV ↦ by
      unfold g0
      have hv : ((mkSite4D (N := N) (t : ZMod (N 0)) 0 1 1) 0).val < n 0 := by
        change ((t : ZMod (N 0))).val < n 0
        rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
      rw [plaqVal_supp_time hN0 s 1 lt01 hv hUV])
    (fun U t₀ ↦ by
      unfold g0
      rw [plaqVal_refl_time hs_conj hs_inv]
      have h0 : mkSite4D (N := N) t₀ 0 1 1 0 = t₀ := rfl
      have hu : Function.update (mkSite4D (N := N) t₀ 0 1 1) 0 (-t₀ - 1) =
          mkSite4D (N := N) (-t₀ - 1) 0 1 1 := by
        ext ν; fin_cases ν <;> simp [mkSite4D]
      rw [h0, hu])
    (fun U j t₀ ↦ by
      unfold g0
      rw [plaqVal_shift0]
      have hu : shift0Site j (mkSite4D (N := N) t₀ 0 1 1) =
          mkSite4D (N := N) (t₀ + (j : ZMod (N 0))) 0 1 1 := by
        ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
      rw [hu])

/-- Step 1: the slabs along the axis `1`, through the exchange of the axes `0` and `1`. -/
theorem even_step1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ 0 1 1)))) ^ (2 * n 1) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ 1 1))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_perm_axes G hs_inv β N σ]
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ 1 1) =
        plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1) := by
    intro U t₀ t₁
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt01 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ 1 1) =
        mkSite4D (N := N ∘ σ) t₁ t₀ 1 1 := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  simp_rw [hpull]
  let g1 : (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun U t₁ ↦ ∏ t₀ : ZMod ((N ∘ σ) 1),
      h (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1))
  have hN1_even : (N ∘ σ) 0 = 2 * n 1 := by
    change N 1 = _; exact hN 1
  have hn1 : 0 < n 1 := half_side_pos hN 1
  exact ymExpect4D_even_slab_axis0 (N := N ∘ σ) (n := n 1) hN1_even hn1
    hs hs_conj hs_inv β g1
    (fun t₁ ↦ continuous_finsetProd _ fun t₀ _ ↦ hh.comp (continuous_plaqVal hs 0 1 lt01 _))
    (fun U t₁ ↦ Finset.prod_nonneg fun t₀ _ ↦ hh0 _)
    (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₀ 1 1) 0).val < n 1 := by
        change ((t : ZMod ((N ∘ σ) 0))).val < n 1
        rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
      rw [plaqVal_supp_time hN1_even s 1 lt01 hv hUV])
    (fun U t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_refl_time hs_conj hs_inv]
      have h0 : mkSite4D (N := N ∘ σ) t₁ t₀ 1 1 0 = t₁ := rfl
      have hu : Function.update (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1) 0 (-t₁ - 1) =
          mkSite4D (N := N ∘ σ) (-t₁ - 1) t₀ 1 1 := by
        ext ν; fin_cases ν <;> simp [mkSite4D]
      rw [h0, hu])
    (fun U j t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_shift0]
      have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1) =
          mkSite4D (N := N ∘ σ) (t₁ + (j : ZMod ((N ∘ σ) 0))) t₀ 1 1 := by
        ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
      rw [hu])

/-- Step 2: the odd slices along the axis `2`, through the exchange of the axes `0` and `2`. -/
theorem even_step2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ 1 1)))) ^ (n 2) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ j₂ ∈ Finset.range (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U
            (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2)) 1))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_perm_axes G hs_inv β N σ]
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ t₂ 1) =
        plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) := by
    intro U t₀ t₁ t₂
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt12 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ 1) =
        mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1 := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  simp_rw [hpull]
  let g2 : (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun U t₂ ↦ ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 2),
      h (plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1))
  have hN2_even : (N ∘ σ) 0 = 2 * n 2 := by
    change N 2 = _; exact hN 2
  have hn2 : 0 < n 2 := half_side_pos hN 2
  exact ymExpect4D_even_odd_slice_axis0 (N := N ∘ σ) (n := n 2) hN2_even hn2
    hs hs_conj hs_inv β g2
    (fun t₂ ↦ continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun t₀ _ ↦
      hh.comp (continuous_plaqVal hs 1 2 lt12 _))
    (fun U t₂ ↦ Finset.prod_nonneg fun t₁ _ ↦ Finset.prod_nonneg fun t₀ _ ↦ hh0 _)
    (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁ t₀ 1) 0).val ≤ n 2 := by
        change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 2
        have hlt : t < (N ∘ σ) 0 := by omega
        rw [ZMod.val_natCast_of_lt hlt]; exact ht
      rw [plaqVal_supp_space s 1 2 lt12 (by decide) hv hUV])
    (fun U t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_refl_space hs_conj hs_inv 1 2 lt12 (by decide)]
      have h0 : mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1 0 = t₂ := rfl
      have hu : Function.update (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) 0 (-t₂) =
          mkSite4D (N := N ∘ σ) (-t₂) t₁ t₀ 1 := by
        ext ν; fin_cases ν <;> simp [mkSite4D]
      rw [h0, hu])
    (fun U j t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_shift0]
      have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) =
          mkSite4D (N := N ∘ σ) (t₂ + (j : ZMod ((N ∘ σ) 0))) t₁ t₀ 1 := by
        ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
      rw [hu])

/-- Step 3: the odd slices along the axis `3`, through the exchange of the axes `0` and `3`. -/
theorem even_step3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ ∏ j₂ ∈ Finset.range (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U
            (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2)) 1)))) ^ (n 3) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ j₃ ∈ Finset.range (n 3), ∏ j₂ ∈ Finset.range (n 2),
          ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
            h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
              ((2 * j₃ + 1 : ℕ) : ZMod (N 3))))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_perm_axes G hs_inv β N σ]
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)) (t₃ : ZMod (N 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        plaqVal s 1 3 lt13 U (mkSite4D (N := N ∘ σ) t₃ t₁ t₂ t₀) := by
    intro U t₀ t₁ t₂ t₃
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt13 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        mkSite4D (N := N ∘ σ) t₃ t₁ t₂ t₀ := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  simp_rw [hpull]
  let g3 : (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun U t₃ ↦ ∏ j₂ ∈ Finset.range (n 2), ∏ t₁ : ZMod ((N ∘ σ) 1),
      ∏ t₀ : ZMod ((N ∘ σ) 3),
        h (plaqVal s 1 3 lt13 U (mkSite4D (N := N ∘ σ) t₃ t₁
          ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀))
  have hN3_even : (N ∘ σ) 0 = 2 * n 3 := by
    change N 3 = _; exact hN 3
  have hn3 : 0 < n 3 := half_side_pos hN 3
  exact ymExpect4D_even_odd_slice_axis0 (N := N ∘ σ) (n := n 3) hN3_even hn3
    hs hs_conj hs_inv β g3
    (fun t₃ ↦ continuous_finsetProd _ fun j₂ _ ↦ continuous_finsetProd _ fun t₁ _ ↦
      continuous_finsetProd _ fun t₀ _ ↦ hh.comp (continuous_plaqVal hs 1 3 lt13 _))
    (fun U t₃ ↦ Finset.prod_nonneg fun j₂ _ ↦ Finset.prod_nonneg fun t₁ _ ↦
      Finset.prod_nonneg fun t₀ _ ↦ hh0 _)
    (fun t ht U V hUV ↦ Finset.prod_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0).val ≤ n 3 := by
          change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 3
          have hlt : t < (N ∘ σ) 0 := by omega
          rw [ZMod.val_natCast_of_lt hlt]; exact ht
        rw [plaqVal_supp_space s 1 3 lt13 (by decide) hv hUV])
    (fun U t₃ ↦ Finset.prod_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_refl_space hs_conj hs_inv 1 3 lt13 (by decide)]
        have h0 : mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ 0 = t₃ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0 (-t₃) =
            mkSite4D (N := N ∘ σ) (-t₃) t₁ ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
    (fun U j t₃ ↦ Finset.prod_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) =
            mkSite4D (N := N ∘ σ) (t₃ + (j : ZMod ((N ∘ σ) 0))) t₁
              ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])

/-! ## 5. EB2: the chessboard estimate for one plaquette -/

/-- **EB2, THE CHESSBOARD ESTIMATE FOR ONE PLAQUETTE ON A BOX OF FOUR EVEN SIDES.**  On a box
with `N μ = 2 * n μ`, for a continuous plaquette function invariant under conjugation and under
inverse and a continuous `h ≥ 0`: the expectation of `h` of the plaquette of the plane `(0, 1)`
at the site `(0, 0, 1, 1)`, to the power `2 * n 0 * (2 * n 1) * n 2 * n 3` (a quarter of the
number of sites), is at most the expectation of the product of `h` over the plaquette's orbit. -/
theorem ymExpect4D_chessboard_plaquette_even {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N (fun U ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) ≤
      ymExpect4D G s β N (fun U ↦ evenOrbitProd h s n U) := by
  have h0 := even_step0 n hN hs hs_conj hs_inv β hh hh0
  have h1 := even_step1 n hN hs hs_conj hs_inv β hh hh0
  have h2 := even_step2 n hN hs hs_conj hs_inv β hh hh0
  have h3 := even_step3 n hN hs hs_conj hs_inv β hh hh0
  have hE0 : 0 ≤ ymExpect4D G s β N
      (fun U ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1))) :=
    ymExpect4D_nonneg G hs β N fun U ↦ hh0 _
  have a1 := (pow_le_pow_left₀ (pow_nonneg hE0 _) h0 (2 * n 1)).trans h1
  have a2 := (pow_le_pow_left₀ (pow_nonneg (pow_nonneg hE0 _) _) a1 (n 2)).trans h2
  have a3 := (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (pow_nonneg hE0 _) _) _) a2
    (n 3)).trans h3
  rw [pow_mul, pow_mul, pow_mul]
  exact a3

/-! ## 6. EB3: the exponential moment of the deficit -/

/-- The expectation of the orbit product of `exp (θ (s 1 - s (U_p)))`, times the partition
function, is at most the Boltzmann weight of `s 1` on every plaquette (`0 ≤ θ ≤ β`). -/
theorem ymExpect4D_evenOrbitProd_exp_mul_partition_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N (fun U ↦ evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U) *
        wilsonPartition4D G s β N ≤
      Real.exp (β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ))) := by
  have hZ := wilsonPartition4D_pos G hs β N
  have hFcont : Continuous (fun U : Link4D N → G ↦
      evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U) :=
    continuous_evenOrbitProd
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      hs n
  have hpt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U ≤
        Real.exp (β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ))) := by
    intro U
    have key := evenOrbitDeficit_le n hN hmax hθ0 hθβ U
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, evenOrbitProd_exp_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint := integral_mono (integrable_boltzmann_mul G hs β N hFcont) (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul] at hint
  unfold ymExpect4D
  rw [div_mul_cancel₀ _ hZ.ne']
  exact hint

/-- **EB3, first step: the base plaquette.**  On a box of four even sides, with `s ≤ s 1` and a
floor `m` of the plaquette on an open `W ∋ 1`: for `0 ≤ θ ≤ β` the expectation of
`exp (θ (s 1 - s (U_p)))` at the plaquette of the plane `(0, 1)` at the site `(0, 0, 1, 1)` is
at most `(probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))`. -/
theorem ymExpect4D_exp_plaquette_deficit_le_even {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m)) := by
  have hβ : 0 ≤ β := hθ0.trans hθβ
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = 2 * n 0 * (2 * n 1) * n 2 * n 3 := ⟨_, rfl⟩
  have hVpos : 0 < V := by
    rw [hV]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.two_pos (half_side_pos hN 0))
      (Nat.mul_pos Nat.two_pos (half_side_pos hN 1))) (half_side_pos hN 2)) (half_side_pos hN 3)
  have hVne : V ≠ 0 := hVpos.ne'
  have hcardL : Fintype.card (Link4D N) = 16 * V := by
    rw [card_link4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3, hV]
    ring
  have hcardP : (Fintype.card (Plaquette4D N) : ℝ) = 24 * (V : ℝ) := by
    have hnat : Fintype.card (Plaquette4D N) = 24 * V := by
      rw [card_plaquette4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3, hV]
      ring
    rw [hnat]; norm_num
  have hX0 : 0 ≤ ymExpect4D G s β N (fun U ↦
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) :=
    ymExpect4D_nonneg G hs β N fun U ↦ (Real.exp_pos _).le
  have hch : (ymExpect4D G s β N (fun U ↦
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1))))) ^ V ≤
        ymExpect4D G s β N
          (fun U ↦ evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U) := by
    rw [hV]
    exact ymExpect4D_chessboard_plaquette_even n hN hs hs_conj hs_inv β
      (h := fun r ↦ Real.exp (θ * (s 1 - r)))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      (fun r ↦ (Real.exp_pos _).le)
  have hA := ymExpect4D_evenOrbitProd_exp_mul_partition_le n hN hs hmax hθ0 hθβ
  rw [hcardP] at hA
  have hlow := wilsonPartition4D_ge_smallBall hs hW hm hβ N
  rw [hcardL, hcardP] at hlow
  exact chess_arith hVne hX0 hv hch hA hlow

/-- **EB3, THE EXPONENTIAL MOMENT AT EVERY PLAQUETTE OF A BOX OF FOUR EVEN SIDES.**  With
`s ≤ s 1` and a floor `m` of the plaquette on an open `W ∋ 1`: for `0 ≤ θ ≤ β` and EVERY
plaquette `p`, the expectation of `exp (θ (s 1 - s (U_p)))` is at most
`(probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))`. -/
theorem ymExpect4D_exp_plaquette_deficit_le_evenBox {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D G s β N (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m)) := by
  refine ymExpect4D_plaquette_le_of_evenBase hs_inv β (fun x ↦ Real.exp (θ * (s 1 - x))) ?_
    n hN p
  intro N2 _ n2 hN2
  exact ymExpect4D_exp_plaquette_deficit_le_even n2 hN2 hs hs_conj hs_inv hmax hW h1W hm
    hθ0 hθβ

/-! ## 7. EB4: the large-field bound -/

/-- The large-field bound at every plaquette of a box of four even sides, from a floor of the
plaquette at `δ / 96`. -/
theorem plaquette_largeField_of_floor_evenBox {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D N) :
    wilsonProb4D G s β N {U | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  have hmom := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN hs hs_conj hs_inv hmax hW h1W
    hm (θ := β / 2) (β := β) (by linarith) (by linarith) p
  have hch := wilsonProb4D_deficit_le_of_expMoment hs β p (δ := δ)
    (by linarith : (0 : ℝ) ≤ β / 2) hmom
  have h2 : Real.exp (-(β * δ / 4)) =
      Real.exp (-(β / 2 * δ)) * Real.exp (24 * β * (s 1 - (s 1 - δ / 96))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : Real.exp (-(β / 2 * δ)) * ((((probHaar G) W).toReal)⁻¹ ^ 16 *
      Real.exp (24 * β * (s 1 - (s 1 - δ / 96)))) =
        (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
    rw [h2]
    ring
  exact hch.trans (le_of_eq he)

/-- **EB4, THE LARGE-FIELD BOUND AT EVERY PLAQUETTE OF EVERY BOX OF FOUR EVEN SIDES.**  For
every deficit `δ > 0` there is a constant `C > 0`, free of the box, of the plaquette and of the
coupling, such that at every `β ≥ 0`, on every box with `N μ = 2 * n μ` and at EVERY plaquette,
the probability of a deficit of at least `δ` is at most `C * exp (-(β δ / 4))`. -/
theorem plaquette_largeField_bound_evenBox {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) → ∀ p : Plaquette4D N,
      wilsonProb4D G s β N {U | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
        C * Real.exp (-(β * δ / 4)) := by
  obtain ⟨W, hW, h1W, hm⟩ := exists_open_plaquette_floor hs (η := δ / 96) (by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  refine ⟨(((probHaar G) W).toReal)⁻¹ ^ 16, pow_pos (inv_pos.mpr hv) _, ?_⟩
  intro β hβ N _ n hN p
  exact plaquette_largeField_of_floor_evenBox n hN hs hs_conj hs_inv hmax hW h1W hm hβ p

end Main

/-! ## 8. EB5: SU(2), the rate -/

/-- **EB5, the step free of the box.**  A number bounded, at every radius `0 < r ≤ 1`, by the
sixteenth power of the inverse Haar mass of the ball of class angle `r` of SU(2) times
`exp (24 β (2 - (2 - 16 r ^ 2)))` is at most `su2RateConst * β ^ 24`, at every `β ≥ 1`. -/
theorem su2_rate_of_ballMoment {X β : ℝ} (hβ : 1 ≤ β)
    (hPC : ∀ r : ℝ, 0 < r → r ≤ 1 →
      X ≤ (((probHaar SU2Group) {g : SU2Group | su2Angle g < r}).toReal)⁻¹ ^ 16 *
        Real.exp (24 * β * (2 - (2 - 16 * r ^ 2)))) :
    X ≤ su2RateConst * β ^ 24 := by
  have hβ0 : 0 < β := by linarith
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = 1 / Real.sqrt β := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr_def]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr_def, div_le_one hsqrt]
    exact hsqrt1
  have hrπ : r ≤ Real.pi := hr1.trans (by linarith [Real.pi_gt_three])
  have hr2 : r ^ 2 = 1 / β := by
    rw [hr_def, div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hPC' := hPC r hr hr1
  have hβr : β * r ^ 2 = 1 := by
    rw [hr2, mul_one_div, div_self hβ0.ne']
  have hexp : 24 * β * (2 - (2 - 16 * r ^ 2)) = 384 := by
    have h : 24 * β * (2 - (2 - 16 * r ^ 2)) = 384 * (β * r ^ 2) := by ring
    rw [h, hβr, mul_one]
  rw [hexp] at hPC'
  have hv := su2_ball_mass_ge hr hrπ
  have hv0 : 0 < r ^ 3 / (6 * Real.pi ^ 3) := by positivity
  have hinv : (((probHaar SU2Group) {g : SU2Group | su2Angle g < r}).toReal)⁻¹ ≤
      (r ^ 3 / (6 * Real.pi ^ 3))⁻¹ := inv_anti₀ hv0 hv
  have hr48 : (r ^ 3) ^ 16 = (r ^ 2) ^ 24 := by ring
  have hinv_eq : ((r ^ 3 / (6 * Real.pi ^ 3))⁻¹) ^ 16 = (6 * Real.pi ^ 3) ^ 16 * β ^ 24 := by
    rw [inv_div, div_pow, hr48, hr2, one_div, inv_pow, div_inv_eq_mul]
  have hpow : (((probHaar SU2Group) {g : SU2Group | su2Angle g < r}).toReal)⁻¹ ^ 16 ≤
      (6 * Real.pi ^ 3) ^ 16 * β ^ 24 := by
    rw [← hinv_eq]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hinv 16
  have hfin : su2RateConst * β ^ 24 = (6 * Real.pi ^ 3) ^ 16 * β ^ 24 * Real.exp 384 := by
    unfold su2RateConst
    ring
  rw [hfin]
  exact hPC'.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)

/-- **EB5, THE MOMENT WITH ITS RATE ON EVERY BOX OF FOUR EVEN SIDES.**  For SU(2) with its
plaquette function, at every `β ≥ 1`, every `0 ≤ θ ≤ β` and every plaquette:
`E[exp (θ (2 - s (U_p)))] ≤ su2RateConst * β ^ 24`. -/
theorem su2_exp_plaquette_deficit_le_evenBox {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {β θ : ℝ} (hβ : 1 ≤ β) (hθ0 : 0 ≤ θ)
    (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ Real.exp (θ * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤
      su2RateConst * β ^ 24 := by
  refine su2_rate_of_ballMoment hβ fun r hr _ ↦ ?_
  have hW : IsOpen {g : SU2Group | su2Angle g < r} :=
    isOpen_lt continuous_su2Angle continuous_const
  have h1W : (1 : SU2Group) ∈ {g : SU2Group | su2Angle g < r} := by
    change su2Angle 1 < r
    rw [su2Angle_one]
    exact hr
  have hPC := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) su2_charPlaq_le_one hW h1W
    (m := 2 - 16 * r ^ 2)
    (fun a ha b hb c hc d hd ↦ su2_plaquette_floor ha hb hc hd) hθ0 hθβ p
  rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one] at hPC
  exact hPC

/-- **EB5, THE LARGE-FIELD BOUND WITH ITS RATE ON EVERY BOX OF FOUR EVEN SIDES.**  For SU(2)
with its plaquette function, at every `β ≥ 1`, every real `δ` and every plaquette, the
probability of a deficit of at least `δ` is at most `su2RateConst * β ^ 24 * exp (-(β δ))`. -/
theorem su2_plaquette_largeField_evenBox {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N)
    (δ : ℝ) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
        {U | δ ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)} ≤
      su2RateConst * β ^ 24 * Real.exp (-(β * δ)) := by
  have hmom := su2_exp_plaquette_deficit_le_evenBox n hN hβ (by linarith : (0 : ℝ) ≤ β)
    le_rfl p
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq SU2Group su2FundRep)
    β p (θ := β) (δ := δ) (K := su2RateConst * β ^ 24) (by linarith)
    (by rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one]; exact hmom)
  rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

end

end Aperanton.EvenBoxPlaquetteChessboard4D

#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.evenOrbit_sum_le
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.ymExpect4D_plaquette_le_of_evenBase
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.ymExpect4D_chessboard_plaquette_even
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.ymExpect4D_exp_plaquette_deficit_le_evenBox
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.plaquette_largeField_bound_evenBox
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.su2_rate_of_ballMoment
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.su2_exp_plaquette_deficit_le_evenBox
#print axioms Aperanton.EvenBoxPlaquetteChessboard4D.su2_plaquette_largeField_evenBox
