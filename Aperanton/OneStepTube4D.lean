/-
  Aperanton/OneStepTube4D.lean -- THE TUBE: ONE LAYER OF FOUR PLAQUETTES WITH A TIME SIDE OVER THE
  BOUNDARY OF A PLAQUETTE OF SPACE MOVES THE CAP FUNCTION `h` TO `f⋆f⋆f⋆f⋆h` ONE STEP UP.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 6 of its route; prediction S3.

  Part 1.  Coordinates of the shifted sites; one link under `linkMul`.
  Part 2.  The words.  `sideA y ν U = U(y,0) U(y+e₀,ν) U(y+e_ν,0)⁻¹`, `sideH y ν U = sideA · U(y,ν)⁻¹`
    (the holonomy of the plaquette `(y, (0, ν))`), `capW x i j U` (the holonomy of `(x, (i, j))`),
    and how they move under the translation of one link.
  Part 3.  `integral_layer`: for symmetric central `f, h`, a plaquette of space `(x, (i, j))` and
    a continuous `Θ` that does not feel its four links,
       `∫ h(U_P) f(U_{S₁}) f(U_{S₂}) f(U_{S₃}) f(U_{S₄}) Θ = ∫ (layer f h)(U_{P + e₀}) Θ`,
    by four averages of one link (`integral_two_factor_link`), each a convolution.
  Part 4.  `tubeSides x i j`, the four side plaquettes as a finite set; `card_tubeSides`,
    `prod_tubeSides`.
    `integral_tube`: the two layers, for a `Θ` that does not feel the links of space at the two
    lower times: `∫ h(U_P) ∏_{sides at x} f ∏_{sides at x+e₀} f Θ = ∫ (layer f (layer f h))(U_{P+2e₀}) Θ`.

  What is NOT in this module.  No expansion, no coupling, no positivity.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepLinkAverage4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D

noncomputable section

/-! ## Part 1. Coordinates and one link -/

section Coordinates

variable {N : Fin 4 → ℕ}

lemma shift_apply_same (x : Site4D N) (μ : Fin 4) : shiftSite4D x μ μ = x μ + 1 := by
  unfold shiftSite4D
  exact Function.update_self _ _ _

lemma shift_apply_ne (x : Site4D N) {μ ν : Fin 4} (h : ν ≠ μ) : shiftSite4D x μ ν = x ν := by
  unfold shiftSite4D
  exact Function.update_of_ne h _ _

lemma zmod_add_one_ne {n : ℕ} (hn : 2 ≤ n) (a : ZMod n) : a + 1 ≠ a := by
  have : Fact (1 < n) := ⟨by omega⟩
  intro h
  have h2 : a + 1 = a + 0 := by rw [add_zero]; exact h
  exact one_ne_zero (add_left_cancel h2)

lemma zmod_add_two_ne {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) : a + 1 + 1 ≠ a := by
  intro h
  have e : a + ((2 : ℕ) : ZMod n) = a + 1 + 1 := by
    push_cast
    ring
  have h2 : a + ((2 : ℕ) : ZMod n) = a + 0 := by rw [e, h, add_zero]
  have h3 : ((2 : ℕ) : ZMod n) = 0 := add_left_cancel h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3
  omega

lemma link_ne_of_dir {e ℓ : Link4D N} (h : e.2 ≠ ℓ.2) : e ≠ ℓ := fun he ↦ h (by rw [he])

lemma link_ne_of_time {e ℓ : Link4D N} (h : e.1 0 ≠ ℓ.1 0) : e ≠ ℓ := fun he ↦ h (by rw [he])

lemma link_ne_of_site {e ℓ : Link4D N} (h : e.1 ≠ ℓ.1) : e ≠ ℓ := fun he ↦ h (by rw [he])

variable {G : Type*} [Group G]

lemma linkMul_apply_self (ℓ : Link4D N) (c : G) (U : Link4D N → G) :
    linkMul ℓ c U ℓ = c * U ℓ := by
  simp only [linkMul, ↓reduceIte]

lemma linkMul_apply_ne {e ℓ : Link4D N} (h : e ≠ ℓ) (c : G) (U : Link4D N → G) :
    linkMul ℓ c U e = U e := by
  simp only [linkMul, h, ↓reduceIte]

/-! ## Part 2. The words -/

/-- `U(y,0) U(y+e₀,ν) U(y+e_ν,0)⁻¹`. -/
def sideA (y : Site4D N) (ν : Fin 4) (U : Link4D N → G) : G :=
  U (y, 0) * U (shiftSite4D y 0, ν) * (U (shiftSite4D y ν, 0))⁻¹

/-- The holonomy of the plaquette `(y, (0, ν))` with a time side. -/
def sideH (y : Site4D N) (ν : Fin 4) (U : Link4D N → G) : G :=
  sideA y ν U * (U (y, ν))⁻¹

/-- The holonomy of the plaquette `(x, (i, j))`. -/
def capW (x : Site4D N) (i j : Fin 4) (U : Link4D N → G) : G :=
  U (x, i) * U (shiftSite4D x i, j) * (U (shiftSite4D x j, i))⁻¹ * (U (x, j))⁻¹

def pW2 (x : Site4D N) (i j : Fin 4) (U : Link4D N → G) : G :=
  U (shiftSite4D x i, j) * (U (shiftSite4D x j, i))⁻¹ * (U (x, j))⁻¹ * sideA x i U

def pW3 (x : Site4D N) (i j : Fin 4) (U : Link4D N → G) : G :=
  U (shiftSite4D x j, i) * (sideA (shiftSite4D x i) j U)⁻¹ * (sideA x i U)⁻¹ * U (x, j)

def pW4 (x : Site4D N) (i j : Fin 4) (U : Link4D N → G) : G :=
  U (x, j) * sideA (shiftSite4D x j) i U * (sideA (shiftSite4D x i) j U)⁻¹ * (sideA x i U)⁻¹

lemma hol_side (y : Site4D N) {ν : Fin 4} (hν : (0 : Fin 4) < ν) (U : Link4D N → G) :
    plaquetteHolonomy4D U (y, ⟨(0, ν), hν⟩) = sideH y ν U := rfl

lemma hol_cap (x : Site4D N) {i j : Fin 4} (hij : i < j) (U : Link4D N → G) :
    plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩) = capW x i j U := rfl

lemma sideA_linkMul_base (hN0 : 2 ≤ N 0) {y : Site4D N} {ν : Fin 4} {ℓ : Link4D N}
    (hd : ℓ.2 ≠ 0) (ht : ℓ.1 0 = y 0) (c : G) (U : Link4D N → G) :
    sideA y ν (linkMul ℓ c U) = sideA y ν U := by
  have h1 : ((y, 0) : Link4D N) ≠ ℓ := link_ne_of_dir (fun h ↦ hd h.symm)
  have h2 : ((shiftSite4D y 0, ν) : Link4D N) ≠ ℓ := link_ne_of_time (by
    show shiftSite4D y 0 0 ≠ ℓ.1 0
    rw [shift_apply_same, ht]
    exact zmod_add_one_ne hN0 _)
  have h3 : ((shiftSite4D y ν, 0) : Link4D N) ≠ ℓ := link_ne_of_dir (fun h ↦ hd h.symm)
  unfold sideA
  rw [linkMul_apply_ne h1, linkMul_apply_ne h2, linkMul_apply_ne h3]

lemma sideH_linkMul_self (hN0 : 2 ≤ N 0) {ν : Fin 4} (hν : ν ≠ 0) (y : Site4D N) (c : G)
    (U : Link4D N → G) : sideH y ν (linkMul (y, ν) c U) = sideH y ν U * c⁻¹ := by
  unfold sideH
  rw [sideA_linkMul_base hN0 (ℓ := (y, ν)) hν rfl, linkMul_apply_self, mul_inv_rev, mul_assoc]

lemma sideH_linkMul_base_ne (hN0 : 2 ≤ N 0) {y : Site4D N} {ν : Fin 4} {ℓ : Link4D N}
    (hd : ℓ.2 ≠ 0) (ht : ℓ.1 0 = y 0) (hne : ((y, ν) : Link4D N) ≠ ℓ) (c : G)
    (U : Link4D N → G) : sideH y ν (linkMul ℓ c U) = sideH y ν U := by
  unfold sideH
  rw [sideA_linkMul_base hN0 hd ht, linkMul_apply_ne hne]

lemma sideH_linkMul_time {y : Site4D N} {ν : Fin 4} (hν : ν ≠ 0) {ℓ : Link4D N}
    (h1 : ℓ.1 0 ≠ y 0) (h2 : ℓ.1 0 ≠ y 0 + 1) (c : G) (U : Link4D N → G) :
    sideH y ν (linkMul ℓ c U) = sideH y ν U := by
  have e1 : ((y, 0) : Link4D N) ≠ ℓ := link_ne_of_time (fun h ↦ h1 h.symm)
  have e2 : ((shiftSite4D y 0, ν) : Link4D N) ≠ ℓ := link_ne_of_time (by
    show shiftSite4D y 0 0 ≠ ℓ.1 0
    rw [shift_apply_same]
    exact fun h ↦ h2 h.symm)
  have e3 : ((shiftSite4D y ν, 0) : Link4D N) ≠ ℓ := link_ne_of_time (by
    show shiftSite4D y ν 0 ≠ ℓ.1 0
    rw [shift_apply_ne y (Ne.symm hν)]
    exact fun h ↦ h1 h.symm)
  have e4 : ((y, ν) : Link4D N) ≠ ℓ := link_ne_of_time (fun h ↦ h1 h.symm)
  unfold sideH sideA
  rw [linkMul_apply_ne e1, linkMul_apply_ne e2, linkMul_apply_ne e3, linkMul_apply_ne e4]

end Coordinates

/-! ## Part 3. One layer -/

section Layer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
lemma continuous_sideA (y : Site4D N) (ν : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ sideA y ν U) := by
  unfold sideA
  fun_prop

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
lemma continuous_sideH (y : Site4D N) (ν : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ sideH y ν U) :=
  (continuous_sideA y ν).mul (continuous_apply _).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
lemma continuous_capW (x : Site4D N) (i j : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ capW x i j U) := by
  unfold capW
  fun_prop

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
lemma continuous_pW2 (x : Site4D N) (i j : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ pW2 x i j U) := by
  unfold pW2 sideA
  fun_prop

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
lemma continuous_pW3 (x : Site4D N) (i j : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ pW3 x i j U) :=
  (((continuous_apply _).mul (continuous_sideA (shiftSite4D x i) j).inv).mul
    (continuous_sideA x i).inv).mul (continuous_apply _)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (N μ)] in
lemma continuous_pW4 (x : Site4D N) (i j : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ pW4 x i j U) :=
  (((continuous_apply _).mul (continuous_sideA (shiftSite4D x j) i)).mul
    (continuous_sideA (shiftSite4D x i) j).inv).mul (continuous_sideA x i).inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)] in
/-- A function of a side holonomy does not feel a link of space of the same time that is not
its own bottom link. -/
lemma noFeel_sideH_base (hN0 : 2 ≤ N 0) (f : G → ℝ) {y : Site4D N} {ν : Fin 4} {ℓ : Link4D N}
    (hd : ℓ.2 ≠ 0) (ht : ℓ.1 0 = y 0) (hne : ((y, ν) : Link4D N) ≠ ℓ) :
    NoFeel ℓ (fun U : Link4D N → G ↦ f (sideH y ν U)) := fun c U ↦ by
  show f (sideH y ν (linkMul ℓ c U)) = f (sideH y ν U)
  rw [sideH_linkMul_base_ne hN0 hd ht hne]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)] in
/-- A function of a side holonomy does not feel a link whose time is neither of its two. -/
lemma noFeel_sideH_time (f : G → ℝ) {y : Site4D N} {ν : Fin 4} (hν : ν ≠ 0) {ℓ : Link4D N}
    (h1 : ℓ.1 0 ≠ y 0) (h2 : ℓ.1 0 ≠ y 0 + 1) :
    NoFeel ℓ (fun U : Link4D N → G ↦ f (sideH y ν U)) := fun c U ↦ by
  show f (sideH y ν (linkMul ℓ c U)) = f (sideH y ν U)
  rw [sideH_linkMul_time hν h1 h2]

/-- **ONE LAYER OF THE TUBE.**  For symmetric central `f, h`, a plaquette of space `(x, (i, j))`
and a continuous `Θ` that does not feel its four links: integrating those four links replaces the
cap `h(U_P)` and the four sides by `(layer f h)(U_{P + e₀})`. -/
theorem integral_layer (hN : ∀ μ : Fin 4, 2 ≤ N μ) {f h : G → ℝ} (hf : IsCentralSym f)
    (hh : IsCentralSym h) (x : Site4D N) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    {Θ : (Link4D N → G) → ℝ} (hΘ : Continuous Θ)
    (hΘ1 : NoFeel (x, i) Θ) (hΘ2 : NoFeel (shiftSite4D x i, j) Θ)
    (hΘ3 : NoFeel (shiftSite4D x j, i) Θ) (hΘ4 : NoFeel (x, j) Θ) :
    ∫ U : Link4D N → G,
        h (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
          (f (plaquetteHolonomy4D U (x, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x j, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (x, ⟨(0, j), hi.trans hij⟩))) * Θ U ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G,
        layer f h (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(i, j), hij⟩)) * Θ U
          ∂(linkHaar4D G N) := by
  have hi0 : i ≠ 0 := ne_of_gt hi
  have hj0 : j ≠ 0 := ne_of_gt (hi.trans hij)
  have hijne : i ≠ j := ne_of_lt hij
  have hN0 : 2 ≤ N 0 := hN 0
  have txi : shiftSite4D x i 0 = x 0 := shift_apply_ne x (Ne.symm hi0)
  have txj : shiftSite4D x j 0 = x 0 := shift_apply_ne x (Ne.symm hj0)
  have sxi : shiftSite4D x i ≠ x := shiftSite4D_ne_self x i (by have := hN i; omega)
  have sxj : shiftSite4D x j ≠ x := shiftSite4D_ne_self x j (by have := hN j; omega)
  have h1c := isCentralSym_cv hf hh
  have h2c := isCentralSym_cv hf h1c
  have h3c := isCentralSym_cv hf h2c
  have h4c := isCentralSym_cv hf h3c
  -- the links of the bottom, pairwise
  have b32 : ((shiftSite4D x j, i) : Link4D N) ≠ (shiftSite4D x i, j) := link_ne_of_dir hijne
  have b42 : ((x, j) : Link4D N) ≠ (shiftSite4D x i, j) := link_ne_of_site (Ne.symm sxi)
  have b43 : ((x, j) : Link4D N) ≠ (shiftSite4D x j, i) := link_ne_of_dir (Ne.symm hijne)
  have b21 : ((shiftSite4D x i, j) : Link4D N) ≠ (x, i) := link_ne_of_dir (Ne.symm hijne)
  have b31 : ((shiftSite4D x j, i) : Link4D N) ≠ (x, i) := link_ne_of_site sxj
  have b41 : ((x, j) : Link4D N) ≠ (x, i) := link_ne_of_dir (Ne.symm hijne)
  -- the factors that are left at each step
  have hW1 : Continuous (fun U : Link4D N → G ↦ f (sideH (shiftSite4D x i) j U) *
      f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) :=
    (((hf.cont.comp (continuous_sideH _ _)).mul (hf.cont.comp (continuous_sideH _ _))).mul
      (hf.cont.comp (continuous_sideH _ _))).mul hΘ
  have hW1n : NoFeel (x, i) (fun U : Link4D N → G ↦ f (sideH (shiftSite4D x i) j U) *
      f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) :=
    (((noFeel_sideH_base hN0 f (ℓ := (x, i)) hi0 txi.symm b21).mul
      (noFeel_sideH_base hN0 f (ℓ := (x, i)) hi0 txj.symm b31)).mul
      (noFeel_sideH_base hN0 f (ℓ := (x, i)) hi0 rfl b41)).mul hΘ1
  have hW2 : Continuous (fun U : Link4D N → G ↦
      f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) :=
    ((hf.cont.comp (continuous_sideH _ _)).mul (hf.cont.comp (continuous_sideH _ _))).mul hΘ
  have hW2n : NoFeel (shiftSite4D x i, j) (fun U : Link4D N → G ↦
      f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) :=
    ((noFeel_sideH_base hN0 f (ℓ := (shiftSite4D x i, j)) hj0 (txi.trans txj.symm) b32).mul
      (noFeel_sideH_base hN0 f (ℓ := (shiftSite4D x i, j)) hj0 txi b42)).mul hΘ2
  have hW3 : Continuous (fun U : Link4D N → G ↦ f (sideH x j U) * Θ U) :=
    (hf.cont.comp (continuous_sideH _ _)).mul hΘ
  have hW3n : NoFeel (shiftSite4D x j, i) (fun U : Link4D N → G ↦ f (sideH x j U) * Θ U) :=
    (noFeel_sideH_base hN0 f (ℓ := (shiftSite4D x j, i)) hi0 txj b43).mul hΘ3
  -- how the words move
  have hp1 : ∀ (c : G) (U : Link4D N → G), capW x i j (linkMul (x, i) c U) = c * capW x i j U :=
    fun c U ↦ plaquetteHolonomy4D_linkMul_first (x, ⟨(i, j), hij⟩)
      (show 1 < N j by have := hN j; omega) c U
  have hq1 : ∀ (c : G) (U : Link4D N → G),
      sideH x i (linkMul (x, i) c U) = sideH x i U * c⁻¹ :=
    fun c U ↦ sideH_linkMul_self hN0 hi0 x c U
  have hp2 : ∀ (c : G) (U : Link4D N → G),
      pW2 x i j (linkMul (shiftSite4D x i, j) c U) = c * pW2 x i j U := fun c U ↦ by
    unfold pW2
    rw [linkMul_apply_self, linkMul_apply_ne b32, linkMul_apply_ne b42,
      sideA_linkMul_base hN0 (ℓ := (shiftSite4D x i, j)) hj0 txi]
    group
  have hq2 : ∀ (c : G) (U : Link4D N → G),
      sideH (shiftSite4D x i) j (linkMul (shiftSite4D x i, j) c U) =
        sideH (shiftSite4D x i) j U * c⁻¹ :=
    fun c U ↦ sideH_linkMul_self hN0 hj0 (shiftSite4D x i) c U
  have hp3 : ∀ (c : G) (U : Link4D N → G),
      pW3 x i j (linkMul (shiftSite4D x j, i) c U) = c * pW3 x i j U := fun c U ↦ by
    unfold pW3
    rw [linkMul_apply_self, linkMul_apply_ne b43,
      sideA_linkMul_base hN0 (ℓ := (shiftSite4D x j, i)) hi0 (txj.trans txi.symm),
      sideA_linkMul_base hN0 (ℓ := (shiftSite4D x j, i)) hi0 txj]
    group
  have hq3 : ∀ (c : G) (U : Link4D N → G),
      sideH (shiftSite4D x j) i (linkMul (shiftSite4D x j, i) c U) =
        sideH (shiftSite4D x j) i U * c⁻¹ :=
    fun c U ↦ sideH_linkMul_self hN0 hi0 (shiftSite4D x j) c U
  have hp4 : ∀ (c : G) (U : Link4D N → G),
      pW4 x i j (linkMul (x, j) c U) = c * pW4 x i j U := fun c U ↦ by
    unfold pW4
    rw [linkMul_apply_self,
      sideA_linkMul_base hN0 (ℓ := (x, j)) hj0 txj.symm,
      sideA_linkMul_base hN0 (ℓ := (x, j)) hj0 txi.symm,
      sideA_linkMul_base hN0 (ℓ := (x, j)) hj0 rfl]
    group
  have hq4 : ∀ (c : G) (U : Link4D N → G),
      sideH x j (linkMul (x, j) c U) = sideH x j U * c⁻¹ :=
    fun c U ↦ sideH_linkMul_self hN0 hj0 x c U
  -- the four averages
  have s1 := integral_two_factor_link (x, i) (continuous_capW x i j) (continuous_sideH x i)
    hp1 hq1 hf.cont hh.cont hW1 hW1n
  have s2 := integral_two_factor_link (shiftSite4D x i, j) (continuous_pW2 x i j)
    (continuous_sideH (shiftSite4D x i) j) hp2 hq2 hf.cont h1c.cont hW2 hW2n
  have s3 := integral_two_factor_link (shiftSite4D x j, i) (continuous_pW3 x i j)
    (continuous_sideH (shiftSite4D x j) i) hp3 hq3 hf.cont h2c.cont hW3 hW3n
  have s4 := integral_two_factor_link (x, j) (continuous_pW4 x i j) (continuous_sideH x j)
    hp4 hq4 hf.cont h3c.cont hΘ hΘ4
  calc ∫ U : Link4D N → G,
        h (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
          (f (plaquetteHolonomy4D U (x, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x j, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (x, ⟨(0, j), hi.trans hij⟩))) * Θ U ∂(linkHaar4D G N)
      = ∫ U : Link4D N → G, h (capW x i j U) * f (sideH x i U) *
          (f (sideH (shiftSite4D x i) j U) * f (sideH (shiftSite4D x j) i U) *
            f (sideH x j U) * Θ U) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show h (capW x i j U) * (f (sideH x i U) * f (sideH (shiftSite4D x i) j U) *
            f (sideH (shiftSite4D x j) i U) * f (sideH x j U)) * Θ U =
          h (capW x i j U) * f (sideH x i U) *
            (f (sideH (shiftSite4D x i) j U) * f (sideH (shiftSite4D x j) i U) *
              f (sideH x j U) * Θ U)
        ring
    _ = ∫ U : Link4D N → G, cv f h (sideH x i U * capW x i j U) *
          (f (sideH (shiftSite4D x i) j U) * f (sideH (shiftSite4D x j) i U) *
            f (sideH x j U) * Θ U) ∂(linkHaar4D G N) := s1
    _ = ∫ U : Link4D N → G, cv f h (pW2 x i j U) * f (sideH (shiftSite4D x i) j U) *
          (f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show cv f h (sideH x i U * capW x i j U) *
            (f (sideH (shiftSite4D x i) j U) * f (sideH (shiftSite4D x j) i U) *
              f (sideH x j U) * Θ U) =
          cv f h (pW2 x i j U) * f (sideH (shiftSite4D x i) j U) *
            (f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U)
        have e : cv f h (sideH x i U * capW x i j U) = cv f h (pW2 x i j U) := by
          have e1 : sideH x i U * capW x i j U = sideA x i U *
              (U (shiftSite4D x i, j) * (U (shiftSite4D x j, i))⁻¹ * (U (x, j))⁻¹) := by
            unfold sideH capW
            group
          rw [e1, h1c.comm (sideA x i U) _]
          rfl
        rw [e]
        ring
    _ = ∫ U : Link4D N → G,
          cv f (cv f h) (sideH (shiftSite4D x i) j U * pW2 x i j U) *
          (f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) ∂(linkHaar4D G N) := s2
    _ = ∫ U : Link4D N → G, cv f (cv f h) (pW3 x i j U) * f (sideH (shiftSite4D x j) i U) *
          (f (sideH x j U) * Θ U) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show cv f (cv f h) (sideH (shiftSite4D x i) j U * pW2 x i j U) *
            (f (sideH (shiftSite4D x j) i U) * f (sideH x j U) * Θ U) =
          cv f (cv f h) (pW3 x i j U) * f (sideH (shiftSite4D x j) i U) *
            (f (sideH x j U) * Θ U)
        have e : cv f (cv f h) (sideH (shiftSite4D x i) j U * pW2 x i j U) =
            cv f (cv f h) (pW3 x i j U) := by
          have e1 : (sideH (shiftSite4D x i) j U * pW2 x i j U)⁻¹ =
              ((sideA x i U)⁻¹ * U (x, j)) *
                (U (shiftSite4D x j, i) * (sideA (shiftSite4D x i) j U)⁻¹) := by
            unfold sideH pW2
            group
          have e2 : pW3 x i j U = (U (shiftSite4D x j, i) * (sideA (shiftSite4D x i) j U)⁻¹) *
              ((sideA x i U)⁻¹ * U (x, j)) := by
            unfold pW3
            group
          rw [← h2c.inv (sideH (shiftSite4D x i) j U * pW2 x i j U), e1,
            h2c.comm ((sideA x i U)⁻¹ * U (x, j)) _, ← e2]
        rw [e]
        ring
    _ = ∫ U : Link4D N → G,
          cv f (cv f (cv f h)) (sideH (shiftSite4D x j) i U * pW3 x i j U) *
          (f (sideH x j U) * Θ U) ∂(linkHaar4D G N) := s3
    _ = ∫ U : Link4D N → G, cv f (cv f (cv f h)) (pW4 x i j U) * f (sideH x j U) * Θ U
          ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show cv f (cv f (cv f h)) (sideH (shiftSite4D x j) i U * pW3 x i j U) *
            (f (sideH x j U) * Θ U) =
          cv f (cv f (cv f h)) (pW4 x i j U) * f (sideH x j U) * Θ U
        have e : cv f (cv f (cv f h)) (sideH (shiftSite4D x j) i U * pW3 x i j U) =
            cv f (cv f (cv f h)) (pW4 x i j U) := by
          have e1 : sideH (shiftSite4D x j) i U * pW3 x i j U =
              (sideA (shiftSite4D x j) i U * (sideA (shiftSite4D x i) j U)⁻¹ *
                (sideA x i U)⁻¹) * U (x, j) := by
            unfold sideH pW3
            group
          have e2 : pW4 x i j U = U (x, j) * (sideA (shiftSite4D x j) i U *
              (sideA (shiftSite4D x i) j U)⁻¹ * (sideA x i U)⁻¹) := by
            unfold pW4
            group
          rw [e1, h3c.comm _ (U (x, j)), ← e2]
        rw [e]
        ring
    _ = ∫ U : Link4D N → G,
          cv f (cv f (cv f (cv f h))) (sideH x j U * pW4 x i j U) * Θ U ∂(linkHaar4D G N) := s4
    _ = ∫ U : Link4D N → G,
          layer f h (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(i, j), hij⟩)) * Θ U
            ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show cv f (cv f (cv f (cv f h))) (sideH x j U * pW4 x i j U) * Θ U =
          cv f (cv f (cv f (cv f h))) (capW (shiftSite4D x 0) i j U) * Θ U
        have e : cv f (cv f (cv f (cv f h))) (sideH x j U * pW4 x i j U) =
            cv f (cv f (cv f (cv f h))) (capW (shiftSite4D x 0) i j U) := by
          have e1 : sideH x j U * pW4 x i j U =
              U (x, 0) * (capW (shiftSite4D x 0) i j U)⁻¹ * (U (x, 0))⁻¹ := by
            unfold sideH pW4 sideA capW
            rw [shiftSite4D_comm x hi0, shiftSite4D_comm x hj0,
              shiftSite4D_comm x (Ne.symm hijne)]
            group
          rw [e1, h4c.conj, h4c.inv]
        rw [e]

end Layer

/-! ## Part 4. The four sides as a finite set, and the two layers -/

section Tube

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The four plaquettes with a time side over the boundary of the plaquette of space
`(x, (i, j))`. -/
def tubeSides (x : Site4D N) (i j : Fin 4) (hi : (0 : Fin 4) < i) (hij : i < j) :
    Finset (Plaquette4D N) :=
  {(x, ⟨(0, i), hi⟩), (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩),
    (shiftSite4D x j, ⟨(0, i), hi⟩), (x, ⟨(0, j), hi.trans hij⟩)}

omit [∀ μ, NeZero (N μ)] in
lemma prod_tubeSides (hN : ∀ μ : Fin 4, 2 ≤ N μ) (x : Site4D N) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) (g : Plaquette4D N → ℝ) :
    ∏ Q ∈ tubeSides x i j hi hij, g Q =
      g (x, ⟨(0, i), hi⟩) * g (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) *
        g (shiftSite4D x j, ⟨(0, i), hi⟩) * g (x, ⟨(0, j), hi.trans hij⟩) := by
  have hijne : i ≠ j := ne_of_lt hij
  have sxi : shiftSite4D x i ≠ x := shiftSite4D_ne_self x i (by have := hN i; omega)
  have sxj : shiftSite4D x j ≠ x := shiftSite4D_ne_self x j (by have := hN j; omega)
  have n12 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) :=
    fun h ↦ sxi (Prod.ext_iff.mp h).1.symm
  have n13 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (shiftSite4D x j, ⟨(0, i), hi⟩) :=
    fun h ↦ sxj (Prod.ext_iff.mp h).1.symm
  have n14 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (x, ⟨(0, j), hi.trans hij⟩) := fun h ↦ by
    have h2 := (Prod.ext_iff.mp h).2
    have h3 := congrArg (fun q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ q.1.2) h2
    exact hijne h3
  have n23 : ((shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ≠
      (shiftSite4D x j, ⟨(0, i), hi⟩) := fun h ↦ by
    have h2 := (Prod.ext_iff.mp h).2
    have h3 := congrArg (fun q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ q.1.2) h2
    exact hijne h3.symm
  have n24 : ((shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ≠
      (x, ⟨(0, j), hi.trans hij⟩) := fun h ↦ sxi (Prod.ext_iff.mp h).1
  have n34 : ((shiftSite4D x j, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (x, ⟨(0, j), hi.trans hij⟩) :=
    fun h ↦ sxj (Prod.ext_iff.mp h).1
  unfold tubeSides
  rw [Finset.prod_insert (by simp [n12, n13, n14]), Finset.prod_insert (by simp [n23, n24]),
    Finset.prod_insert (by simp [n34]), Finset.prod_singleton]
  ring

omit [∀ μ, NeZero (N μ)] in
lemma card_tubeSides (hN : ∀ μ : Fin 4, 2 ≤ N μ) (x : Site4D N) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) : (tubeSides x i j hi hij).card = 4 := by
  have hijne : i ≠ j := ne_of_lt hij
  have sxi : shiftSite4D x i ≠ x := shiftSite4D_ne_self x i (by have := hN i; omega)
  have sxj : shiftSite4D x j ≠ x := shiftSite4D_ne_self x j (by have := hN j; omega)
  have n12 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) :=
    fun h ↦ sxi (Prod.ext_iff.mp h).1.symm
  have n13 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (shiftSite4D x j, ⟨(0, i), hi⟩) :=
    fun h ↦ sxj (Prod.ext_iff.mp h).1.symm
  have n14 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (x, ⟨(0, j), hi.trans hij⟩) := fun h ↦ by
    have h2 := (Prod.ext_iff.mp h).2
    have h3 := congrArg (fun q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ q.1.2) h2
    exact hijne h3
  have n23 : ((shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ≠
      (shiftSite4D x j, ⟨(0, i), hi⟩) := fun h ↦ by
    have h2 := (Prod.ext_iff.mp h).2
    have h3 := congrArg (fun q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ q.1.2) h2
    exact hijne h3.symm
  have n24 : ((shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ≠
      (x, ⟨(0, j), hi.trans hij⟩) := fun h ↦ sxi (Prod.ext_iff.mp h).1
  have n34 : ((shiftSite4D x j, ⟨(0, i), hi⟩) : Plaquette4D N) ≠ (x, ⟨(0, j), hi.trans hij⟩) :=
    fun h ↦ sxj (Prod.ext_iff.mp h).1
  unfold tubeSides
  rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
    Finset.card_insert_of_notMem (by simp [n23, n24]),
    Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]

/-- **THE TWO LAYERS OF THE TUBE.**  For symmetric central `f, h`, a plaquette of space
`P = (x, (i, j))` and a continuous `Θ` that does not feel the links of space at the times of `x`
and of `x + e₀`:
`∫ h(U_P) ∏_{sides at x} f ∏_{sides at x + e₀} f Θ = ∫ (layer f (layer f h))(U_{P + 2e₀}) Θ`. -/
theorem integral_tube (hN : ∀ μ : Fin 4, 2 ≤ N μ) (hN0 : 3 ≤ N 0) {f h : G → ℝ}
    (hf : IsCentralSym f) (hh : IsCentralSym h) (x : Site4D N) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) {Θ : (Link4D N → G) → ℝ} (hΘ : Continuous Θ)
    (hΘn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = x 0 ∨ ℓ.1 0 = x 0 + 1) → NoFeel ℓ Θ) :
    ∫ U : Link4D N → G,
        h (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
          (∏ Q ∈ tubeSides x i j hi hij, f (plaquetteHolonomy4D U Q)) *
          (∏ Q ∈ tubeSides (shiftSite4D x 0) i j hi hij, f (plaquetteHolonomy4D U Q)) * Θ U
          ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G,
        layer f (layer f h)
          (plaquetteHolonomy4D U (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩)) * Θ U
          ∂(linkHaar4D G N) := by
  have hi0 : i ≠ 0 := ne_of_gt hi
  have hj0 : j ≠ 0 := ne_of_gt (hi.trans hij)
  have txi : shiftSite4D x i 0 = x 0 := shift_apply_ne x (Ne.symm hi0)
  have txj : shiftSite4D x j 0 = x 0 := shift_apply_ne x (Ne.symm hj0)
  have tx0 : shiftSite4D x 0 0 = x 0 + 1 := shift_apply_same x 0
  have tx0i : shiftSite4D (shiftSite4D x 0) i 0 = x 0 + 1 := by
    rw [shift_apply_ne _ (Ne.symm hi0), tx0]
  have tx0j : shiftSite4D (shiftSite4D x 0) j 0 = x 0 + 1 := by
    rw [shift_apply_ne _ (Ne.symm hj0), tx0]
  have ne1 : x 0 ≠ x 0 + 1 := (zmod_add_one_ne (hN 0) (x 0)).symm
  have ne2 : x 0 ≠ x 0 + 1 + 1 := (zmod_add_two_ne hN0 (x 0)).symm
  -- the upper sides, as one factor
  have hupper : ∀ U : Link4D N → G,
      ∏ Q ∈ tubeSides (shiftSite4D x 0) i j hi hij, f (plaquetteHolonomy4D U Q) =
        f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
          f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) * f (sideH (shiftSite4D x 0) j U) :=
    fun U ↦ prod_tubeSides hN (shiftSite4D x 0) hi hij (fun Q ↦ f (plaquetteHolonomy4D U Q))
  have hlower : ∀ U : Link4D N → G,
      ∏ Q ∈ tubeSides x i j hi hij, f (plaquetteHolonomy4D U Q) =
        f (plaquetteHolonomy4D U (x, ⟨(0, i), hi⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D x j, ⟨(0, i), hi⟩)) *
          f (plaquetteHolonomy4D U (x, ⟨(0, j), hi.trans hij⟩)) :=
    fun U ↦ prod_tubeSides hN x hi hij (fun Q ↦ f (plaquetteHolonomy4D U Q))
  -- the upper factor does not feel the lower links
  have hΘ' : Continuous (fun U : Link4D N → G ↦
      f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
        f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) * f (sideH (shiftSite4D x 0) j U) *
        Θ U) :=
    ((((hf.cont.comp (continuous_sideH _ _)).mul (hf.cont.comp (continuous_sideH _ _))).mul
      (hf.cont.comp (continuous_sideH _ _))).mul (hf.cont.comp (continuous_sideH _ _))).mul hΘ
  have hlow : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → ℓ.1 0 = x 0 → NoFeel ℓ (fun U : Link4D N → G ↦
      f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
        f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) * f (sideH (shiftSite4D x 0) j U) *
        Θ U) := fun ℓ hd ht ↦
    ((((noFeel_sideH_time f hi0 (by rw [ht, tx0]; exact ne1)
          (by rw [ht, tx0]; exact ne2)).mul
        (noFeel_sideH_time f hj0 (by rw [ht, tx0i]; exact ne1)
          (by rw [ht, tx0i]; exact ne2))).mul
        (noFeel_sideH_time f hi0 (by rw [ht, tx0j]; exact ne1)
          (by rw [ht, tx0j]; exact ne2))).mul
        (noFeel_sideH_time f hj0 (by rw [ht, tx0]; exact ne1)
          (by rw [ht, tx0]; exact ne2))).mul (hΘn ℓ hd (Or.inl ht))
  have L1 := integral_layer hN hf hh x hi hij hΘ'
    (hlow (x, i) hi0 rfl) (hlow (shiftSite4D x i, j) hj0 txi)
    (hlow (shiftSite4D x j, i) hi0 txj) (hlow (x, j) hj0 rfl)
  have L2 := integral_layer hN hf (isCentralSym_layer hf hh) (shiftSite4D x 0) hi hij hΘ
    (hΘn (shiftSite4D x 0, i) hi0 (Or.inr tx0))
    (hΘn (shiftSite4D (shiftSite4D x 0) i, j) hj0 (Or.inr tx0i))
    (hΘn (shiftSite4D (shiftSite4D x 0) j, i) hi0 (Or.inr tx0j))
    (hΘn (shiftSite4D x 0, j) hj0 (Or.inr tx0))
  calc ∫ U : Link4D N → G,
        h (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
          (∏ Q ∈ tubeSides x i j hi hij, f (plaquetteHolonomy4D U Q)) *
          (∏ Q ∈ tubeSides (shiftSite4D x 0) i j hi hij, f (plaquetteHolonomy4D U Q)) * Θ U
          ∂(linkHaar4D G N)
      = ∫ U : Link4D N → G,
        h (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
          (f (plaquetteHolonomy4D U (x, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x j, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (x, ⟨(0, j), hi.trans hij⟩))) *
          (f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
            f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) *
            f (sideH (shiftSite4D x 0) j U) * Θ U) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show h (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
            (∏ Q ∈ tubeSides x i j hi hij, f (plaquetteHolonomy4D U Q)) *
            (∏ Q ∈ tubeSides (shiftSite4D x 0) i j hi hij, f (plaquetteHolonomy4D U Q)) * Θ U = _
        rw [hlower U, hupper U]
        ring
    _ = ∫ U : Link4D N → G,
        layer f h (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(i, j), hij⟩)) *
          (f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
            f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) *
            f (sideH (shiftSite4D x 0) j U) * Θ U) ∂(linkHaar4D G N) := L1
    _ = ∫ U : Link4D N → G,
        layer f h (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(i, j), hij⟩)) *
          (f (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U
              (shiftSite4D (shiftSite4D x 0) i, ⟨(0, j), hi.trans hij⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D (shiftSite4D x 0) j, ⟨(0, i), hi⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(0, j), hi.trans hij⟩))) * Θ U
          ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show layer f h (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(i, j), hij⟩)) *
            (f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
              f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) *
              f (sideH (shiftSite4D x 0) j U) * Θ U) =
          layer f h (plaquetteHolonomy4D U (shiftSite4D x 0, ⟨(i, j), hij⟩)) *
            (f (sideH (shiftSite4D x 0) i U) * f (sideH (shiftSite4D (shiftSite4D x 0) i) j U) *
              f (sideH (shiftSite4D (shiftSite4D x 0) j) i U) *
              f (sideH (shiftSite4D x 0) j U)) * Θ U
        ring
    _ = ∫ U : Link4D N → G,
        layer f (layer f h)
          (plaquetteHolonomy4D U (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩)) * Θ U
          ∂(linkHaar4D G N) := L2

end Tube

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.integral_layer
#print axioms Aperanton.OneStep4D.card_tubeSides
#print axioms Aperanton.OneStep4D.integral_tube
