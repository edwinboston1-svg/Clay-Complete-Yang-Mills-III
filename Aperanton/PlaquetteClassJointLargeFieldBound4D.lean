/-
  Aperanton.PlaquetteClassJointLargeFieldBound4D
  The joint large-field bound for a set of plaquettes of ANY plane and ANY class of places, on a
  box whose four half sides are even, and the bound of any event on which such a set is rough.
  (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.PlaquetteSetJointLargeFieldBound4D

/-!
# The joint large-field bound in every plane and every class of places

WHY. Root 858 is the joint bound for a set of plaquettes of ONE reflection orbit: the plane
`(0, 1)`, the odd places of the axes `2` and `3`. A set of rough cells holds plaquettes of the
six planes at places of both parities. Every plaquette lies in one of `24` classes (its plane,
and the parities of its two transverse coordinates), and each class is carried onto the orbit
of root 858 by an exchange of the axes and a shift. An event on which a set of plaquettes of
ONE class is rough has the weight of that set; a set of plaquettes of all classes has a class
that holds at least a twenty-fourth of it.

WHAT THE MODULE HOLDS, with the one-plaquette constant
`K = (probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))` of row `EB3`.

* `PCJ1` (`ymExpect4D_shiftedOrbit_set_exp_deficit_le`). THE PLANE `(0, 1)`, ANY PARITIES. On a
  box with `M μ = 2 m μ`, `m 2` and `m 3` even: for a set `Z` of sites whose coordinates `2` and
  `3` have the parities `e₂`, `e₃`, the expectation of the product over `Z` of
  `exp (θ (s 1 - s (U_p)))` at the plaquettes of the plane `(0, 1)` is at most `K ^ Z.card` (a
  shift carries `Z` into the orbit of root 858).
* `PCJ2` (`ymExpect4D_planeClass_set_exp_deficit_le`). ANY PLANE. On a box whose four half sides
  are even: for a plane `(a, b)`, a permutation `σ` of the axes with `σ 1 = a`, `σ 0 = b`, and a
  set `Y` of sites whose coordinates `σ 2`, `σ 3` have the parities `e₂`, `e₃`, the same bound
  at the plaquettes of the plane `(a, b)`.
* `PCJ3` (`wilsonProb4D_le_of_planeClass_rough`). THE WEIGHT OF AN EVENT. With a floor of the
  plaquette at `δ / 96`: every measurable event on which all the plaquettes of such a set `Y`
  have the deficit at least `δ` has the Wilson probability at most
  `((probHaar G W)⁻¹ ^ 16 * exp (-(β δ / 4))) ^ Y.card`.

WHAT IT IS NOT. The choice of the class that holds a twenty-fourth of a set of plaquettes of
all classes is not in this module (it is a count). It is a bound of rough PLAQUETTES of the
bare Wilson measure; the bad cells of one block step of the tower (root 852) also ask the block
kernel. It binds `ymExpect4D` and `wilsonProb4D`; it holds for every compact group.
-/

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D
open Aperanton.PlaquetteSetJointLargeFieldBound4D

namespace Aperanton.PlaquetteClassJointLargeFieldBound4D

noncomputable section

/-! ## Section 0. Odd places -/

/-- A residue modulo `2 n` with an odd value is the odd place `2 q + 1` of the residue `q`
    modulo `n`, `q` being half its value. -/
theorem odd_val_eq_oddPos {n M : ℕ} [NeZero n] [NeZero M] (hM : M = 2 * n) (x : ZMod M)
    (hx : x.val % 2 = 1) :
    ((2 * (((x.val / 2 : ℕ) : ZMod n)).val + 1 : ℕ) : ZMod M) = x := by
  have hlt : x.val < M := ZMod.val_lt x
  have hq : x.val / 2 < n := by omega
  rw [ZMod.val_natCast_of_lt hq]
  have h2 : 2 * (x.val / 2) + 1 = x.val := by omega
  rw [h2, ZMod.natCast_zmod_val]

/-- A residue modulo `2 n` (`n ≥ 2`) of the parity `e`, shifted by `1 + e`, is odd. -/
theorem val_add_parity {n M : ℕ} [NeZero M] (hM : M = 2 * n) (hn : 2 ≤ n) (x : ZMod M)
    {e : ℕ} (he : e < 2) (hx : x.val % 2 = e) :
    (x + ((1 + e : ℕ) : ZMod M)).val % 2 = 1 := by
  rw [ZMod.val_add, ZMod.val_natCast_of_lt (show 1 + e < M by omega)]
  have h := Nat.mod_mod_of_dvd (x.val + (1 + e)) (show 2 ∣ M from ⟨n, hM⟩)
  rw [h]
  omega

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`PCJ1`). The plane `(0, 1)` at the places of any parities -/

/-- **`PCJ1` (`ymExpect4D_shiftedOrbit_set_exp_deficit_le`).** On a box with `M μ = 2 m μ`,
    `m 2` and `m 3` even: for a set `Z` of sites whose coordinates `2` and `3` have the parities
    `e₂`, `e₃`, the expectation of the product over `Z` of `exp (θ (s 1 - s (U_p)))` at the
    plaquettes of the plane `(0, 1)` is at most the one-plaquette constant to the power
    `Z.card`. -/
theorem ymExpect4D_shiftedOrbit_set_exp_deficit_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (m : Fin 4 → ℕ) (hM : ∀ μ, M μ = 2 * m μ) [NeZero (m 2)] [NeZero (m 3)] {m₂' m₃' : ℕ}
    (h2 : m 2 = 2 * m₂') (h3 : m 3 = 2 * m₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) {e₂ e₃ : ℕ} (he₂ : e₂ < 2) (he₃ : e₃ < 2)
    (Z : Finset (Site4D M)) (hZ : ∀ z ∈ Z, (z 2).val % 2 = e₂ ∧ (z 3).val % 2 = e₃) :
    ymExpect4D G s β M (fun U ↦ ∏ z ∈ Z,
        Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U z))) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Z.card := by
  classical
  have hm2 : 2 ≤ m 2 := by
    have := NeZero.pos (m 2)
    omega
  have hm3 : 2 ≤ m 3 := by
    have := NeZero.pos (m 3)
    omega
  obtain ⟨v, hv⟩ : ∃ v : Site4D M, v = mkSite4D (N := M) 0 0
      ((1 + e₂ : ℕ) : ZMod (M 2)) ((1 + e₃ : ℕ) : ZMod (M 3)) := ⟨_, rfl⟩
  have hv2 : ∀ z : Site4D M, (z + v) 2 = z 2 + ((1 + e₂ : ℕ) : ZMod (M 2)) := fun z ↦ by
    rw [hv]
    rfl
  have hv3 : ∀ z : Site4D M, (z + v) 3 = z 3 + ((1 + e₃ : ℕ) : ZMod (M 3)) := fun z ↦ by
    rw [hv]
    rfl
  have hodd : ∀ z ∈ Z, ((z + v) 2).val % 2 = 1 ∧ ((z + v) 3).val % 2 = 1 := fun z hz ↦ by
    rw [hv2 z, hv3 z]
    exact ⟨val_add_parity (hM 2) hm2 (z 2) he₂ (hZ z hz).1,
      val_add_parity (hM 3) hm3 (z 3) he₃ (hZ z hz).2⟩
  -- the shift
  have hshift : ymExpect4D G s β M (fun U ↦ ∏ z ∈ Z,
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U z))) =
      ymExpect4D G s β M (fun U ↦ ∏ z ∈ Z,
        Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (z + v)))) := by
    have h := Aperanton.Peristrophe.ymExpect4D_shiftConfig s β v
      (fun U : Link4D M → G ↦ ∏ z ∈ Z, Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (z + v))))
    simp only [plaqVal_shiftConfig] at h
    exact h
  -- the index of a shifted site in the orbit
  obtain ⟨idx, hidx⟩ : ∃ idx : Site4D M → ZMod (M 0) × ZMod (M 1) × ZMod (m 2) × ZMod (m 3),
      idx = fun z ↦ ((z + v) 0, (z + v) 1, ((((z + v) 2).val / 2 : ℕ) : ZMod (m 2)),
        ((((z + v) 3).val / 2 : ℕ) : ZMod (m 3))) := ⟨_, rfl⟩
  have hpv : ∀ z ∈ Z, ∀ U : Link4D M → G,
      orbitPlaqVal s m U (idx z).1 (idx z).2.1 (idx z).2.2.1 (idx z).2.2.2 =
        plaqVal s 0 1 lt01 U (z + v) := by
    intro z hz U
    obtain ⟨h2o, h3o⟩ := hodd z hz
    rw [hidx]
    change plaqVal s 0 1 lt01 U (mkSite4D (N := M) ((z + v) 0) ((z + v) 1)
      ((2 * ((((z + v) 2).val / 2 : ℕ) : ZMod (m 2)).val + 1 : ℕ) : ZMod (M 2))
      ((2 * ((((z + v) 3).val / 2 : ℕ) : ZMod (m 3)).val + 1 : ℕ) : ZMod (M 3))) =
        plaqVal s 0 1 lt01 U (z + v)
    rw [odd_val_eq_oddPos (hM 2) ((z + v) 2) h2o, odd_val_eq_oddPos (hM 3) ((z + v) 3) h3o]
    congr 1
    ext ν
    fin_cases ν <;> rfl
  have hinj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, idx z₁ = idx z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ h
    rw [hidx] at h
    have h0 : (z₁ + v) 0 = (z₂ + v) 0 := congrArg (fun p ↦ p.1) h
    have h1 : (z₁ + v) 1 = (z₂ + v) 1 := congrArg (fun p ↦ p.2.1) h
    have h2c : ((((z₁ + v) 2).val / 2 : ℕ) : ZMod (m 2)) =
        ((((z₂ + v) 2).val / 2 : ℕ) : ZMod (m 2)) := congrArg (fun p ↦ p.2.2.1) h
    have h3c : ((((z₁ + v) 3).val / 2 : ℕ) : ZMod (m 3)) =
        ((((z₂ + v) 3).val / 2 : ℕ) : ZMod (m 3)) := congrArg (fun p ↦ p.2.2.2) h
    have e2 : (z₁ + v) 2 = (z₂ + v) 2 :=
      calc (z₁ + v) 2
          = ((2 * ((((z₁ + v) 2).val / 2 : ℕ) : ZMod (m 2)).val + 1 : ℕ) : ZMod (M 2)) :=
            (odd_val_eq_oddPos (hM 2) ((z₁ + v) 2) (hodd z₁ hz₁).1).symm
        _ = ((2 * ((((z₂ + v) 2).val / 2 : ℕ) : ZMod (m 2)).val + 1 : ℕ) : ZMod (M 2)) := by
            rw [h2c]
        _ = (z₂ + v) 2 := odd_val_eq_oddPos (hM 2) ((z₂ + v) 2) (hodd z₂ hz₂).1
    have e3 : (z₁ + v) 3 = (z₂ + v) 3 :=
      calc (z₁ + v) 3
          = ((2 * ((((z₁ + v) 3).val / 2 : ℕ) : ZMod (m 3)).val + 1 : ℕ) : ZMod (M 3)) :=
            (odd_val_eq_oddPos (hM 3) ((z₁ + v) 3) (hodd z₁ hz₁).2).symm
        _ = ((2 * ((((z₂ + v) 3).val / 2 : ℕ) : ZMod (m 3)).val + 1 : ℕ) : ZMod (M 3)) := by
            rw [h3c]
        _ = (z₂ + v) 3 := odd_val_eq_oddPos (hM 3) ((z₂ + v) 3) (hodd z₂ hz₂).2
    have hsum : z₁ + v = z₂ + v := by
      ext ν
      fin_cases ν
      · exact h0
      · exact h1
      · exact e2
      · exact e3
    exact add_right_cancel hsum
  have hfun : (fun U : Link4D M → G ↦ ∏ z ∈ Z,
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (z + v)))) = fun U ↦
      ∏ i ∈ Z.image idx,
        Real.exp (θ * (s 1 - orbitPlaqVal s m U i.1 i.2.1 i.2.2.1 i.2.2.2)) :=
    funext fun U ↦ by
      rw [Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun z hz ↦ by rw [hpv z hz U]
  have hcard : (Z.image idx).card = Z.card := Finset.card_image_of_injOn hinj
  rw [hshift, hfun, ← hcard]
  exact ymExpect4D_orbit_set_exp_deficit_le m hM h2 h3 hs hs_conj hs_inv hmax hW h1W hm
    hθ0 hθβ (Z.image idx)

/-! ## Section 2 (`PCJ2`). Any plane -/

/-- **`PCJ2` (`ymExpect4D_planeClass_set_exp_deficit_le`).** On a box whose four half sides are
    even: for a plane `(a, b)`, a permutation `σ` of the axes with `σ 1 = a` and `σ 0 = b`, and a
    set `Y` of sites whose coordinates `σ 2`, `σ 3` have the parities `e₂`, `e₃`, the
    expectation of the product over `Y` of `exp (θ (s 1 - s (U_p)))` at the plaquettes of the
    plane `(a, b)` is at most the one-plaquette constant to the power `Y.card`. -/
theorem ymExpect4D_planeClass_set_exp_deficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) {e₂ e₃ : ℕ} (he₂ : e₂ < 2)
    (he₃ : e₃ < 2) (Y : Finset (Site4D N))
    (hY : ∀ y ∈ Y, (y (σ 2)).val % 2 = e₂ ∧ (y (σ 3)).val % 2 = e₃) :
    ymExpect4D G s β N (fun U ↦ ∏ y ∈ Y,
        Real.exp (θ * (s 1 - plaqVal s a b hab U y))) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card := by
  classical
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have hpt : ∀ (U : Link4D (N ∘ σ) → G) (y : Site4D N),
      plaqVal s a b hab (permLinkConfig G σ U) y =
        plaqVal s 0 1 lt01 U (permSitePull σ y) :=
    fun U y ↦ plaqVal_perm_rev hs_inv σ U y hab lt01 hσ1 hσ0
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  simp only [hpt]
  have himg : (fun U : Link4D (N ∘ σ) → G ↦ ∏ y ∈ Y,
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (permSitePull σ y)))) = fun U ↦
      ∏ z ∈ Y.image (permSitePull σ), Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U z)) :=
    funext fun U ↦
      (Finset.prod_image (f := fun z ↦ Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U z)))
        fun x _ y _ h ↦ (permSitePull (N := N) σ).injective h).symm
  rw [himg, ← Finset.card_image_of_injective Y (permSitePull (N := N) σ).injective]
  have hi2 : NeZero ((n ∘ σ) 2) := inferInstanceAs (NeZero (n (σ 2)))
  have hi3 : NeZero ((n ∘ σ) 3) := inferInstanceAs (NeZero (n (σ 3)))
  exact ymExpect4D_shiftedOrbit_set_exp_deficit_le (M := N ∘ σ) (n ∘ σ)
    (fun μ ↦ hN (σ μ)) (hn' (σ 2)) (hn' (σ 3)) hs hs_conj hs_inv hmax hW h1W hm hθ0 hθβ
    he₂ he₃ (Y.image (permSitePull σ)) fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hY y hy

/-! ## Section 3 (`PCJ3`). The weight of an event on which a class of plaquettes is rough -/

/-- **`PCJ3` (`wilsonProb4D_le_of_planeClass_rough`).** With a floor of the plaquette at
    `δ / 96` on an open `W ∋ 1`, at every `β ≥ 0`: a measurable event on which every plaquette
    of the plane `(a, b)` at the sites of `Y` (one class of places) has the deficit at least
    `δ` has the Wilson probability at most
    `((probHaar G W)⁻¹ ^ 16 * exp (-(β δ / 4))) ^ Y.card`. -/
theorem wilsonProb4D_le_of_planeClass_rough {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) {e₂ e₃ : ℕ} (he₂ : e₂ < 2)
    (he₃ : e₃ < 2) (Y : Finset (Site4D N))
    (hY : ∀ y ∈ Y, (y (σ 2)).val % 2 = e₂ ∧ (y (σ 3)).val % 2 = e₃)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hrough : ∀ U ∈ E, ∀ y ∈ Y, δ ≤ s 1 - plaqVal s a b hab U y) :
    wilsonProb4D G s β N E ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ Y.card := by
  have hcont : ∀ y : Site4D N,
      Continuous (fun U : Link4D N → G ↦ s 1 - plaqVal s a b hab U y) := fun y ↦
    continuous_const.sub (continuous_plaqVal hs a b hab y)
  have hFcont : Continuous (fun U : Link4D N → G ↦
      Real.exp (-(β / 2 * δ)) ^ Y.card * ∏ y ∈ Y,
        Real.exp (β / 2 * (s 1 - plaqVal s a b hab U y))) :=
    continuous_const.mul (continuous_finsetProd _ fun y _ ↦
      Real.continuous_exp.comp (continuous_const.mul (hcont y)))
  have hle := wilsonProb4D_le_ymExpect4D G hs β N hE hFcont
    (fun U ↦ mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    (fun U hU ↦ by
      have hrw : Real.exp (-(β / 2 * δ)) ^ Y.card * ∏ y ∈ Y,
          Real.exp (β / 2 * (s 1 - plaqVal s a b hab U y)) =
          ∏ y ∈ Y, (Real.exp (-(β / 2 * δ)) *
            Real.exp (β / 2 * (s 1 - plaqVal s a b hab U y))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [hrw]
      refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun p q hp hq ↦ one_le_mul_of_one_le_of_one_le hp hq) le_rfl fun y hy ↦ ?_
      have h1 : (1 : ℝ) ≤ Real.exp (-(β / 2 * δ) +
          β / 2 * (s 1 - plaqVal s a b hab U y)) :=
        Real.one_le_exp (by
          have := mul_le_mul_of_nonneg_left (hrough U hU y hy) (by linarith : (0 : ℝ) ≤ β / 2)
          linarith)
      rw [Real.exp_add] at h1
      exact h1)
  have hEq := ymExpect4D_const_mul G s β N (Real.exp (-(β / 2 * δ)) ^ Y.card)
    (fun U ↦ ∏ y ∈ Y, Real.exp (β / 2 * (s 1 - plaqVal s a b hab U y)))
  have hmom := ymExpect4D_planeClass_set_exp_deficit_le n hN n' hn' hs hs_conj hs_inv hmax hW
    h1W hm (θ := β / 2) (β := β) (by linarith) (by linarith) hab σ hσ1 hσ0 he₂ he₃ Y hY
  have hfin : Real.exp (-(β / 2 * δ)) ^ Y.card *
      ((((probHaar G) W).toReal)⁻¹ ^ 16 *
        Real.exp (24 * β * (s 1 - (s 1 - δ / 96)))) ^ Y.card =
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ Y.card := by
    rw [← mul_pow]
    congr 1
    have h2e : Real.exp (-(β * δ / 4)) =
        Real.exp (-(β / 2 * δ)) * Real.exp (24 * β * (s 1 - (s 1 - δ / 96))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2e]
    ring
  exact ((hle.trans (le_of_eq hEq)).trans
    (mul_le_mul_of_nonneg_left hmom (pow_nonneg (Real.exp_pos _).le _))).trans (le_of_eq hfin)

end Main

end

end Aperanton.PlaquetteClassJointLargeFieldBound4D
