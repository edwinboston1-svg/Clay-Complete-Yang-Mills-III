/-
  Aperanton/SimpleLieKillingCasimir4D.lean -- ΑΠΛΟΤΗΣ: LIE-ALGEBRA SIMPLICITY, CENTERLESSNESS,
  AND SCHUR-KILLING CASIMIR COERCIVITY FOR EVERY COMPACT CONNECTED SIMPLE LIE GROUP.

  Page (committed strictly prior to this organ):
    DOCS/III-SIMPLE-LIE-KILLING-CASIMIR-4D-THE-LIE-SIMPLICITY-AND-SCHUR-COERCIVITY-PREREGISTRATION.md

  Upgrades `lieTangent (carrierRange L)` from `SimpleLieMatrixReduction4D` (`3 ≤ finrank`) to a
  strictly simple compact real Lie algebra (`lieTangent_center_eq_bot`, `lieTangent_ideal_dichotomy`)
  with exact center pullback `(Subgroup.center (carrierRange L)).comap (carrierOnto L) = Subgroup.center G`,
  center finiteness `finite_center_carrierRange`, basis-independent Killing bilinear form
  `killingBilinear`, real Rayleigh-quotient Schur uniqueness `adInvariant_bilinear_schur_unique`,
  strictly positive single-scale Killing ratio `0 < killingRatio L ≤ 4 * m`, and exact Casimir
  proportionality `adjointCasimirSq e X = killingRatio L * frobNorm X ^ 2` across every
  `(G, L : IsCompactConnectedSimpleLieGroup G)`, alongside three sharp negative controls separating
  simple compact Lie groups from abelian tori `U(1)`/`T^r`, non-simple reductive products `U(2)`
  (`dim = 4 ≥ 3`, `Z(𝔲(2)) ≠ 0`), and finite groups (`ℤ_2`, `Q_8`, `A_5`).

  No sorry, no axiom, no native_decide. -/
import Aperanton.SimpleLieMatrixReduction4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.SimpleLieKillingCasimir4D

open Filter Set Topology Matrix Finset
open scoped Nat BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D

noncomputable section

/-! ## Section 1. One-Parameter Exponential Finite-Range Obstruction & Finite Matrix Subgroups -/

/-- If a skew-Hermitian matrix `X` sends a shrinking sequence of positive times into a finite
    subset `S ⊆ U(d)` under `expUnitary`, local bi-Lipschitz injectivity `exp_biLipschitz_tenth`
    forces `X = 0`. -/
lemma eq_zero_of_exp_seq_mem_finite {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    {S : Set (Matrix.unitaryGroup (Fin d) ℂ)} (hS : S.Finite)
    (hmem : ∀ n : ℕ, expUnitary ((1 / ((n + 1 : ℝ) * (10 * frobNorm X + 1))) • X)
      (skew_real_smul _ hX) ∈ S) :
    X = (0 : Matrix (Fin d) (Fin d) ℂ) := by
  by_contra hX0
  have hposX : 0 < frobNorm X := frobNorm_pos_iff.mpr hX0
  set D : ℝ := 10 * frobNorm X + 1
  have hD_pos : 0 < D := by positivity
  let t : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ) * D)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_tenth : ∀ n : ℕ, frobNorm (t n • X) ≤ 1 / 10 := by
    intro n
    rw [frobNorm_smul, abs_of_nonneg (ht_pos n).le]
    dsimp [t]
    have hden_pos : 0 < (n + 1 : ℝ) * D := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 10 * frobNorm X ≤ 1 * D := by dsimp [D]; linarith
    have h2 : 1 * D ≤ (n + 1 : ℝ) * D := mul_le_mul_of_nonneg_right hn1 hD_pos.le
    linarith
  let f : ℕ → S := fun n ↦ ⟨expUnitary (t n • X) (skew_real_smul _ hX), hmem n⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hexp_eq : NormedSpace.exp (t m • X) = NormedSpace.exp (t n • X) :=
      congrArg (fun x : S ↦ (x.1 : Matrix (Fin d) (Fin d) ℂ)) hmn
    have hlip := (exp_biLipschitz_tenth (ht_tenth m) (ht_tenth n)).1
    rw [hexp_eq, sub_self, frobNorm_zero, ← sub_smul, frobNorm_smul] at hlip
    have habs0 : |t m - t n| * frobNorm X ≤ 0 := by linarith
    have hprod_nn : 0 ≤ |t m - t n| * frobNorm X := mul_nonneg (abs_nonneg _) hposX.le
    have hprod_eq : |t m - t n| * frobNorm X = 0 := le_antisymm habs0 hprod_nn
    have htm_eq_tn : t m = t n :=
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_right hposX.ne'))
    dsimp [t] at htm_eq_tn
    have hden_eq : (m + 1 : ℝ) * D = (n + 1 : ℝ) * D :=
      inv_inj.mp (by simpa only [one_div] using htm_eq_tn)
    have hmn_real : (m : ℝ) + 1 = (n : ℝ) + 1 := mul_right_cancel₀ hD_pos.ne' hden_eq
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  haveI : Finite S := hS.to_subtype
  have hfin_nat : Finite ℕ := Finite.of_injective f hf_inj
  exact not_finite ℕ

/-- **Negative Control 3 (`finiteGroup_lieTangent_eq_bot`):**
    Every finite closed subgroup `H ≤ U(d)` has trivial von Neumann tangent Lie algebra `⊥`. -/
theorem finiteGroup_lieTangent_eq_bot {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (hFin : (H : Set (Matrix.unitaryGroup (Fin d) ℂ)).Finite) :
    lieTangent H hClosed = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  exact eq_zero_of_exp_seq_mem_finite hX.1 hFin (fun _ ↦ hX.2 _)

/-- Corollary (`finrank_lieTangent_of_finite`): every finite closed matrix subgroup has `finrank = 0`. -/
theorem finrank_lieTangent_of_finite {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (hFin : (H : Set (Matrix.unitaryGroup (Fin d) ℂ)).Finite) :
    Module.finrank ℝ (lieTangent H hClosed) = 0 := by
  rw [finiteGroup_lieTangent_eq_bot H hClosed hFin, finrank_bot]

/-! ## Section 2. Closed Normal Dichotomy, Center Pullback, & Center Finiteness on `carrierRange L` -/

lemma isClosed_subgroup_center {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    [IsTopologicalGroup H₀] [T2Space H₀] :
    IsClosed (Subgroup.center H₀ : Set H₀) := by
  have heq : (Subgroup.center H₀ : Set H₀) = ⋂ u : H₀, {z : H₀ | u * z = z * u} := by
    ext z
    simp [Subgroup.mem_center_iff]
  rw [heq]
  exact isClosed_iInter fun u ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma normal_comap_hom {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂)
    (K : Subgroup G₂) (hK : K.Normal) : (K.comap f).Normal :=
  ⟨fun n hn g ↦ by
    simp only [Subgroup.mem_comap, map_mul, map_inv]
    exact hK.conj_mem (f n) hn (f g)⟩

/-- Topological closure of any subgroup in a topological group is a closed subgroup. -/
def subgroupTopClosure {H₀ : Type*} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    (K₀ : Subgroup H₀) : Subgroup H₀ where
  carrier := closure (K₀ : Set H₀)
  one_mem' := subset_closure K₀.one_mem
  mul_mem' {x y} hx hy := by
    have hmem : (x, y) ∈ closure ((K₀ : Set H₀) ×ˢ (K₀ : Set H₀)) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    have himg := image_closure_subset_closure_image
      (continuous_mul : Continuous fun p : H₀ × H₀ ↦ p.1 * p.2) ⟨(x, y), hmem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact K₀.mul_mem ha hb
  inv_mem' {x} hx := by
    have himg := image_closure_subset_closure_image
      (continuous_inv : Continuous fun a : H₀ ↦ a⁻¹) ⟨x, hx, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨a, ha, rfl⟩
    exact K₀.inv_mem ha

lemma isClosed_subgroupTopClosure {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    [IsTopologicalGroup H₀] (K₀ : Subgroup H₀) :
    IsClosed (subgroupTopClosure K₀ : Set H₀) :=
  isClosed_closure

lemma normal_subgroupTopClosure {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    [IsTopologicalGroup H₀] (K₀ : Subgroup H₀) (hK₀ : K₀.Normal) :
    (subgroupTopClosure K₀).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hc : Continuous (fun a : H₀ ↦ g * a * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have himg := image_closure_subset_closure_image hc ⟨x, hx, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨a, ha, rfl⟩
  exact hK₀.conj_mem a ha g

lemma subgroupTopClosure_commute {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    [IsTopologicalGroup H₀] [T2Space H₀]
    (K₀ M₀ : Subgroup H₀) (hcomm : ∀ a ∈ K₀, ∀ b ∈ M₀, a * b = b * a) :
    ∀ a ∈ subgroupTopClosure K₀, ∀ b ∈ subgroupTopClosure M₀, a * b = b * a := by
  have step1 : ∀ a ∈ K₀, ∀ b ∈ subgroupTopClosure M₀, a * b = b * a := by
    intro a ha
    have hcl : IsClosed {b : H₀ | a * b = b * a} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    exact closure_minimal (fun b hb ↦ hcomm a ha b hb) hcl
  intro a ha b hb
  have hcl : IsClosed {x : H₀ | x * b = b * x} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  exact closure_minimal (fun x hx ↦ step1 x hx b hb) hcl ha

section CarrierRangeStructure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **Closed Normal Subgroup Dichotomy on `carrierRange L` (`closedNormal_dichotomy_carrierRange`):**
    Every closed normal subgroup `K ◁ carrierRange L` satisfies `K = ⊤` or
    `K ≤ Subgroup.center (carrierRange L)`. -/
theorem closedNormal_dichotomy_carrierRange
    (K : Subgroup (carrierRange L)) (hK_norm : K.Normal)
    (hK_closed : IsClosed (K : Set (carrierRange L))) :
    K = ⊤ ∨ K ≤ Subgroup.center (carrierRange L) := by
  set N : Subgroup G := K.comap (carrierOnto L)
  have hN_norm : N.Normal := normal_comap_hom (carrierOnto L) K hK_norm
  have hN_closed : IsClosed (N : Set G) := hK_closed.preimage (continuous_carrierOnto L)
  rcases L.hClosedNormal_dichotomy N hN_norm hN_closed with htop | hle
  · left
    rw [eq_top_iff]
    intro u _
    obtain ⟨g, rfl⟩ := surjective_carrierOnto L u
    have hgN : g ∈ N := by rw [htop]; trivial
    exact hgN
  · right
    intro k hk
    rw [Subgroup.mem_center_iff]
    obtain ⟨gk, rfl⟩ := surjective_carrierOnto L k
    have hgk_N : gk ∈ N := hk
    have hgk_Z : gk ∈ Subgroup.center G := hle hgk_N
    intro u
    obtain ⟨gu, rfl⟩ := surjective_carrierOnto L u
    calc carrierOnto L gu * carrierOnto L gk
        = carrierOnto L (gu * gk) := ((carrierOnto L).map_mul gu gk).symm
      _ = carrierOnto L (gk * gu) := by rw [Subgroup.mem_center_iff.mp hgk_Z gu]
      _ = carrierOnto L gk * carrierOnto L gu := (carrierOnto L).map_mul gk gu

/-- **Exact Center Pullback (`comap_center_carrierRange_eq`):**
    `(Subgroup.center (carrierRange L)).comap (carrierOnto L) = Subgroup.center G`. -/
theorem comap_center_carrierRange_eq :
    (Subgroup.center (carrierRange L)).comap (carrierOnto L) = Subgroup.center G := by
  set ZH : Subgroup (carrierRange L) := Subgroup.center (carrierRange L)
  have hZH_norm : ZH.Normal :=
    ⟨fun z hz g ↦ by
      rw [Subgroup.mem_center_iff] at hz ⊢
      intro u
      have hzg : g * z * g⁻¹ = z := by
        calc g * z * g⁻¹ = (z * g) * g⁻¹ := by rw [hz g]
          _ = z := by group
      rw [hzg]
      exact hz u⟩
  have hN_norm : (ZH.comap (carrierOnto L)).Normal :=
    normal_comap_hom (carrierOnto L) ZH hZH_norm
  have hN_closed : IsClosed ((ZH.comap (carrierOnto L) : Subgroup G) : Set G) :=
    isClosed_subgroup_center.preimage (continuous_carrierOnto L)
  have hN_ne_top : ZH.comap (carrierOnto L) ≠ ⊤ := by
    intro htop
    apply noncomm_carrierRange L
    intro u v
    obtain ⟨gv, rfl⟩ := surjective_carrierOnto L v
    have hgv : gv ∈ ZH.comap (carrierOnto L) := by rw [htop]; trivial
    exact Subgroup.mem_center_iff.mp hgv u
  have hle : ZH.comap (carrierOnto L) ≤ Subgroup.center G := by
    rcases L.hClosedNormal_dichotomy _ hN_norm hN_closed with htop | hsub
    · exact absurd htop hN_ne_top
    · exact hsub
  refine le_antisymm hle fun z hz ↦ ?_
  rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
  intro u
  obtain ⟨gu, rfl⟩ := surjective_carrierOnto L u
  calc carrierOnto L gu * carrierOnto L z
      = carrierOnto L (gu * z) := ((carrierOnto L).map_mul gu z).symm
    _ = carrierOnto L (z * gu) := by rw [Subgroup.mem_center_iff.mp hz gu]
    _ = carrierOnto L z * carrierOnto L gu := (carrierOnto L).map_mul z gu

/-- **Center Finiteness on `carrierRange L` (`finite_center_carrierRange`):**
    `Subgroup.center (carrierRange L)` is finite for every `L : IsCompactConnectedSimpleLieGroup G`. -/
theorem finite_center_carrierRange :
    (Subgroup.center (carrierRange L) : Set (carrierRange L)).Finite := by
  haveI : Finite (Subgroup.center G) := L.hCenter_finite
  have hZG_fin : (Subgroup.center G : Set G).Finite := Set.toFinite (Subgroup.center G : Set G)
  refine (hZG_fin.image (carrierOnto L)).subset fun z hz ↦ ?_
  obtain ⟨gz, rfl⟩ := surjective_carrierOnto L z
  have hgz_comap : gz ∈ (Subgroup.center (carrierRange L)).comap (carrierOnto L) := hz
  rw [comap_center_carrierRange_eq L] at hgz_comap
  exact ⟨gz, hgz_comap, rfl⟩

/-! ## Section 3. Lie-Algebra Centerlessness & Full Ideal Simplicity (`lieTangent_ideal_dichotomy`) -/

/-- The neighborhood of `1 ∈ carrierRange L` consisting of unitary exponentials of `lieTangent`. -/
def expBallCarrierRange : Set (carrierRange L) :=
  {h : carrierRange L | ∃ (P : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hP : P ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)),
    h.1 = expUnitary P hP.1}

lemma subgroup_closure_expBallCarrierRange_eq_top :
    Subgroup.closure (expBallCarrierRange L) = ⊤ := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ :=
    exists_ball_subset_exp_lieTangent (carrierRange L) (isClosed_carrierRange L)
  have hnhds : expBallCarrierRange L ∈ 𝓝 (1 : carrierRange L) := by
    set B : Set (carrierRange L) :=
      {h : carrierRange L | frobNorm ((h.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) < δ₀}
    have hB_open : IsOpen B :=
      isOpen_lt (continuous_frobNorm.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    have h1B : (1 : carrierRange L) ∈ B := by
      change frobNorm ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) < δ₀
      simpa using hδ₀_pos
    refine Filter.mem_of_superset (hB_open.mem_nhds h1B) fun h hh ↦ ?_
    obtain ⟨P, hP, _, heq⟩ := hsurj h.1 h.2 hh
    exact ⟨P, hP, heq⟩
  exact subgroup_closure_eq_top_of_mem_nhds_one hnhds

lemma carrierRange_exp_commute_of_matrix_commute
    {P Q : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hP : P ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hQ : Q ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hcomm : P * Q = Q * P) :
    (⟨expUnitary P hP.1, lieTangent_exp_one_mem hP⟩ : carrierRange L) *
      ⟨expUnitary Q hQ.1, lieTangent_exp_one_mem hQ⟩ =
    ⟨expUnitary Q hQ.1, lieTangent_exp_one_mem hQ⟩ *
      ⟨expUnitary P hP.1, lieTangent_exp_one_mem hP⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp P * NormedSpace.exp Q = NormedSpace.exp Q * NormedSpace.exp P
  have hc : Commute P Q := hcomm
  rw [← Matrix.exp_add_of_commute P Q hc, ← Matrix.exp_add_of_commute Q P hc.symm, add_comm]

/-- **Lie-Algebra Centerlessness (`lieTangent_center_eq_bot`):**
    If `X ∈ lieTangent (carrierRange L)` commutes with every `Y ∈ lieTangent (carrierRange L)`,
    then `X = 0`. -/
theorem lieTangent_center_eq_bot
    {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hcomm : ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), X * Y = Y * X) :
    X = 0 := by
  have hall_center : ∀ t : ℝ,
      (⟨expUnitary (t • X) (skew_real_smul t hX.1), hX.2 t⟩ : carrierRange L) ∈
        Subgroup.center (carrierRange L) := by
    intro t
    set ut : carrierRange L := ⟨expUnitary (t • X) (skew_real_smul t hX.1), hX.2 t⟩
    let Ct : Subgroup (carrierRange L) :=
      { carrier := {h | h * ut = ut * h}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * ut = ut * (a * b)
          rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * ut = ut * a⁻¹
          calc a⁻¹ * ut = a⁻¹ * (ut * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * ut) * a⁻¹ := by rw [← ha]
            _ = ut * a⁻¹ := by group }
    have hball_le : Subgroup.closure (expBallCarrierRange L) ≤ Ct := by
      rw [Subgroup.closure_le]
      rintro h ⟨P, hP, hh_eq⟩
      have h_eq_sub : h = ⟨expUnitary P hP.1, lieTangent_exp_one_mem hP⟩ := Subtype.ext hh_eq
      rw [h_eq_sub]
      have htX_mem : t • X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
        (lieTangent (carrierRange L) (isClosed_carrierRange L)).smul_mem t hX
      have hPtX : P * (t • X) = (t • X) * P := by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, (hcomm P hP).symm]
      exact carrierRange_exp_commute_of_matrix_commute L hP htX_mem hPtX
    rw [subgroup_closure_expBallCarrierRange_eq_top L] at hball_le
    rw [Subgroup.mem_center_iff]
    intro g
    exact hball_le (Subgroup.mem_top g)
  set S : Set (Matrix.unitaryGroup (Fin L.repDim) ℂ) :=
    Subtype.val '' (Subgroup.center (carrierRange L) : Set (carrierRange L))
  have hS_fin : S.Finite := (finite_center_carrierRange L).image Subtype.val
  refine eq_zero_of_exp_seq_mem_finite hX.1 hS_fin fun _ ↦ ?_
  exact ⟨⟨expUnitary _ (skew_real_smul _ hX.1), hX.2 _⟩, hall_center _, rfl⟩

/-- **Full Lie-Algebra Ideal Simplicity (`lieTangent_ideal_dichotomy`):**
    For every `L : IsCompactConnectedSimpleLieGroup G` and every `ℝ`-submodule
    `I ≤ lieTangent (carrierRange L)` closed under brackets with `lieTangent (carrierRange L)`,
    either `I = ⊥` or `I = lieTangent (carrierRange L)`. -/
theorem lieTangent_ideal_dichotomy
    (I : Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (hI_le : I ≤ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hI_ideal : ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ I = lieTangent (carrierRange L) (isClosed_carrierRange L) := by
  set 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  let J : Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
    { carrier := {Z | Z ∈ 𝔤 ∧ ∀ Y ∈ I, frobInner Y Z = 0}
      zero_mem' := ⟨𝔤.zero_mem, fun _ _ ↦ by simp⟩
      add_mem' := fun {Z₁ Z₂} h₁ h₂ ↦ ⟨𝔤.add_mem h₁.1 h₂.1,
        fun Y hY ↦ by rw [frobInner_add_right, h₁.2 Y hY, h₂.2 Y hY, add_zero]⟩
      smul_mem' := fun c {Z} h ↦ ⟨𝔤.smul_mem c h.1,
        fun Y hY ↦ by rw [frobInner_smul_right, h.2 Y hY, mul_zero]⟩ }
  have hJ_le : J ≤ 𝔤 := fun _ hZ ↦ hZ.1
  have hJ_ideal : ∀ X ∈ 𝔤, ∀ Z ∈ J, X * Z - Z * X ∈ J := by
    intro X hX Z hZ
    refine ⟨lieTangent_commutator_mem hX hZ.1, fun Y hY ↦ ?_⟩
    have hskewX : Xᴴ = -X := lieTangent_skew hX
    have had := frobInner_commutator_skew hskewX Y Z
    have hXY_in_I : X * Y - Y * X ∈ I := hI_ideal X hX Y hY
    have hzero : frobInner (X * Y - Y * X) Z = 0 := hZ.2 _ hXY_in_I
    linarith
  have hIJ_comm : ∀ Y ∈ I, ∀ Z ∈ J, Y * Z = Z * Y := by
    intro Y hY Z hZ
    set C := Y * Z - Z * Y
    have hC_I : C ∈ I := by
      have hZY : Z * Y - Y * Z ∈ I := hI_ideal Z hZ.1 Y hY
      have hneg : -(Z * Y - Y * Z) ∈ I := I.neg_mem hZY
      have heq : -(Z * Y - Y * Z) = C := by dsimp [C]; abel
      rwa [heq] at hneg
    have hC_J : C ∈ J := hJ_ideal Y (hI_le hY) Z hZ
    have hCC : frobInner C C = 0 := hC_J.2 C hC_I
    rw [frobInner_self_eq_frobNorm_sq] at hCC
    exact sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hCC))
  obtain ⟨eI, heI, hspanI⟩ := exists_frobOrthonormal_basis I
  have hdecomp : ∀ X ∈ 𝔤, ∃ Y ∈ I, ∃ Z ∈ J, X = Y + Z := by
    intro X hX
    set Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      linComb eI (fun i ↦ frobInner (eI i).1 X)
    have hY_I : Y ∈ I := linComb_mem eI _
    set Z : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := X - Y
    have hZ_𝔤 : Z ∈ 𝔤 := 𝔤.sub_mem hX (hI_le hY_I)
    have hZ_orth_basis : ∀ i : Fin (Module.finrank ℝ I), frobInner (eI i).1 Z = 0 := by
      intro i
      dsimp [Z, Y]
      rw [frobInner_sub_right, frobInner_orthonormal_linComb heI i, sub_self]
    have hZ_J : Z ∈ J := by
      refine ⟨hZ_𝔤, fun W hW ↦ ?_⟩
      have hW_eq : W = linComb eI (fun i ↦ frobInner (eI i).1 W) := hspanI ⟨W, hW⟩
      rw [hW_eq]
      unfold linComb
      rw [frobInner_sum_left_general]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [frobInner_smul_left, hZ_orth_basis i, mul_zero]
    exact ⟨Y, hY_I, Z, hZ_J, by dsimp [Z]; abel⟩
  set SI : Set (carrierRange L) :=
    {h | ∃ (Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (hY : Y ∈ I),
      h = ⟨expUnitary Y (lieTangent_skew (hI_le hY)), lieTangent_exp_one_mem (hI_le hY)⟩}
  set SJ : Set (carrierRange L) :=
    {h | ∃ (Z : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (hZ : Z ∈ J),
      h = ⟨expUnitary Z (lieTangent_skew (hJ_le hZ)), lieTangent_exp_one_mem (hJ_le hZ)⟩}
  set K₀ : Subgroup (carrierRange L) := Subgroup.closure SI
  set M₀ : Subgroup (carrierRange L) := Subgroup.closure SJ
  have hSI_SJ_comm : ∀ a ∈ SI, ∀ b ∈ SJ, a * b = b * a := by
    rintro a ⟨Y, hY, rfl⟩ b ⟨Z, hZ, rfl⟩
    exact carrierRange_exp_commute_of_matrix_commute L (hI_le hY) (hJ_le hZ) (hIJ_comm Y hY Z hZ)
  have hK₀_M₀_comm : ∀ a ∈ K₀, ∀ b ∈ M₀, a * b = b * a := by
    have step1 : ∀ a ∈ SI, ∀ b ∈ M₀, a * b = b * a := by
      intro a ha
      let Ca : Subgroup (carrierRange L) :=
        { carrier := {b | a * b = b * a}
          one_mem' := by simp
          mul_mem' := fun {x y} hx hy ↦ by
            change a * (x * y) = (x * y) * a
            rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
          inv_mem' := fun {x} hx ↦ by
            change a * x⁻¹ = x⁻¹ * a
            calc a * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by group
              _ = x⁻¹ * (a * x) * x⁻¹ := by rw [hx]
              _ = x⁻¹ * a := by group }
      have hle : M₀ ≤ Ca := (Subgroup.closure_le Ca).mpr fun b hb ↦ hSI_SJ_comm a ha b hb
      exact fun _ hb ↦ hle hb
    intro a ha b hb
    let Cb : Subgroup (carrierRange L) :=
      { carrier := {x | x * b = b * x}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          change (x * y) * b = b * (x * y)
          rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        inv_mem' := fun {x} hx ↦ by
          change x⁻¹ * b = b * x⁻¹
          calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
            _ = x⁻¹ * (x * b) * x⁻¹ := by rw [← hx]
            _ = b * x⁻¹ := by group }
    have hle : K₀ ≤ Cb := (Subgroup.closure_le Cb).mpr fun x hx ↦ step1 x hx b hb
    exact hle ha
  have hK₀_norm : K₀.Normal := by
    let NormK : Subgroup (carrierRange L) :=
      { carrier := {g | (∀ k ∈ K₀, g * k * g⁻¹ ∈ K₀) ∧ (∀ k ∈ K₀, g⁻¹ * k * g ∈ K₀)}
        one_mem' := ⟨fun _ hk ↦ by simpa using hk, fun _ hk ↦ by simpa using hk⟩
        mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
          ⟨fun k hk ↦ by
              have heq : (g₁ * g₂) * k * (g₁ * g₂)⁻¹ = g₁ * (g₂ * k * g₂⁻¹) * g₁⁻¹ := by group
              rw [heq]; exact h₁.1 _ (h₂.1 k hk),
            fun k hk ↦ by
              have heq : (g₁ * g₂)⁻¹ * k * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * k * g₁) * g₂ := by group
              rw [heq]; exact h₂.2 _ (h₁.2 k hk)⟩
        inv_mem' := fun hg ↦
          ⟨fun k hk ↦ by simpa using hg.2 k hk, fun k hk ↦ by simpa using hg.1 k hk⟩ }
    have hball_le : Subgroup.closure (expBallCarrierRange L) ≤ NormK := by
      rw [Subgroup.closure_le]
      rintro h ⟨P, hP, hh_eq⟩
      obtain ⟨Y, hY, Z, hZ, hP_eq⟩ := hdecomp P hP
      set uY : carrierRange L :=
        ⟨expUnitary Y (lieTangent_skew (hI_le hY)), lieTangent_exp_one_mem (hI_le hY)⟩
      set uZ : carrierRange L :=
        ⟨expUnitary Z (lieTangent_skew (hJ_le hZ)), lieTangent_exp_one_mem (hJ_le hZ)⟩
      have hh_prod : h = uY * uZ := by
        apply Subtype.ext
        rw [hh_eq]
        apply Subtype.ext
        change NormedSpace.exp P = NormedSpace.exp Y * NormedSpace.exp Z
        rw [hP_eq]
        have hc : Commute Y Z := hIJ_comm Y hY Z hZ
        exact Matrix.exp_add_of_commute Y Z hc
      have huY_K₀ : uY ∈ K₀ := Subgroup.subset_closure ⟨Y, hY, rfl⟩
      have huZ_M₀ : uZ ∈ M₀ := Subgroup.subset_closure ⟨Z, hZ, rfl⟩
      have huY_norm : uY ∈ NormK :=
        ⟨fun _ hk ↦ K₀.mul_mem (K₀.mul_mem huY_K₀ hk) (K₀.inv_mem huY_K₀),
          fun _ hk ↦ K₀.mul_mem (K₀.mul_mem (K₀.inv_mem huY_K₀) hk) huY_K₀⟩
      have huZ_norm : uZ ∈ NormK := by
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · have hc1 : k * uZ = uZ * k := hK₀_M₀_comm k hk uZ huZ_M₀
          have heq : uZ * k * uZ⁻¹ = k := by
            calc uZ * k * uZ⁻¹ = (k * uZ) * uZ⁻¹ := by rw [hc1]
              _ = k := by group
          rwa [heq]
        · have hc2 : k * uZ⁻¹ = uZ⁻¹ * k := hK₀_M₀_comm k hk uZ⁻¹ (M₀.inv_mem huZ_M₀)
          have heq : uZ⁻¹ * k * uZ = k := by
            calc uZ⁻¹ * k * uZ = (k * uZ⁻¹) * uZ := by rw [hc2]
              _ = k := by group
          rwa [heq]
      rw [hh_prod]
      exact NormK.mul_mem huY_norm huZ_norm
    rw [subgroup_closure_expBallCarrierRange_eq_top L] at hball_le
    exact ⟨fun k hk g ↦ (hball_le (Subgroup.mem_top g)).1 k hk⟩
  set K : Subgroup (carrierRange L) := subgroupTopClosure K₀
  set M : Subgroup (carrierRange L) := subgroupTopClosure M₀
  set S_cent : Set (Matrix.unitaryGroup (Fin L.repDim) ℂ) :=
    Subtype.val '' (Subgroup.center (carrierRange L) : Set (carrierRange L))
  have hS_fin : S_cent.Finite := (finite_center_carrierRange L).image Subtype.val
  rcases closedNormal_dichotomy_carrierRange L K
      (normal_subgroupTopClosure K₀ hK₀_norm) (isClosed_subgroupTopClosure K₀) with htop | hle
  · right
    refine le_antisymm hI_le fun X hX ↦ ?_
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := hdecomp X hX
    have hZ0 : Z = 0 := by
      have hall_Z : ∀ t : ℝ,
          (⟨expUnitary (t • Z) (skew_real_smul t (hJ_le hZ).1), (hJ_le hZ).2 t⟩ :
            carrierRange L) ∈ Subgroup.center (carrierRange L) := by
        intro t
        have htZ_J : t • Z ∈ J := J.smul_mem t hZ
        set ut : carrierRange L :=
          ⟨expUnitary (t • Z) (skew_real_smul t (hJ_le hZ).1), (hJ_le hZ).2 t⟩
        have hut_M₀ : ut ∈ M₀ := Subgroup.subset_closure ⟨t • Z, htZ_J, rfl⟩
        have hut_M : ut ∈ M := subset_closure hut_M₀
        rw [Subgroup.mem_center_iff]
        intro g
        have hg_K : g ∈ K := by rw [htop]; trivial
        exact subgroupTopClosure_commute K₀ M₀ hK₀_M₀_comm g hg_K ut hut_M
      refine eq_zero_of_exp_seq_mem_finite (hJ_le hZ).1 hS_fin fun _ ↦ ?_
      exact ⟨⟨expUnitary _ (skew_real_smul _ (hJ_le hZ).1), (hJ_le hZ).2 _⟩, hall_Z _, rfl⟩
    rw [hZ0, add_zero]
    exact hY
  · left
    rw [eq_bot_iff]
    intro Y hY
    rw [Submodule.mem_bot]
    have hall_Y : ∀ t : ℝ,
        (⟨expUnitary (t • Y) (skew_real_smul t (hI_le hY).1), (hI_le hY).2 t⟩ :
          carrierRange L) ∈ Subgroup.center (carrierRange L) := by
      intro t
      have htY_I : t • Y ∈ I := I.smul_mem t hY
      set vt : carrierRange L :=
        ⟨expUnitary (t • Y) (skew_real_smul t (hI_le hY).1), (hI_le hY).2 t⟩
      have hvt_K₀ : vt ∈ K₀ := Subgroup.subset_closure ⟨t • Y, htY_I, rfl⟩
      have hvt_K : vt ∈ K := subset_closure hvt_K₀
      exact hle hvt_K
    refine eq_zero_of_exp_seq_mem_finite (hI_le hY).1 hS_fin fun _ ↦ ?_
    exact ⟨⟨expUnitary _ (skew_real_smul _ (hI_le hY).1), (hI_le hY).2 _⟩, hall_Y _, rfl⟩

end CarrierRangeStructure

/-! ## Section 4. Basis-Independent Killing Form, `ad`-Invariance, & Real Schur-Killing Coercivity -/

/-- Positive-definite sign convention for the negative Killing form `-B_Kill` on `M_d(ℂ)`
    relative to a family `e : Fin k → V`:
    `killingBilinear e X Y = ∑ i : Fin k, frobInner [e_i, X] [e_i, Y]`. -/
def killingBilinear {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin k, frobInner ((e i).1 * X - X * (e i).1) ((e i).1 * Y - Y * (e i).1)

/-- Quadratic adjoint Casimir form `adjointCasimirSq e X = ∑ i : Fin k, frobNorm [e_i, X]^2`. -/
def adjointCasimirSq {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin k, frobNorm ((e i).1 * X - X * (e i).1) ^ 2

/-- Real matrix of `ad(X)` in a family `e : Fin k → V`:
    `adMat e X i j = frobInner (e i).1 [X, (e j).1]`. -/
def adMat {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j ↦ frobInner (e i).1 (X * (e j).1 - (e j).1 * X)

lemma killingBilinear_self_eq_adjointCasimirSq {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X : Matrix (Fin d) (Fin d) ℂ) :
    killingBilinear e X X = adjointCasimirSq e X := by
  unfold killingBilinear adjointCasimirSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact frobInner_self_eq_frobNorm_sq _

lemma adjointCasimirSq_nonneg {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ adjointCasimirSq e X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma killingBilinear_symm {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    killingBilinear e X Y = killingBilinear e Y X := by
  unfold killingBilinear
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact frobInner_symm _ _

lemma killingBilinear_add_left {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X₁ X₂ Y : Matrix (Fin d) (Fin d) ℂ) :
    killingBilinear e (X₁ + X₂) Y = killingBilinear e X₁ Y + killingBilinear e X₂ Y := by
  unfold killingBilinear
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (e i).1 * (X₁ + X₂) - (X₁ + X₂) * (e i).1 =
      ((e i).1 * X₁ - X₁ * (e i).1) + ((e i).1 * X₂ - X₂ * (e i).1) := by
    noncomm_ring
  rw [heq, frobInner_add_left]

lemma killingBilinear_smul_left {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (c : ℝ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    killingBilinear e (c • X) Y = c * killingBilinear e X Y := by
  unfold killingBilinear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (e i).1 * (c • X) - (c • X) * (e i).1 = c • ((e i).1 * X - X * (e i).1) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  rw [heq, frobInner_smul_left]

lemma frobInner_parseval {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (hspan : ∀ w : V, w.1 = linComb e (fun j ↦ frobInner (e j).1 w.1))
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ V) (B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A B = ∑ j : Fin k, frobInner (e j).1 A * frobInner (e j).1 B := by
  have hA_eq : A = linComb e (fun j ↦ frobInner (e j).1 A) := hspan ⟨A, hA⟩
  nth_rw 1 [hA_eq]
  unfold linComb
  rw [frobInner_sum_left_general]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact frobInner_smul_left _ _ _

lemma frobInner_commutator_swap_basis {d : ℕ} {X E₁ E₂ : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) :
    frobInner E₂ (E₁ * X - X * E₁) = -frobInner E₁ (E₂ * X - X * E₂) := by
  have had := frobInner_commutator_skew hX E₂ E₁
  have h1 : E₁ * X - X * E₁ = -(X * E₁ - E₁ * X) := by abel
  have h2 : E₂ * X - X * E₂ = -(X * E₂ - E₂ * X) := by abel
  have hn1 : frobInner E₂ (-(X * E₁ - E₁ * X)) = -frobInner E₂ (X * E₁ - E₁ * X) := by
    have := frobInner_smul_right E₂ (X * E₁ - E₁ * X) (-1)
    simpa using this
  have hn2 : frobInner E₁ (-(X * E₂ - E₂ * X)) = -frobInner E₁ (X * E₂ - E₂ * X) := by
    have := frobInner_smul_right E₁ (X * E₂ - E₂ * X) (-1)
    simpa using this
  rw [h1, h2, hn1, hn2, frobInner_symm E₁ (X * E₂ - E₂ * X)]
  linarith

/-- **Basis Independence of `killingBilinear` (`killingBilinear_basis_indep`):**
    On any bracket-closed skew-Hermitian submodule `V ≤ M_d(ℂ)`, `killingBilinear e X Y`
    takes the exact same value on every Frobenius orthonormal spanning basis `e` of `V`. -/
theorem killingBilinear_basis_indep {d k₁ k₂ : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hV_skew : ∀ W ∈ V, Wᴴ = -W)
    (hV_brack : ∀ A ∈ V, ∀ B ∈ V, A * B - B * A ∈ V)
    (e₁ : Fin k₁ → V) (hspan₁ : ∀ w : V, w.1 = linComb e₁ (fun i ↦ frobInner (e₁ i).1 w.1))
    (e₂ : Fin k₂ → V) (hspan₂ : ∀ w : V, w.1 = linComb e₂ (fun j ↦ frobInner (e₂ j).1 w.1))
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ V) (hY : Y ∈ V) :
    killingBilinear e₁ X Y = killingBilinear e₂ X Y := by
  unfold killingBilinear
  have hstep1 : (∑ i : Fin k₁,
      frobInner ((e₁ i).1 * X - X * (e₁ i).1) ((e₁ i).1 * Y - Y * (e₁ i).1)) =
      ∑ i : Fin k₁, ∑ j : Fin k₂,
        frobInner (e₂ j).1 ((e₁ i).1 * X - X * (e₁ i).1) *
          frobInner (e₂ j).1 ((e₁ i).1 * Y - Y * (e₁ i).1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact frobInner_parseval hspan₂ (hV_brack (e₁ i).1 (e₁ i).2 X hX) _
  have hstep2 : (∑ i : Fin k₁, ∑ j : Fin k₂,
      frobInner (e₂ j).1 ((e₁ i).1 * X - X * (e₁ i).1) *
        frobInner (e₂ j).1 ((e₁ i).1 * Y - Y * (e₁ i).1)) =
      ∑ j : Fin k₂, ∑ i : Fin k₁,
        frobInner (e₁ i).1 ((e₂ j).1 * X - X * (e₂ j).1) *
          frobInner (e₁ i).1 ((e₂ j).1 * Y - Y * (e₂ j).1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobInner_commutator_swap_basis (hV_skew X hX),
      frobInner_commutator_swap_basis (hV_skew Y hY)]
    ring
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (frobInner_parseval hspan₁ (hV_brack (e₂ j).1 (e₂ j).2 X hX) _).symm

lemma killingBilinear_eq_neg_trace_adMat {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hV_skew : ∀ W ∈ V, Wᴴ = -W)
    (hV_brack : ∀ A ∈ V, ∀ B ∈ V, A * B - B * A ∈ V)
    (e : Fin k → V) (hspan : ∀ w : V, w.1 = linComb e (fun j ↦ frobInner (e j).1 w.1))
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ V) :
    killingBilinear e X Y = -Matrix.trace (adMat e X * adMat e Y) := by
  unfold killingBilinear Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_parseval hspan (hV_brack (e i).1 (e i).2 X hX)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold adMat
  have h1 : frobInner (e j).1 ((e i).1 * X - X * (e i).1) =
      frobInner (e i).1 (X * (e j).1 - (e j).1 * X) := by
    have had := frobInner_commutator_skew (hV_skew X hX) (e i).1 (e j).1
    have heq : (e i).1 * X - X * (e i).1 = (-1 : ℝ) • (X * (e i).1 - (e i).1 * X) := by simp
    rw [heq, frobInner_smul_right, ← frobInner_symm (X * (e i).1 - (e i).1 * X) (e j).1]
    linarith
  have h2 : frobInner (e j).1 ((e i).1 * Y - Y * (e i).1) =
      -frobInner (e j).1 (Y * (e i).1 - (e i).1 * Y) := by
    have heq : (e i).1 * Y - Y * (e i).1 = (-1 : ℝ) • (Y * (e i).1 - (e i).1 * Y) := by simp
    rw [heq, frobInner_smul_right]
    ring
  rw [h1, h2]
  ring

lemma adMat_commutator {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hV_skew : ∀ W ∈ V, Wᴴ = -W)
    (hV_brack : ∀ A ∈ V, ∀ B ∈ V, A * B - B * A ∈ V)
    (e : Fin k → V) (hspan : ∀ w : V, w.1 = linComb e (fun j ↦ frobInner (e j).1 w.1))
    {Z X : Matrix (Fin d) (Fin d) ℂ} (hZ : Z ∈ V) (hX : X ∈ V) :
    adMat e (Z * X - X * Z) = adMat e Z * adMat e X - adMat e X * adMat e Z := by
  have hmul : ∀ {A B : Matrix (Fin d) (Fin d) ℂ}, A ∈ V → B ∈ V → ∀ i l : Fin k,
      (adMat e A * adMat e B) i l =
        frobInner (e i).1 (A * (B * (e l).1 - (e l).1 * B) - (B * (e l).1 - (e l).1 * B) * A) := by
    intro A B hA _ i l
    simp only [Matrix.mul_apply, adMat]
    have hswap : ∀ j : Fin k,
        frobInner (e i).1 (A * (e j).1 - (e j).1 * A) =
          frobInner (e j).1 ((e i).1 * A - A * (e i).1) := by
      intro j
      have had := frobInner_commutator_skew (hV_skew A hA) (e i).1 (e j).1
      have heq : (e i).1 * A - A * (e i).1 = (-1 : ℝ) • (A * (e i).1 - (e i).1 * A) := by simp
      rw [heq, frobInner_smul_right, ← frobInner_symm (A * (e i).1 - (e i).1 * A) (e j).1]
      linarith
    simp_rw [hswap]
    rw [← frobInner_parseval hspan (hV_brack (e i).1 (e i).2 A hA)]
    have had := frobInner_commutator_skew (hV_skew A hA) (e i).1 (B * (e l).1 - (e l).1 * B)
    have heq : (e i).1 * A - A * (e i).1 = (-1 : ℝ) • (A * (e i).1 - (e i).1 * A) := by simp
    rw [heq, frobInner_smul_left]
    linarith
  ext i l
  simp only [Matrix.sub_apply, hmul hZ hX i l, hmul hX hZ i l]
  rw [← frobInner_sub_right]
  unfold adMat
  congr 1
  noncomm_ring

/-- **Exact `ad`-Invariance of `killingBilinear` (`killingBilinear_ad_invariant`):**
    On any bracket-closed skew-Hermitian submodule `V ≤ M_d(ℂ)` with Frobenius orthonormal
    spanning basis `e`, `killingBilinear e [Z, X] Y + killingBilinear e X [Z, Y] = 0`. -/
theorem killingBilinear_ad_invariant {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hV_skew : ∀ W ∈ V, Wᴴ = -W)
    (hV_brack : ∀ A ∈ V, ∀ B ∈ V, A * B - B * A ∈ V)
    (e : Fin k → V) (hspan : ∀ w : V, w.1 = linComb e (fun j ↦ frobInner (e j).1 w.1))
    {Z X Y : Matrix (Fin d) (Fin d) ℂ} (hZ : Z ∈ V) (hX : X ∈ V) (hY : Y ∈ V) :
    killingBilinear e (Z * X - X * Z) Y + killingBilinear e X (Z * Y - Y * Z) = 0 := by
  rw [killingBilinear_eq_neg_trace_adMat hV_skew hV_brack e hspan (hV_brack Z hZ X hX),
    killingBilinear_eq_neg_trace_adMat hV_skew hV_brack e hspan hX,
    adMat_commutator hV_skew hV_brack e hspan hZ hX,
    adMat_commutator hV_skew hV_brack e hspan hZ hY]
  set MZ := adMat e Z
  set MX := adMat e X
  set MY := adMat e Y
  have hid : (MZ * MX - MX * MZ) * MY + MX * (MZ * MY - MY * MZ) =
      MZ * (MX * MY) - (MX * MY) * MZ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc MZ MX MY,
      Matrix.mul_assoc MX MZ MY, Matrix.mul_assoc MX MY MZ]
    abel
  have htr : Matrix.trace ((MZ * MX - MX * MZ) * MY) +
      Matrix.trace (MX * (MZ * MY - MY * MZ)) = 0 := by
    rw [← Matrix.trace_add, hid, Matrix.trace_sub, Matrix.trace_mul_comm MZ (MX * MY), sub_self]
  linarith

section SchurKilling

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **Real Rayleigh-Quotient Schur Uniqueness (`adInvariant_bilinear_schur_unique`):**
    Every symmetric `ad`-invariant `ℝ`-bilinear form `B` on `lieTangent (carrierRange L)` is a
    real scalar multiple `B X Y = κ * frobInner X Y` of the Frobenius inner product. -/
theorem adInvariant_bilinear_schur_unique
    (B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ → ℝ)
    (hB_symm : ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), B X Y = B Y X)
    (hB_add_left : ∀ X₁ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ X₂ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      B (X₁ + X₂) Y = B X₁ Y + B X₂ Y)
    (hB_smul_left : ∀ (c : ℝ),
      ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      B (c • X) Y = c * B X Y)
    (hB_ad : ∀ Z ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      B (Z * X - X * Z) Y + B X (Z * Y - Y * Z) = 0) :
    ∃ κ : ℝ, ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      B X Y = κ * frobInner X Y := by
  set 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  have hB_add_right : ∀ X ∈ 𝔤, ∀ Y₁ ∈ 𝔤, ∀ Y₂ ∈ 𝔤, B X (Y₁ + Y₂) = B X Y₁ + B X Y₂ := by
    intro X hX Y₁ hY₁ Y₂ hY₂
    rw [hB_symm X hX (Y₁ + Y₂) (𝔤.add_mem hY₁ hY₂), hB_add_left Y₁ hY₁ Y₂ hY₂ X hX,
      hB_symm Y₁ hY₁ X hX, hB_symm Y₂ hY₂ X hX]
  have hB_smul_right : ∀ X ∈ 𝔤, ∀ (c : ℝ), ∀ Y ∈ 𝔤, B X (c • Y) = c * B X Y := by
    intro X hX c Y hY
    rw [hB_symm X hX (c • Y) (𝔤.smul_mem c hY), hB_smul_left c Y hY X hX, hB_symm Y hY X hX]
  have hB_zero_left : ∀ Y ∈ 𝔤, B 0 Y = 0 := by
    intro Y hY
    have h := hB_smul_left 0 0 𝔤.zero_mem Y hY
    simpa using h
  have hB_zero_right : ∀ X ∈ 𝔤, B X 0 = 0 := by
    intro X hX
    rw [hB_symm X hX 0 𝔤.zero_mem, hB_zero_left X hX]
  obtain ⟨e, he, hspan⟩ := exists_frobOrthonormal_basis 𝔤
  have hB_linComb_right : ∀ (w : Fin (Module.finrank ℝ 𝔤) → ℝ)
      (X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      X ∈ 𝔤 → B X (linComb e w) = ∑ i : Fin (Module.finrank ℝ 𝔤), w i * B X (e i).1 := by
    intro w X hX
    unfold linComb
    have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ 𝔤))),
        B X (∑ i ∈ s, w i • (e i).1) = ∑ i ∈ s, w i * B X (e i).1 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hB_zero_right X hX]
      | insert a s ha ih =>
        have hmem_s : (∑ i ∈ s, w i • (e i).1) ∈ 𝔤 :=
          𝔤.sum_mem fun i _ ↦ 𝔤.smul_mem (w i) (e i).2
        rw [Finset.sum_insert ha, hB_add_right X hX _ (𝔤.smul_mem (w a) (e a).2) _ hmem_s,
          hB_smul_right X hX (w a) (e a).1 (e a).2, ih, Finset.sum_insert ha]
    exact hsum Finset.univ
  have hm3 : 3 ≤ Module.finrank ℝ 𝔤 := three_le_finrank_lieTangent L
  let i₀ : Fin (Module.finrank ℝ 𝔤) := ⟨0, by omega⟩
  let T_B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    fun X ↦ linComb e (fun i ↦ B X (e i).1)
  have hTB_mem : ∀ X, T_B X ∈ 𝔤 := fun X ↦ linComb_mem e _
  have hTB_inner : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, frobInner (T_B X) Y = B X Y := by
    intro X hX Y hY
    have hY_eq : Y = linComb e (fun i ↦ frobInner (e i).1 Y) := hspan ⟨Y, hY⟩
    have h1 : frobInner (T_B X) Y = ∑ i : Fin (Module.finrank ℝ 𝔤), B X (e i).1 * frobInner (e i).1 Y := by
      dsimp [T_B]
      unfold linComb
      rw [frobInner_sum_left_general]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact frobInner_smul_left _ _ _
    have h2 : B X Y = ∑ i : Fin (Module.finrank ℝ 𝔤), B X (e i).1 * frobInner (e i).1 Y := by
      calc B X Y = B X (linComb e (fun i ↦ frobInner (e i).1 Y)) := by rw [← hY_eq]
        _ = ∑ i : Fin (Module.finrank ℝ 𝔤), frobInner (e i).1 Y * B X (e i).1 :=
            hB_linComb_right _ X hX
        _ = ∑ i : Fin (Module.finrank ℝ 𝔤), B X (e i).1 * frobInner (e i).1 Y :=
            Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1, h2]
  have hTB_add : ∀ X₁ ∈ 𝔤, ∀ X₂ ∈ 𝔤, T_B (X₁ + X₂) = T_B X₁ + T_B X₂ := by
    intro X₁ hX₁ X₂ hX₂
    dsimp [T_B]
    unfold linComb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [hB_add_left X₁ hX₁ X₂ hX₂ (e i).1 (e i).2, add_smul]
  have hTB_smul : ∀ (c : ℝ), ∀ X ∈ 𝔤, T_B (c • X) = c • T_B X := by
    intro c X hX
    dsimp [T_B]
    unfold linComb
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [hB_smul_left c X hX (e i).1 (e i).2, smul_smul]
  let Q : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → ℝ :=
    fun X ↦ ∑ i : Fin (Module.finrank ℝ 𝔤), ∑ j : Fin (Module.finrank ℝ 𝔤),
      frobInner (e i).1 X * frobInner (e j).1 X * B (e i).1 (e j).1
  have hQ_cont : Continuous Q := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_frobInner_pair (continuous_const (y := (e i).1)) continuous_id).mul
      (continuous_frobInner_pair (continuous_const (y := (e j).1)) continuous_id)).mul
      continuous_const
  have hQ_eq : ∀ X ∈ 𝔤, Q X = B X X := by
    intro X hX
    have hX_eq : X = linComb e (fun i ↦ frobInner (e i).1 X) := hspan ⟨X, hX⟩
    rw [← hTB_inner X hX X hX]
    dsimp [T_B, Q]
    unfold linComb
    rw [frobInner_sum_left_general]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobInner_smul_left]
    dsimp only
    have hBX : B X (e i).1 = ∑ j : Fin (Module.finrank ℝ 𝔤),
        frobInner (e j).1 X * B (e i).1 (e j).1 := by
      calc B X (e i).1 = B (e i).1 X := hB_symm X hX (e i).1 (e i).2
        _ = B (e i).1 (linComb e (fun j ↦ frobInner (e j).1 X)) := by rw [← hX_eq]
        _ = ∑ j : Fin (Module.finrank ℝ 𝔤), frobInner (e j).1 X * B (e i).1 (e j).1 :=
            hB_linComb_right _ (e i).1 (e i).2
    rw [hBX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  set S_𝔤 : Set (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
    (𝔤 : Set _) ∩ {X | frobNorm X = 1}
  have hS_comp : IsCompact S_𝔤 := by
    have hcl : IsClosed S_𝔤 :=
      (isClosed_lieTangent (carrierRange L) (isClosed_carrierRange L)).inter
        (isClosed_eq continuous_frobNorm continuous_const)
    refine (isCompact_frob_closedBall 0 1).of_isClosed_subset hcl fun X hX ↦ ?_
    change frobNorm (X - 0) ≤ 1
    rw [sub_zero, hX.2]
  have he₀_mem : (e i₀).1 ∈ S_𝔤 := ⟨(e i₀).2, he.1 i₀⟩
  obtain ⟨X₀, hX₀S, hminS⟩ := hS_comp.exists_isMinOn ⟨(e i₀).1, he₀_mem⟩ hQ_cont.continuousOn
  set κ : ℝ := B X₀ X₀
  let A_op : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    fun X ↦ T_B X - κ • X
  have hA_mem : ∀ X ∈ 𝔤, A_op X ∈ 𝔤 := fun X hX ↦ 𝔤.sub_mem (hTB_mem X) (𝔤.smul_mem κ hX)
  have hA_inner : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, frobInner (A_op X) Y = B X Y - κ * frobInner X Y := by
    intro X hX Y hY
    dsimp [A_op]
    rw [frobInner_sub_left, hTB_inner X hX Y hY, frobInner_smul_left]
  have hA_symm : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, frobInner (A_op X) Y = frobInner X (A_op Y) := by
    intro X hX Y hY
    rw [frobInner_symm X (A_op Y), hA_inner X hX Y hY, hA_inner Y hY X hX,
      hB_symm X hX Y hY, frobInner_symm X Y]
  have hA_add : ∀ X₁ ∈ 𝔤, ∀ X₂ ∈ 𝔤, A_op (X₁ + X₂) = A_op X₁ + A_op X₂ := by
    intro X₁ hX₁ X₂ hX₂
    dsimp [A_op]
    rw [hTB_add X₁ hX₁ X₂ hX₂, smul_add]
    abel
  have hA_smul : ∀ (c : ℝ), ∀ X ∈ 𝔤, A_op (c • X) = c • A_op X := by
    intro c X hX
    dsimp [A_op]
    rw [hTB_smul c X hX, smul_comm κ c X, smul_sub]
  have hA_nonneg : ∀ W ∈ 𝔤, 0 ≤ frobInner (A_op W) W := by
    intro W hW
    rw [hA_inner W hW W hW]
    by_cases hW0 : W = 0
    · subst hW0
      rw [hB_zero_left 0 𝔤.zero_mem, frobInner_zero_left, mul_zero, sub_zero]
    · have hpos : 0 < frobNorm W := frobNorm_pos_iff.mpr hW0
      set U : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (frobNorm W)⁻¹ • W
      have hU_mem : U ∈ S_𝔤 := by
        refine ⟨𝔤.smul_mem _ hW, ?_⟩
        dsimp [U]
        rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hle : Q X₀ ≤ Q U := hminS hU_mem
      rw [hQ_eq X₀ hX₀S.1, hQ_eq U hU_mem.1] at hle
      have hBU : B U U = (frobNorm W)⁻¹ ^ 2 * B W W := by
        dsimp [U]
        rw [hB_smul_left _ W hW _ hU_mem.1, hB_smul_right W hW _ W hW]
        ring
      rw [hBU] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (frobNorm W))
      have hcancel : ((frobNorm W)⁻¹ ^ 2 * B W W) * frobNorm W ^ 2 = B W W := by
        field_simp [hpos.ne']
      rw [hcancel, ← frobInner_self_eq_frobNorm_sq] at hmul
      dsimp [κ]
      linarith
  have hAX₀_X₀ : frobInner (A_op X₀) X₀ = 0 := by
    rw [hA_inner X₀ hX₀S.1 X₀ hX₀S.1, frobInner_self_eq_frobNorm_sq, hX₀S.2]
    dsimp [κ]
    ring
  have hAX₀_zero : A_op X₀ = 0 := by
    set R₀ := A_op X₀
    have hR₀_mem : R₀ ∈ 𝔤 := hA_mem X₀ hX₀S.1
    set S : ℝ := frobInner R₀ R₀
    set D : ℝ := frobInner (A_op R₀) R₀
    have hD_nn : 0 ≤ D := hA_nonneg R₀ hR₀_mem
    have hD1_pos : 0 < D + 1 := by linarith
    set t : ℝ := -S / (D + 1)
    have hWt_mem : X₀ + t • R₀ ∈ 𝔤 := 𝔤.add_mem hX₀S.1 (𝔤.smul_mem t hR₀_mem)
    have hquad_nn : 0 ≤ frobInner (A_op (X₀ + t • R₀)) (X₀ + t • R₀) := hA_nonneg _ hWt_mem
    have hexp : frobInner (A_op (X₀ + t • R₀)) (X₀ + t • R₀) = 2 * t * S + t ^ 2 * D := by
      rw [hA_add X₀ hX₀S.1 (t • R₀) (𝔤.smul_mem t hR₀_mem), hA_smul t R₀ hR₀_mem,
        frobInner_add_left, frobInner_add_right, frobInner_add_right,
        frobInner_smul_right, frobInner_smul_left, frobInner_smul_left, frobInner_smul_right]
      have hsym : frobInner (A_op R₀) X₀ = S := by
        rw [hA_symm R₀ hR₀_mem X₀ hX₀S.1, frobInner_symm]
      dsimp [R₀] at hAX₀_X₀ ⊢
      rw [hAX₀_X₀, hsym]
      dsimp [S, D]
      ring
    rw [hexp] at hquad_nn
    have hmul := mul_nonneg hquad_nn (sq_nonneg (D + 1))
    have hid : (2 * t * S + t ^ 2 * D) * (D + 1) ^ 2 = -(S ^ 2 * (D + 2)) := by
      dsimp [t]
      field_simp [hD1_pos.ne']
      ring
    rw [hid] at hmul
    have hS0 : S = 0 := by nlinarith [sq_nonneg S]
    dsimp [S] at hS0
    rw [frobInner_self_eq_frobNorm_sq] at hS0
    exact frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hS0)
  let I : Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
    { carrier := {Y | Y ∈ 𝔤 ∧ A_op Y = 0}
      zero_mem' := ⟨𝔤.zero_mem, by
        have h0 := hA_smul 0 0 𝔤.zero_mem
        simpa using h0⟩
      add_mem' := fun {Y₁ Y₂} h₁ h₂ ↦ ⟨𝔤.add_mem h₁.1 h₂.1, by
        rw [hA_add Y₁ h₁.1 Y₂ h₂.1, h₁.2, h₂.2, add_zero]⟩
      smul_mem' := fun c {Y} h ↦ ⟨𝔤.smul_mem c h.1, by
        rw [hA_smul c Y h.1, h.2, smul_zero]⟩ }
  have hI_le : I ≤ 𝔤 := fun _ h ↦ h.1
  have hI_ideal : ∀ Z ∈ 𝔤, ∀ Y ∈ I, Z * Y - Y * Z ∈ I := by
    intro Z hZ Y hY
    have hZY_𝔤 : Z * Y - Y * Z ∈ 𝔤 := lieTangent_commutator_mem hZ hY.1
    refine ⟨hZY_𝔤, ?_⟩
    set W₀ := A_op (Z * Y - Y * Z)
    have hW₀_𝔤 : W₀ ∈ 𝔤 := hA_mem _ hZY_𝔤
    have horth : ∀ W ∈ 𝔤, frobInner W₀ W = 0 := by
      intro W hW
      dsimp [W₀]
      rw [hA_inner _ hZY_𝔤 W hW]
      have hZW_𝔤 : Z * W - W * Z ∈ 𝔤 := lieTangent_commutator_mem hZ hW
      have hAY_ZW : frobInner (A_op Y) (Z * W - W * Z) = 0 := by
        rw [hY.2, frobInner_zero_left]
      rw [hA_inner Y hY.1 _ hZW_𝔤] at hAY_ZW
      have hadB := hB_ad Z hZ Y hY.1 W hW
      have hadF := frobInner_commutator_skew (lieTangent_skew hZ) Y W
      linear_combination hadB - κ * hadF - hAY_ZW
    have hself := horth W₀ hW₀_𝔤
    rw [frobInner_self_eq_frobNorm_sq] at hself
    exact frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hself)
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hX₀_I : X₀ ∈ I := ⟨hX₀S.1, hAX₀_zero⟩
    rw [hbot, Submodule.mem_bot] at hX₀_I
    have hn : frobNorm X₀ = 1 := hX₀S.2
    rw [hX₀_I, frobNorm_zero] at hn
    norm_num at hn
  have hI_eq : I = 𝔤 :=
    (lieTangent_ideal_dichotomy L I hI_le hI_ideal).resolve_left hI_ne_bot
  refine ⟨κ, fun X hX Y hY ↦ ?_⟩
  have hX_I : X ∈ I := by rwa [hI_eq]
  have hAX_Y : frobInner (A_op X) Y = 0 := by
    rw [hX_I.2, frobInner_zero_left]
  rw [hA_inner X hX Y hY] at hAX_Y
  linarith

/-- Canonical Frobenius orthonormal basis of `lieTangent (carrierRange L)`. -/
def canonicalLieBasis :
    Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
      lieTangent (carrierRange L) (isClosed_carrierRange L) :=
  Classical.choose
    (exists_frobOrthonormal_basis (lieTangent (carrierRange L) (isClosed_carrierRange L)))

lemma isFrobOrthonormal_canonicalLieBasis :
    IsFrobOrthonormal (canonicalLieBasis L) :=
  (Classical.choose_spec
    (exists_frobOrthonormal_basis (lieTangent (carrierRange L) (isClosed_carrierRange L)))).1

lemma span_canonicalLieBasis :
    ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb (canonicalLieBasis L) (fun i ↦ frobInner (canonicalLieBasis L i).1 w.1) :=
  (Classical.choose_spec
    (exists_frobOrthonormal_basis (lieTangent (carrierRange L) (isClosed_carrierRange L)))).2

lemma exists_killingRatio :
    ∃ κ : ℝ, ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      killingBilinear (canonicalLieBasis L) X Y = κ * frobInner X Y :=
  adInvariant_bilinear_schur_unique L (killingBilinear (canonicalLieBasis L))
    (fun X _ Y _ ↦ killingBilinear_symm (canonicalLieBasis L) X Y)
    (fun X₁ _ X₂ _ Y _ ↦ killingBilinear_add_left (canonicalLieBasis L) X₁ X₂ Y)
    (fun c X _ Y _ ↦ killingBilinear_smul_left (canonicalLieBasis L) c X Y)
    (fun _ hZ _ hX _ hY ↦ killingBilinear_ad_invariant
      (fun _ hW ↦ lieTangent_skew hW) (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB)
      (canonicalLieBasis L) (span_canonicalLieBasis L) hZ hX hY)

/-- Canonical group-representation Killing-to-Frobenius ratio `killingRatio L > 0`
    satisfying `-B_Kill(X, Y) = killingRatio L * frobInner X Y` across all `X, Y ∈ 𝔤`. -/
def killingRatio : ℝ :=
  Classical.choose (exists_killingRatio L)

/-- **Exact Killing Proportionality (`killingBilinear_eq_killingRatio`):**
    For every Frobenius orthonormal spanning basis `e` of `lieTangent (carrierRange L)`,
    `killingBilinear e X Y = killingRatio L * frobInner X Y` on `lieTangent (carrierRange L)`. -/
theorem killingBilinear_eq_killingRatio
    {k : ℕ} (e : Fin k → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hspan : ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hY : Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    killingBilinear e X Y = killingRatio L * frobInner X Y := by
  rw [killingBilinear_basis_indep (fun _ hW ↦ lieTangent_skew hW)
    (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB)
    e hspan (canonicalLieBasis L) (span_canonicalLieBasis L) hX hY]
  exact Classical.choose_spec (exists_killingRatio L) X hX Y hY

/-- **Exact Quadratic Casimir Proportionality (`adjointCasimirSq_eq_killingRatio`):**
    For every Frobenius orthonormal spanning basis `e` of `lieTangent (carrierRange L)`,
    `adjointCasimirSq e X = killingRatio L * frobNorm X ^ 2` for all `X ∈ lieTangent (carrierRange L)`. -/
theorem adjointCasimirSq_eq_killingRatio
    {k : ℕ} (e : Fin k → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hspan : ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    adjointCasimirSq e X = killingRatio L * frobNorm X ^ 2 := by
  rw [← killingBilinear_self_eq_adjointCasimirSq, killingBilinear_eq_killingRatio L e hspan hX hX,
    frobInner_self_eq_frobNorm_sq]

/-- **Strict Positivity of the Killing Ratio (`killingRatio_pos`):**
    `0 < killingRatio L` for every `L : IsCompactConnectedSimpleLieGroup G`. -/
theorem killingRatio_pos :
    0 < killingRatio L := by
  set 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  set e := canonicalLieBasis L
  have he : IsFrobOrthonormal e := isFrobOrthonormal_canonicalLieBasis L
  have hm3 : 3 ≤ Module.finrank ℝ 𝔤 := three_le_finrank_lieTangent L
  let i₀ : Fin (Module.finrank ℝ 𝔤) := ⟨0, by omega⟩
  set X₀ := (e i₀).1
  have hX₀_mem : X₀ ∈ 𝔤 := (e i₀).2
  have hX₀_norm : frobNorm X₀ = 1 := he.1 i₀
  have hcas_eq : adjointCasimirSq e X₀ = killingRatio L := by
    have h := adjointCasimirSq_eq_killingRatio L e (span_canonicalLieBasis L) hX₀_mem
    rw [hX₀_norm, one_pow, mul_one] at h
    exact h
  have hnn : 0 ≤ killingRatio L := by
    rw [← hcas_eq]
    exact adjointCasimirSq_nonneg e X₀
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hcas0 : adjointCasimirSq e X₀ = 0 := by rw [hcas_eq, ← hzero]
  unfold adjointCasimirSq at hcas0
  have hall_sq0 : ∀ i : Fin (Module.finrank ℝ 𝔤), frobNorm ((e i).1 * X₀ - X₀ * (e i).1) ^ 2 = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hcas0 i (Finset.mem_univ i)
  have hcomm_basis : ∀ i : Fin (Module.finrank ℝ 𝔤), X₀ * (e i).1 = (e i).1 * X₀ := by
    intro i
    exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp (hall_sq0 i)))).symm
  have hcomm_all : ∀ Y ∈ 𝔤, X₀ * Y = Y * X₀ := by
    intro Y hY
    have hY_eq : Y = linComb e (fun i ↦ frobInner (e i).1 Y) := span_canonicalLieBasis L ⟨Y, hY⟩
    rw [hY_eq]
    unfold linComb
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hcomm_basis i]
  have hX₀_zero : X₀ = 0 := lieTangent_center_eq_bot L hX₀_mem hcomm_all
  rw [hX₀_zero, frobNorm_zero] at hX₀_norm
  norm_num at hX₀_norm

/-- **Explicit Dimensional Upper Bound on `killingRatio` (`killingRatio_le`):**
    `killingRatio L ≤ 4 * (Module.finrank ℝ (lieTangent (carrierRange L)) : ℝ)`. -/
theorem killingRatio_le :
    killingRatio L ≤
      4 * (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ) := by
  set 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  set e := canonicalLieBasis L
  have he : IsFrobOrthonormal e := isFrobOrthonormal_canonicalLieBasis L
  have hm3 : 3 ≤ Module.finrank ℝ 𝔤 := three_le_finrank_lieTangent L
  let i₀ : Fin (Module.finrank ℝ 𝔤) := ⟨0, by omega⟩
  set X₀ := (e i₀).1
  have hX₀_norm : frobNorm X₀ = 1 := he.1 i₀
  have hcas_eq : adjointCasimirSq e X₀ = killingRatio L := by
    have h := adjointCasimirSq_eq_killingRatio L e (span_canonicalLieBasis L) (e i₀).2
    rw [hX₀_norm, one_pow, mul_one] at h
    exact h
  rw [← hcas_eq]
  unfold adjointCasimirSq
  calc ∑ i : Fin (Module.finrank ℝ 𝔤), frobNorm ((e i).1 * X₀ - X₀ * (e i).1) ^ 2
      ≤ ∑ _i : Fin (Module.finrank ℝ 𝔤), (4 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : frobNorm ((e i).1 * X₀ - X₀ * (e i).1) ≤ 2 := by
          have hs := frobNorm_sub_le ((e i).1 * X₀) (X₀ * (e i).1)
          have hm1 := frobNorm_mul_le (e i).1 X₀
          have hm2 := frobNorm_mul_le X₀ (e i).1
          rw [he.1 i, hX₀_norm, mul_one] at hm1 hm2
          linarith
        have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
        linarith
    _ = 4 * (Module.finrank ℝ 𝔤 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Uniform Adjoint Casimir Coercivity (`killingCasimir_coercive`):**
    `killingRatio L > 0` uniformly lower-bounds `adjointCasimirSq e X` on `lieTangent (carrierRange L)`. -/
theorem killingCasimir_coercive
    {k : ℕ} (e : Fin k → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hspan : ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) :
    0 < killingRatio L ∧
      ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
        killingRatio L * frobNorm X ^ 2 ≤ adjointCasimirSq e X :=
  ⟨killingRatio_pos L, fun _ hX ↦ (adjointCasimirSq_eq_killingRatio L e hspan hX).symm.le⟩

end SchurKilling

/-! ## Section 5. Negative Controls: Abelian Tori `U(1)`/`T^r` and Non-Simple Reductive `U(2)` -/

/-- **Negative Control 1 (`abelian_adjointCasimirSq_zero`):**
    On every commutative Lie subalgebra `V ≤ M_d(ℂ)` (e.g. `U(1)` or `T^r`),
    `adjointCasimirSq e X = 0` identically, refuting `0 < killingRatio` without non-commutativity. -/
theorem abelian_adjointCasimirSq_zero {d k : ℕ}
    (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hab : ∀ X ∈ V, ∀ Y ∈ V, X * Y = Y * X)
    (e : Fin k → V)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ V) :
    adjointCasimirSq e X = 0 := by
  unfold adjointCasimirSq
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hab (e i).1 (e i).2 X hX, sub_self, frobNorm_zero, zero_pow two_ne_zero]

/-- **Negative Control 2a (`centralElement_kills_adjointCasimirSq`):**
    Any nonzero central element `Z₀` of `V` has `0 < frobNorm Z₀ ^ 2` yet `adjointCasimirSq e Z₀ = 0`,
    refuting strict Killing coercivity on non-simple reductive Lie algebras such as `𝔲(2)`. -/
theorem centralElement_kills_adjointCasimirSq {d k : ℕ}
    (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (e : Fin k → V)
    {Z₀ : Matrix (Fin d) (Fin d) ℂ} (hZ₀_ne : Z₀ ≠ 0)
    (hZ₀_cent : ∀ Y ∈ V, Z₀ * Y = Y * Z₀) :
    0 < frobNorm Z₀ ^ 2 ∧ adjointCasimirSq e Z₀ = 0 := by
  refine ⟨sq_pos_of_pos (frobNorm_pos_iff.mpr hZ₀_ne), ?_⟩
  unfold adjointCasimirSq
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hZ₀_cent (e i).1 (e i).2).symm, sub_self, frobNorm_zero, zero_pow two_ne_zero]

/-- **Negative Control 2b (`centralElement_proper_ideal`):**
    Whenever `2 ≤ Module.finrank ℝ V` and `Z₀ ∈ V` is a nonzero central element of `V`,
    `ℝ ∙ Z₀` is a nonzero proper Lie ideal of `V` (`I₀ ≠ ⊥` and `I₀ ≠ V`), refuting
    `lieTangent_ideal_dichotomy` when simplicity is dropped. -/
theorem centralElement_proper_ideal {d : ℕ}
    (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hdim : 2 ≤ Module.finrank ℝ V)
    {Z₀ : Matrix (Fin d) (Fin d) ℂ} (hZ₀_mem : Z₀ ∈ V) (hZ₀_ne : Z₀ ≠ 0)
    (hZ₀_cent : ∀ Y ∈ V, Z₀ * Y = Y * Z₀) :
    let I₀ := Submodule.span ℝ ({Z₀} : Set (Matrix (Fin d) (Fin d) ℂ))
    I₀ ≤ V ∧ (∀ X ∈ V, ∀ Y ∈ I₀, X * Y - Y * X ∈ I₀) ∧ I₀ ≠ ⊥ ∧ I₀ ≠ V := by
  intro I₀
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hZ₀_mem), ?_, ?_, ?_⟩
  · intro X hX Y hY
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hY
    have h0 : X * (c • Z₀) - (c • Z₀) * X = 0 := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, (hZ₀_cent X hX).symm, sub_self]
    rw [h0]
    exact I₀.zero_mem
  · intro hbot
    have hmem : Z₀ ∈ I₀ := Submodule.subset_span (Set.mem_singleton Z₀)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hZ₀_ne hmem
  · intro heq
    have h1 : Module.finrank ℝ I₀ = 1 := finrank_span_singleton hZ₀_ne
    rw [heq] at h1
    omega

/-- Concrete `𝔲(2) = skewSpace 2` witness (`u2_centralElement_counterexample`):
    `skewSpace 2` has real dimension `≥ 3` (in fact `4`), is bracket-closed, and carries the
    nonzero central element `Z₀ = i I_2`, producing a proper nonzero ideal and zero Casimir! -/
theorem u2_centralElement_counterexample :
    3 ≤ Module.finrank ℝ (skewSpace 2) ∧
      ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℂ,
        Z₀ ∈ skewSpace 2 ∧ Z₀ ≠ 0 ∧ (∀ Y ∈ skewSpace 2, Z₀ * Y = Y * Z₀) ∧
        (∀ (k : ℕ) (e : Fin k → skewSpace 2), adjointCasimirSq e Z₀ = 0) := by
  let Z₀ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let E₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hZ₀_mem : Z₀ ∈ skewSpace 2 := by
    change (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = -(Complex.I • 1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hE₁_mem : E₁ ∈ skewSpace 2 := by
    change E₁ᴴ = -E₁
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₁, Matrix.conjTranspose_apply]
  have hE₂_mem : E₂ ∈ skewSpace 2 := by
    change E₂ᴴ = -E₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₂, Matrix.conjTranspose_apply]
  have hdim3 : 3 ≤ Module.finrank ℝ (skewSpace 2) := by
    let v : Fin 3 → skewSpace 2 := ![⟨Z₀, hZ₀_mem⟩, ⟨E₁, hE₁_mem⟩, ⟨E₂, hE₂_mem⟩]
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : c 0 • Z₀ + c 1 • E₁ + c 2 • E₂ = 0 := by
        have h0 := congrArg Subtype.val hc
        rw [Fin.sum_univ_three] at h0
        simpa [v, add_assoc] using h0
      have hZ₀_mat : Z₀ = !![Complex.I, 0; 0, Complex.I] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Z₀]
      rw [hZ₀_mat] at hval
      have h00 := congrArg Complex.im (congrFun (congrFun hval 0) 0)
      have h11 := congrArg Complex.im (congrFun (congrFun hval 1) 1)
      have h01 := congrArg Complex.re (congrFun (congrFun hval 0) 1)
      simp [E₁, E₂, Complex.real_smul] at h00 h11 h01
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    exact hcard
  have hZ₀_ne : Z₀ ≠ 0 := by
    intro h0
    have h00 := congrArg Complex.im (congrFun (congrFun h0 0) 0)
    simp [Z₀] at h00
  have hZ₀_cent : ∀ Y ∈ skewSpace 2, Z₀ * Y = Y * Z₀ := by
    intro Y _
    dsimp [Z₀]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hdim3, Z₀, hZ₀_mem, hZ₀_ne, hZ₀_cent, fun k e ↦ ?_⟩
  exact (centralElement_kills_adjointCasimirSq (skewSpace 2) e hZ₀_ne hZ₀_cent).2

end

end Aperanton.SimpleLieKillingCasimir4D
