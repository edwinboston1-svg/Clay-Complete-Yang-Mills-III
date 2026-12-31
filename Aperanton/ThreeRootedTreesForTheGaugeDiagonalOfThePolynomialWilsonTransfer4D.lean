/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BothOrdersOfTheWilsonSpinTailFromTheIntegratedDensitySquare4D

/-!
# Three rooted trees in the site integral

At each periodic site the three outgoing edges are assigned bijectively to
three trees. Each tree drops just the outgoing edge at its own root. Integrate
the third moment in decreasing height order. Only the site variables are Haar
here. Both spatial arguments of the diagonal are the same fixed Wilson field.
The estimate is on the whole sum of the physical projections.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.Rooted
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
  (far linkF oth linkF_update_off linkF_update_at integral_site
    continuous_bondF far_ne_of_two_le)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (layerOf)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.BondMoveDecimation4D (tempPlane)
open private third_price from
  Aperanton.TheReversedStripAndSmallWeightsInTheOrderedWilsonRemainder4D
open private factor_cap from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open private cInt plane_pos assignmentWeight_nn level_zero from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private three from
  Aperanton.ThreeOrderedSetsOfFreshLinksInTheSquareOfThePolynomialWilsonDensity4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "ν" => siteHaar3D SU2Group Λ
local notation "μ₀" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

-- One byte per vertex. The two low bits are the direction.
private def data (i : Fin 3) : ℕ :=
  ![(0x2d12151a2224281d26282c21292c121620051a1d252a2c222a2e31342e02041a <<< 256) +
      0x140a0c10192e32151c3135193206081d1a0e12161c11151a2036191d140a0c10,
    (0xc10140911151a1e152a1d22082e01041216090c16190d10181c20151d210619 <<< 256) +
      0x16180e31181c11141d22261a2125292c282d30251e20161822242a1e25282d21,
    (0x1e3116182026191c34292e301a2d30351114181e24281e21292d02360c100508 <<< 256) +
      0x15190d222a1d20262e30343810140a0e191c11141d2224192125282c16290e12] i

private def root (i : Fin 3) : V :=
  ![![2,0,2],![1,0,3],![1,1,2]] i

private def byteAt (i : Fin 3) (v : V) : ℕ :=
  let k := (v 0).val + 4 * (v 1).val + 16 * (v 2).val
  (data i >>> (8 * k)) % 256

private def direction (v : V) (i : Fin 3) : Fin 3 :=
  ⟨byteAt i v % 4 % 3, Nat.mod_lt _ (by decide)⟩

private def rankAt (i : Fin 3) (v : V) : ℕ := byteAt i v / 4
private def bond (i : Fin 3) (v : V) : E := (v,direction v i)

private def cert (v : V) : Prop :=
  (∀ i j, direction v i = direction v j → i = j) ∧
    ∀ i, v ≠ root i → rankAt i (far (bond i v)) < rankAt i v

private instance (v : V) : Decidable (cert v) := by
  unfold cert
  infer_instance

set_option maxHeartbeats 7000000 in
-- Check all assignments and wraps using the same far map as the site kernel.
private lemma cube : ∀ x y z : ZMod (2 * 2), cert ![x,y,z] := by decide +kernel

private lemma vertex (v : V) : cert v := by
  have he : ![v 0,v 1,v 2] = v := by funext i; fin_cases i <;> rfl
  exact he ▸ cube (v 0) (v 1) (v 2)

private def tree (i : Fin 3) : Finset V := Finset.univ.erase (root i)

private lemma tree_size (i : Fin 3) : (tree i).card = 63 := by
  rw [tree,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_pi]
  simp [ZMod.card]

private theorem ordered_bonds (i : Fin 3) (s : Finset V) (hs : s ⊆ tree i) (hn : s.Nonempty) :
    ∃ v ∈ s, ∀ u ∈ s.erase v, ¬((bond i u).1 = v ∨ far (bond i u) = v) := by
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image s (rankAt i) hn
  refine ⟨v,hv,fun u hu h ↦ ?_⟩
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
  have hlt := (vertex u).2 i (Finset.mem_erase.mp (hs hm)).1
  rw [h.resolve_left hne] at hlt
  exact (not_lt_of_ge (hmax u hm)) hlt

private def row (f : ℝ → ℝ) (X : Ω) (i : Fin 3) (s : Finset V) (g : Γ) :=
  ∏ v ∈ s, f (linkF X g (bond i v))

private lemma row_ct {f : ℝ → ℝ} (hf : Continuous f) (X : Ω) (i : Fin 3) (s : Finset V) :
    Continuous (row f X i s) :=
  continuous_finsetProd _ fun _ _ ↦ hf.comp (continuous_bondF _ _ _)

private lemma row_nn {f : ℝ → ℝ} (hn : ∀ u, 0 ≤ f (χ u)) (X : Ω) (i : Fin 3)
    (s : Finset V) (g : Γ) : 0 ≤ row f X i s g :=
  Finset.prod_nonneg fun _ _ ↦ hn _

set_option maxHeartbeats 1800000 in
-- Integrate one site and its unique unread bond, then remove it.
private lemma branches {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ u, 0 ≤ f (χ u))
    {r : ℝ} (hr : 0 ≤ r) (hp : (∫ u, f (χ u) ^ 3 ∂μ₀) ≤ r ^ 3)
    (X : Ω) (i : Fin 3) (s : Finset V) (hs : s ⊆ tree i) :
    (∫ g, (row f X i s g)^3 ∂ν) ≤ (r^3)^s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h,row]
    obtain ⟨v,hv,h₁⟩ := ordered_bonds i s hs h
    have ht : Continuous (fun g ↦ row f X i s g ^ 3) := (row_ct hf X i s).pow 3
    have ht' : Continuous (fun g ↦ row f X i (s.erase v) g ^ 3) :=
      (row_ct hf X i (s.erase v)).pow 3
    have hw (g : Γ) (u : SU2Group) :
        row f X i s (Function.update g v u) =
          f (linkF X (Function.update g v u) (bond i v)) * row f X i (s.erase v) g := by
      unfold row
      rw [← Finset.mul_prod_erase _ _ hv]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun a ha ↦ by
        rw [linkF_update_off X g (h₁ a ha)])
    have hq (g : Γ) :
        (∫ u, f (linkF X (Function.update g v u) (bond i v)) ^ 3 ∂μ₀) ≤ r^3 := by
      have hloop : ∀ e : E, far e ≠ e.1 := far_ne_of_two_le (by intro a; norm_num)
      simp_rw [linkF_update_at hloop X g (f := bond i v) (c := v) (Or.inl rfl)]
      rw [integral_mul_right_eq_self (μ := μ₀) (fun u ↦ f (χ u)^3) _]
      exact hp
    rw [integral_site v ht]
    calc
      _ ≤ ∫ g, r^3 * (row f X i (s.erase v) g)^3 ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_)
          ((cInt ν ht').const_mul _) (Filter.Eventually.of_forall ?_)
        · exact fun g ↦ integral_nonneg fun u ↦ pow_nonneg (row_nn hn _ _ _ _) _
        · intro g
          simp_rw [hw,mul_pow,integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hq g) (pow_nonneg (row_nn hn _ _ _ _) _)
      _ ≤ _ := by
        rw [integral_const_mul,← Finset.card_erase_add_one hv,pow_succ' (r^3) (s.erase v).card]
        exact mul_le_mul_of_nonneg_left
          (ih _ (Finset.erase_ssubset hv) ((Finset.erase_subset _ _).trans hs)) (by positivity)

private lemma all_rows (f : ℝ → ℝ) (X : Ω) (g : Γ) :
    (∏ e : E, f (linkF X g e)) = ∏ i : Fin 3, row f X i Finset.univ g := by
  unfold row
  rw [Fintype.prod_prod_type,Finset.prod_comm (s := (Finset.univ : Finset (Fin 3)))]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hi : Function.Injective (direction v) := fun i j h ↦ (vertex v).1 i j h
  let t := Equiv.ofBijective (direction v) (Finite.injective_iff_bijective.mp hi)
  exact (Fintype.prod_equiv t (fun i ↦ f (linkF X g (bond i v)))
    (fun j ↦ f (linkF X g (v,j))) (fun i ↦ rfl)).symm

set_option maxHeartbeats 1600000 in
-- Each root loses exactly one outgoing edge. The three remaining sets are disjoint.
theorem site_product {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ u, 0 ≤ f (χ u))
    {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hp : (∫ u, f (χ u) ^ 3 ∂μ₀) ≤ r ^ 3) (hu : ∀ u, f (χ u) ≤ b)
    (X : Ω) :
    (∫ g, ∏ e : E, f (linkF X g e) ∂ν) ≤ b^3 * r^189 := by
  let a := fun (i : Fin 3) (g : Γ) ↦ row f X i (tree i) g
  have h₁ (i : Fin 3) : Integrable (fun g ↦ a i g ^ 3) ν :=
    cInt ν ((row_ct hf X i (tree i)).pow 3)
  have h₂ (i : Fin 3) : (∫ g, a i g ^ 3 ∂ν) ≤ r^189 := by
    have h := branches hf hn hr hp X i (tree i) (Finset.Subset.refl _)
    rw [tree_size,← pow_mul] at h
    exact h
  have h₃ (i : Fin 3) (g : Γ) : row f X i Finset.univ g ≤ b * a i g := by
    rw [row,← Finset.mul_prod_erase _ _ (Finset.mem_univ (root i))]
    exact mul_le_mul_of_nonneg_right (hu _) (row_nn hn X i (tree i) g)
  have hi : Integrable (fun g ↦ ∏ e : E, f (linkF X g e)) ν :=
    cInt ν (continuous_finsetProd _ fun e _ ↦ hf.comp (continuous_bondF _ _ _))
  have hh : (∫ g, ∏ e : E, f (linkF X g e) ∂ν) ≤
      ∫ g, b^3 * ((a 0 g ^ 3 + a 1 g ^ 3 + a 2 g ^ 3) / 3) ∂ν := by
    refine integral_mono hi (((((h₁ 0).add (h₁ 1)).add (h₁ 2)).div_const 3).const_mul _) fun g ↦ ?_
    change (∏ e : E, f (linkF X g e)) ≤ b^3 * ((a 0 g ^ 3 + a 1 g ^ 3 + a 2 g ^ 3) / 3)
    rw [all_rows]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ row_nn hn X i _ g) (fun i _ ↦ h₃ i g)).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Fin.prod_univ_three]
    exact mul_le_mul_of_nonneg_left
      (three _ _ _ (row_nn hn _ _ _ _) (row_nn hn _ _ _ _) (row_nn hn _ _ _ _)) (by positivity)
  rw [integral_const_mul,integral_div,integral_add
    (show Integrable (fun g ↦ a 0 g ^ 3 + a 1 g ^ 3) ν from (h₁ 0).add (h₁ 1)) (h₁ 2),
    integral_add (h₁ 0) (h₁ 1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [h₂ 0,h₂ 1,h₂ 2]) (by positivity))

theorem gauge (X : Ω) :
    layerOf SU2Group Λ endpointPlane X X ≤ (2.66:ℝ)^3 * 1.365^189 := by
  have hc : Continuous (fun t : ℝ ↦ faceTwelve (endpoint * t)) := by
    unfold faceTwelve
    exact continuous_finsetSum _ fun _ _ ↦ ((continuous_const.mul continuous_id).pow _).div_const _
  have ht := third_price
  have ha (g : SU2Group) : |faceTwelve (endpoint * χ g)| = faceTwelve (endpoint * χ g) :=
    abs_of_pos (plane_pos (tempPlane 0) g)
  simp_rw [ha] at ht
  exact site_product hc (fun u ↦ (plane_pos (tempPlane 0) u).le) (by norm_num) (by norm_num)
    ht factor_cap X

open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.BallotMomentsOfSU2 (tiltPoly)

theorem diagonal (X : Ω) :
    (∑ m, assignmentWeight m * physicalBlock m X X) ≤
      (2.66:ℝ)^3 * 1.365^189 / 1.124^192 := by
  have hv : 1.124^192 ≤ vacuum := by
    rw [vacuum, ← level_zero]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [tiltPoly, endpoint, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have h := gauge X
  rw [all_physical_spins] at h
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.124^192),mul_comm]
  refine (mul_le_mul_of_nonneg_right hv ?_).trans h
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (assignmentWeight_nn m) ?_
  rw [← physical_reproduces]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

end
end Aperanton.WilsonHaarContraction4D.Rooted
