/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoOrderedWilsonRemaindersWithDifferentSpinCutoffs4D

/-!
# The first two even characters on the polynomial spatial slice

Each square or straight line uses its chosen positive link once. The
exponential conditional has a common pole and normalizer for both characters.
The change to the degree-twelve polynomial includes the conditional partition
functions. Only the conditional mean is replaced in a covariance. The final
expectation and both centers use the full interacting spatial density.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.RepeatedRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.FourBondSpins
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx lineSite)
open Aperanton.CutLayerLessTheFourLinkWalks4D
  (walkLinks mem_sqLinks mem_lnLinks walkLinks_injective)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SomeLinksOfASquare4D (word4 tupOf tupField_tupOf update_tupField hol_tupField)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)
open Aperanton.WindingLinesAtTheSecondWindow4D (nodup_lineWalk_side_four)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (exists_walkVal_update)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2 (tiltPoly abs_spinChar_le)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (level_le_at ballot_tab_high)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open Aperanton.SquareOfTheSlice4D
  (condList listInt listInt_pos integral_condList continuous_condList)
open Aperanton.ChoiceWithASectorOfRankOne4D (condList_const_mul)
open Aperanton.LayerBlockSplit4D (wilsonP)
open private compare_sp plane_ct plane_pos cInt density_nn sp_ct expSpatial from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private four_walk_size from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open private mode_ct mode_bound from
  Aperanton.AllRepeatedSpinsOnTheFourBondRowsOfTheWilsonCovariance4D
open private polynomial_drift unroll positive_exp from
  Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private read_held from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private replace_mean from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private variance_range from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "W" => wilsonP (charPlaq SU2Group su2FundRep) (endpoint : ℝ)
local notation "Pmean" => condList SU2Group endpointPlane

private lemma sq_mem (p : Plaquette3D Λ) (e : E) :
    e ∈ walkLinks (.inl p) ↔ ∃ i, e = plaqLinks3D p i := by
  rw [Aperanton.CutLayerLessTheFourLinkWalks4D.walkLinks_inl,mem_sqLinks]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma ln_mem (l : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) (e : E) :
    e ∈ walkLinks (.inr l) ↔ e ∈ (lineWalk (lineSite l.1 l.2.1 l.2.2) l.1 4).map Prod.fst := by
  rw [Aperanton.CutLayerLessTheFourLinkWalks4D.walkLinks_inr,mem_lnLinks]
  simp only [lineWalk,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]

private lemma once {w : WalkIdx} {e : E} (he : e ∈ walkLinks w) (V : Ω) :
    ∃ (X : Fin 4 → SU2Group) (i : Fin 4), ∀ x,
      word w (Function.update V e x) = word4 (Function.update X i x) := by
  cases w with
  | inl p =>
    obtain ⟨i,rfl⟩ := (sq_mem p e).mp he
    have hm : ∀ j, 2 ∣ Λ j := fun _ ↦ ⟨2,rfl⟩
    refine ⟨tupOf p V,i,fun x ↦ ?_⟩
    have hu := update_tupField hm p V (tupOf p V) i x
    rw [tupField_tupOf hm] at hu
    exact (congrArg (fun U ↦ plaquetteHolonomy3D U p) hu).trans (hol_tupField hm _ _ _)
  | inr l =>
    obtain ⟨rev,A,B,h⟩ := exists_walkVal_update (G := SU2Group) _
      (nodup_lineWalk_side_four _ _) ((ln_mem l e).mp he)
    obtain ⟨X,i,hX⟩ := unroll (walkVal A V) (walkVal B V) rev
    exact ⟨X,i,fun x ↦ (h V x).trans (hX x)⟩

private lemma held {w : WalkIdx} {e : E} (he : e ∉ walkLinks w) (V : Ω) (x : SU2Group) :
    word w (Function.update V e x) = word w V := by
  cases w with
  | inl p =>
    have hh (i) : plaqLinks3D p i ≠ e := fun h ↦ he ((sq_mem p e).mpr ⟨i,h.symm⟩)
    change plaquetteHolonomy3D _ _ = plaquetteHolonomy3D _ _
    simp only [Aperanton.FourColouringOfTheLinksOfTheSlice4D.plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (hh _)]
  | inr l => exact walkVal_update_of_not_mem (mt (ln_mem l e).mpr he) V x

private lemma tilt {w : WalkIdx} {e : E} (he : e ∈ walkLinks w) (V : Ω) :
    ∃ (t : ℝ) (s : SU2Group), 0 ≤ t ∧ t ≤ 1.95568 ∧ ∀ k : ℕ,
    condList SU2Group W [e] (mode w k) V = spinLevel k t * spinChar k s := by
  obtain ⟨X,i,hx⟩ := once he V
  obtain ⟨t,u,ht,_,hv,hs⟩ := read_held e V X i
  have ht' : t ≤ 1.95568 := by
    obtain ⟨r,g,hr,h4,hp,-⟩ :=
      Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D.su2_link_tilt_staples (M := Λ)
        (fun _ ↦ by norm_num) (endpoint : ℝ) e V
    rw [hv,Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D.stapleSize_eq_of_polar hr hp]
    exact (mul_le_mul_of_nonneg_left h4 (by norm_num [endpoint] : (0:ℝ) ≤ endpoint)).trans
      (by norm_num [endpoint])
  refine ⟨t,word4 (Function.update X i u),ht,ht',fun k ↦ ?_⟩
  change (∫ x, mode w k (Function.update V e x) * expSpatial (Function.update V e x)
    ∂(probHaar SU2Group)) / listInt SU2Group [e] expSpatial V = _
  rw [div_eq_iff (listInt_pos SU2Group [e] sp_ct.2 positive_exp V).ne',mul_comm _ (listInt _ _ _ _)]
  refine Eq.trans ?_ (hs k)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change spinChar k (word w (Function.update V e x)) * expSpatial (Function.update V e x) = _
  rw [hx,mul_comm]

set_option maxHeartbeats 1800000 in
-- The fourteen-level ballot polynomial and remainder are evaluated exactly.
private lemma level_four {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1.95568) :
    |spinLevel 4 t| ≤ 0.0491 :=
  level_le_at 4 (K := 14) h ht (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])

private lemma two_range (u : SU2Group) : -1 ≤ spinChar 2 u ∧ spinChar 2 u ≤ 3 := by
  have he : spinChar 2 u = spinChar 1 u ^ 2 - 1 := by
    simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 u
  exact ⟨by rw [he]; linarith only [sq_nonneg (spinChar 1 u)],
    le_of_abs_le ((abs_spinChar_le 2 u).trans (by norm_num))⟩

private lemma shift {e : E} (V : Ω) {g : Ω → ℝ} (hg : Continuous g)
    (hx : ∀ X, |g X| ≤ 5) (h : |condList SU2Group W [e] g V| ≤ 2) :
    |Pmean [e] g V - condList SU2Group W [e] g V| ≤ 0.000002208 := by
  have hu := polynomial_drift [e] V (g := fun X ↦ 1/4 * g X)
    (continuous_const.mul hg) (fun X ↦ by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      linarith only [hx X]) (by
        rw [condList_const_mul, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
        linarith only [h])
  rw [condList_const_mul,condList_const_mul,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at hu
  linarith only [hu]

theorem conditional_even {w : WalkIdx} {e : E} (he : e ∈ walkLinks w) (V : Ω) :
    |Pmean [e] (mode w 2) V - 0.3345| ≤ 0.669003 ∧
    |Pmean [e] (mode w 4) V| ≤ 0.245503 := by
  obtain ⟨t,s,h₀,ht,h⟩ := tilt he V
  have h₂ := le_of_abs_le (level_four_second_le h₀ (by linarith only [ht])).2
  have hp := spinLevel_nonneg 2 h₀
  obtain ⟨hl,hu⟩ := two_range s
  have ha : |condList SU2Group W [e] (mode w 2) V - 0.3345| ≤ 0.669 := by
    rw [h 2]
    apply abs_le.mpr
    constructor <;>
      linarith only [h₂,mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hu hp]
  have hb : |condList SU2Group W [e] (mode w 4) V| ≤ 0.2455 := by
    rw [h 4,abs_mul]
    exact (mul_le_mul (level_four h₀ ht)
      (show |spinChar 4 s| ≤ 5 from (abs_spinChar_le 4 s).trans (by norm_num))
      (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have ra := shift (e := e) V (mode_ct w 2)
    (fun X ↦ (abs_spinChar_le 2 (word w X)).trans (by norm_num))
    (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2]))
  have rb := shift (e := e) V (mode_ct w 4)
    (fun X ↦ (abs_spinChar_le 4 (word w X)).trans (by norm_num)) (hb.trans (by norm_num))
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add ra ha).trans (by norm_num))
  · have hi := add_le_add rb hb
    rw [← sub_zero (Pmean [e] (mode w 4) V)]
    refine (abs_sub_le _ (condList SU2Group W [e] (mode w 4) V) 0).trans ?_
    rw [sub_zero]
    exact hi.trans (by norm_num)

private lemma integrated_four (w : WalkIdx) :
    (∫ X, density X * mode w 4 X ∂μ₃) ≤ 0.245503 := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (walkLinks w).card by rw [four_walk_size]; decide)
  have hp := integral_condList SU2Group plane_ct plane_pos [e] (mode_ct w 4)
    (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at hp
  have hb : (∫ X, mode w 4 X * spatial X ∂μ₃) ≤ ∫ X, 0.245503 * spatial X ∂μ₃ := by
    refine hp.le.trans ?_
    refine integral_mono (cInt μ₃
      ((continuous_condList SU2Group plane_ct plane_pos [e] (mode_ct w 4)).mul sp_ct.1))
      (cInt μ₃ (continuous_const.mul sp_ct.1)) fun X ↦ ?_
    exact mul_le_mul_of_nonneg_right (le_of_abs_le (conditional_even he X).2)
      (compare_sp X).1.le
  rw [integral_const_mul] at hb
  simp only [density,div_mul_eq_mul_div,integral_div]
  apply (div_le_iff₀ common_probability.1).mpr
  exact (integral_congr_ae (Filter.Eventually.of_forall fun X ↦
    mul_comm (spatial X) (mode w 4 X))).le.trans hb

private lemma fusion (w : WalkIdx) (X : Ω) :
    mode w 2 X ^ 2 = mode w 4 X + mode w 2 X + 1 := by
  have h (s : SU2Group) : spinChar 2 s ^ 2 = spinChar 4 s + spinChar 2 s + 1 := by
    have a := spinChar_add_two 2 s
    have b := spinChar_add_two 1 s
    have c := spinChar_add_two 0 s
    norm_num [spinChar_one,spinChar_zero] at a b c
    rw [a,b,c]
    ring
  exact h (word w X)

theorem adjoint_variance (w : WalkIdx) : sliceVariance (mode w 2) ≤ 1.495503 := by
  have hc : Continuous density := sp_ct.1.div_const _
  have h₁ : Integrable (fun X ↦ density X * mode w 4 X) μ₃ := cInt μ₃ (hc.mul (mode_ct w 4))
  have h₂ : Integrable (fun X ↦ density X * mode w 2 X) μ₃ := cInt μ₃ (hc.mul (mode_ct w 2))
  have h₃ : Integrable (fun X ↦ density X * mode w 4 X + density X * mode w 2 X) μ₃ :=
    h₁.add h₂
  unfold sliceVariance
  simp only [fusion, mul_add, mul_one]
  rw [integral_add h₃ (cInt μ₃ hc),integral_add h₁ h₂,common_probability.2]
  linarith only [integrated_four w,
    sq_nonneg ((∫ X, density X * mode w 2 X ∂μ₃) - 1/2)]

theorem distinct_adjoint {w v : WalkIdx} (h : w ≠ v) :
    (∫ X, source (mode w 2) X * mode v 2 X ∂μ₃)^2 ≤ 0.66936 := by
  have hn : ¬walkLinks v ⊆ walkLinks w := by
    intro hs
    have he := Finset.eq_of_subset_of_card_le hs
      (by rw [four_walk_size,four_walk_size])
    exact h (walkLinks_injective fun e ↦ by rw [he])
  obtain ⟨e,he,hw⟩ := Finset.not_subset.mp hn
  have hc := continuous_condList SU2Group plane_ct plane_pos [e] (mode_ct v 2)
  have hr := variance_range hc 0.3345 0.669003 (fun X ↦ (conditional_even he X).1)
  have hh : SeparatedPanel.held [e] (mode w 2) := by
    intro a ha V x
    rw [List.mem_singleton.mp ha,mode,held hw,mode]
  rw [replace_mean [e] (mode_ct v 2) (mode_ct w 2) hh]
  exact (signed_spatial_cauchy (mode_ct w 2) hc).trans
    ((mul_le_mul_of_nonneg_left hr (mode_bound w 2).1).trans
      ((mul_le_mul_of_nonneg_right (adjoint_variance w) (sq_nonneg _)).trans (by norm_num)))

end
end Aperanton.WilsonHaarContraction4D.RepeatedRows
