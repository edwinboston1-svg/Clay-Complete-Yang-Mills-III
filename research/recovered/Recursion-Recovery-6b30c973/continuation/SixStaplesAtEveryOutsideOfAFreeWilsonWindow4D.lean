/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D

/-!
# The unrounded six-staple exponent with every exterior held

The fixed loss of one half in the original saving estimate is too large for
the physical schedule. Here the loss in the inverse temperature coefficient
is arbitrary. The proof adapts the minimum comparison and graded filling of
roots 2926 and 2927 to an entire box of charge. The unrounded six-staple
curve comes from root 2930. The bound applies to all measurable tests between
zero and one supported on the small-radius event, under the actual Wilson
weight times a positive continuous factor with a stated oscillation.

The free set must contain the window. This does not admit pins in that window
or assert any bound on the complementary signed prediction.
-/

set_option autoImplicit false

namespace Aperanton.SixStaplesAtEveryOutsideOfAFreeWilsonWindow4D

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D (stapledBlockKer stapledBlockKer_pos)
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.CleaningOnABallTheFieldChooses4D (stepSetCondExpectW_le_of_cleaning)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat norm_quat)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (UnitField defect)
open Aperanton.WilsonContactHead (six six_charge)
open Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D (box box_mem mass)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D (charge deficit)
open scoped Quaternion

section Tilt

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/- Keep the gain independent of the oscillation allowance at the minimizer.
These two arguments adapt setMean_le_of_saving and exists_const_of_saving. -/
private theorem compare_at_minimum {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {A h : (Link4D Nf → G) → ℝ} (hA : Continuous A) (hh : Continuous h) (hpos : ∀ U, 0 < h U)
    (S : Link4D Nf → Prop) [DecidablePred S] {f : (Link4D Nf → G) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ U', 0 ≤ f U') (hf1 : ∀ U', f U' ≤ 1) {β δ b gain : ℝ} (hβ : 0 ≤ β)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hb : ∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ S e → U₁ e = U e) → (∀ e, ¬ S e → U₂ e = U e) →
      stapledBlockKer G s a U₁ Vc * h U₁ ≤
        Real.exp b * (stapledBlockKer G s a U₂ Vc * h U₂))
    {M : Set G} (hM : MeasurableSet M) {m : ℝ} (hm : 0 < m) (hMm : m ≤ (probHaar G).real M)
    (hmod : ∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ S e → U₁ e = U e) → (∀ e, ¬ S e → U₂ e = U e) →
      (∀ e, S e → (U₁ e)⁻¹ * U₂ e ∈ M) → A U₂ ≤ A U₁ + δ / 2)
    (hsave : ∀ U' : Link4D Nf → G, (∀ e, ¬ S e → U' e = U e) → 0 < f U' →
      ∃ Y : Link4D Nf → G, (∀ e, ¬ S e → Y e = U e) ∧ A Y + (gain + δ / 2) ≤ A U') :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a
      (fun U' ↦ Real.exp (-(β * A U')) * h U') S f Vc U ≤
        Real.exp (b - β * gain) / m ^ (Finset.univ.filter S).card := by
  classical
  obtain ⟨Y, hY, hmin⟩ := exists_least_held S hA U
  have hW : Continuous fun U' : Link4D Nf → G ↦ Real.exp (-(β * A U')) * h U' :=
    (Real.continuous_exp.comp (continuous_const.mul hA).neg).mul hh
  have key := stepSetCondExpectW_le_of_cleaning (Nc := Nc) (J := Unit) hs a hW
    (fun U' ↦ mul_pos (Real.exp_pos _) (hpos U')) S hfm hf0 hf1 {()}
    (fun _ ↦ Finset.univ.filter S) (fun _ ↦ Real.exp (b - β * gain))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ e he ↦ (Finset.mem_filter.mp he).2)
    (N := fun e ↦ (fun g ↦ (Y e)⁻¹ * g) ⁻¹' M) (fun e ↦ measurable_const_mul _ hM) hm
    (fun e ↦ ?_) Vc U ?_
  · rw [Finset.sum_singleton] at key
    exact key
  · rw [measureReal_def, measure_preimage_mul, ← measureReal_def]
    exact hMm
  · intro U' hU' hf
    refine ⟨(), Finset.mem_singleton_self _, fun Z hZoff hZon ↦ ?_⟩
    have hZ : ∀ e, ¬ S e → Z e = U e := fun e he ↦
      (hZoff e fun hc ↦ he (Finset.mem_filter.mp hc).2).trans (hU' e he)
    obtain ⟨X, hX, hsv⟩ := hsave U' hU' hf
    have h1 : A Z ≤ A Y + δ / 2 := hmod Y Z hY hZ fun e he ↦
      hZon e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
    have h2 : A Y ≤ A X := hmin X hX
    have h3 : A Z + gain ≤ A U' := by linarith
    have h4 := hb U' Z hU' hZ
    have h5 : Real.exp (-(β * A U')) ≤ Real.exp (-(β * gain)) * Real.exp (-(β * A Z)) := by
      rw [← Real.exp_add]
      have h6 := mul_le_mul_of_nonneg_left h3 hβ
      exact Real.exp_le_exp.mpr (by linarith)
    calc stapledBlockKer G s a U' Vc * (Real.exp (-(β * A U')) * h U') =
          Real.exp (-(β * A U')) * (stapledBlockKer G s a U' Vc * h U') := by ring
      _ ≤ Real.exp (-(β * gain)) * Real.exp (-(β * A Z)) *
          (Real.exp b * (stapledBlockKer G s a Z Vc * h Z)) :=
          mul_le_mul h5 h4 (mul_pos (stapledBlockKer_pos G hs a U' Vc) (hpos U')).le
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      _ = Real.exp (b - β * gain) *
          (stapledBlockKer G s a Z Vc * (Real.exp (-(β * A Z)) * h Z)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring

/-- Only δ/2 of the demonstrated saving is spent on the Haar neighborhood. -/
theorem price_of_saving {s : G → ℝ} (hs : Continuous s) {δ : ℝ} (hδ : 0 < δ) (gain : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (S : Link4D Nf → Prop) [DecidablePred S] (h f : (Link4D Nf → G) → ℝ) (β b : ℝ)
      (Vc : Link4D Nc → G) (U : Link4D Nf → G),
      (Finset.univ.filter S).card ≤ n → Continuous h → (∀ U', 0 < h U') → Measurable f →
      (∀ U', 0 ≤ f U') → (∀ U', f U' ≤ 1) → 0 ≤ β →
      (∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ S e → U₁ e = U e) → (∀ e, ¬ S e → U₂ e = U e) →
        h U₁ ≤ Real.exp b * h U₂) →
      (∀ U' : Link4D Nf → G, (∀ e, ¬ S e → U' e = U e) → 0 < f U' →
        ∃ Y : Link4D Nf → G, (∀ e, ¬ S e → Y e = U e) ∧
          ∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D U' p) + (gain + δ / 2) ≤
            ∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D Y p)) →
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D s β U' * h U') S f Vc U ≤
          C * Real.exp (b - β * gain) := by
  have hε : 0 < δ / (2 * (6 * (n : ℝ) + 1)) := by positivity
  obtain ⟨M, hMo, h1M, hM⟩ := exists_nhds_fourLinks hs hε
  have hm : 0 < (probHaar G).real M := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hMo.measure_pos _ ⟨1, h1M⟩).ne' (measure_ne_top _ _)
  have hm1 : (probHaar G).real M ≤ 1 := measureReal_le_one
  refine ⟨((probHaar G).real M ^ n)⁻¹, by positivity, ?_⟩
  intro Nf Nc _ _ S _ h f β b Vc U hn hh hpos hfm hf0 hf1 hβ hb hsave
  have hA : Continuous fun U' : Link4D Nf → G ↦
      -∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D U' p) :=
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)).neg
  have eW : (fun U' : Link4D Nf → G ↦ wilsonBoltzmann4D s β U' * h U') = fun U' ↦
      Real.exp (-(β * -∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D U' p))) * h U' := by
    funext U'
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [mul_neg, neg_neg]
  rw [eW]
  refine (compare_at_minimum (δ := δ) (gain := gain) (b := b) continuous_const 0
    hA hh hpos S hfm hf0 hf1 hβ Vc U ?_
    hMo.measurableSet hm le_rfl ?_ ?_).trans ?_
  · intro U₁ U₂ h₁ h₂
    rw [stapledBlockKer_zero, stapledBlockKer_zero, one_mul, one_mul]
    exact hb U₁ U₂ h₁ h₂
  · intro U₁ U₂ h₁ h₂ hon
    have h3 := abs_sum_plaquettes_sub_le hε.le h1M hM S
      (fun e he ↦ (h₁ e he).trans (h₂ e he).symm) hon
    have h4 : 6 * ((Finset.univ.filter S).card : ℝ) * (δ / (2 * (6 * (n : ℝ) + 1))) ≤ δ / 2 := by
      have h5 : ((Finset.univ.filter S).card : ℝ) ≤ n := by exact_mod_cast hn
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_le_mul_of_nonneg_right h5 hδ.le]
    have h6 := (abs_le.mp (h3.trans h4)).1
    linarith
  · intro U' h₁ hf
    obtain ⟨Y, hY, hY'⟩ := hsave U' h₁ hf
    exact ⟨Y, hY, by linarith⟩
  · rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact inv_anti₀ (pow_pos hm n) (pow_le_pow_of_le_one hm.le hm1 hn)

end Tilt

local notation "χ" => charPlaq SU2Group su2FundRep

/-- If the energy of the whole small box exceeds the target saving with
positive slack, some fixed larger box allows this saving. The larger size
is independent of the field and of the torus. -/
theorem save_box {D ε : ℝ} (hd : 0 ≤ D) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ b : (Fin 4 → ℤ) → Fin 4 → SU2Group,
      D + ε ≤ boxEnergy (fun y i ↦ quat (b y i)) 8 →
      ∃ r ≤ R, ∃ u : (Fin 4 → ℤ) → Fin 4 → SU2Group,
        (∀ y μ, ¬ InnerOf r y μ → u y μ = b y μ) ∧ boxSum χ b r + D ≤ boxSum χ u r := by
  classical
  obtain ⟨C, hC, hfill⟩ := exists_filling_inner
  obtain ⟨n, hn⟩ := exists_level_of_growth (C := C) (K := 1944 * 4096) (B := 4096)
    (η := ε) hC (by norm_num) hε
  refine ⟨8 ^ (n+1), fun b hp ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin 4 → ℤ) → Fin 4 → ℍ, q = fun y i ↦ quat (b y i) := ⟨_, rfl⟩
  have hqu : UnitField q := fun y i ↦ by
    rw [hq]
    exact norm_quat _
  obtain ⟨j, hj, hno⟩ := hn (fun j ↦ boxEnergy q (8 ^ (j+1)) - D)
    (by
      rw [hq]
      simp only [zero_add, pow_one]
      linarith)
    (fun j _ ↦ by
      have h1 := boxEnergy_le hqu (Nat.one_le_pow (j+1) 8 (by norm_num))
      have h2 : (((8 ^ (j+1) : ℕ) : ℝ)) ^ 4 = 4096 ^ (j+1) := by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h2, pow_succ (4096 : ℝ) j] at h1
      linarith)
  let i := j+1
  have hi : i + 1 ≤ n+1 := Nat.succ_le_succ hj
  have e1 : (2 : ℕ) ^ (3 * i) = 8 ^ i := by
    rw [pow_mul]
    norm_num
  have e2 : (2 : ℕ) ^ (3 * i + 3) = 8 ^ (i + 1) := by
    rw [pow_add, pow_mul, pow_succ 8 i]
    norm_num
  obtain ⟨u, huu, huo, hue⟩ := hfill q (3 * i) hqu
  rw [e1, e2] at hue
  rw [e2] at huo
  obtain ⟨gap, hD⟩ : ∃ gap, gap = boxEnergy q (8 ^ (i + 1)) - boxEnergy q (8 ^ i) := ⟨_, rfl⟩
  have hD0 : 0 ≤ gap := by
    have h1 := boxEnergy_mono q (Nat.pow_le_pow_right (by norm_num : 0 < 8) (Nat.le_succ i))
    rw [hD]
    exact sub_nonneg.mpr h1
  rw [← hD] at hue
  have hcost : C * min gap (gap ^ (4 / 5 : ℝ)) < boxEnergy q (8 ^ i) - D := by
    have eD : boxEnergy q (8 ^ (i + 1)) - D - (boxEnergy q (8 ^ i) - D) = gap := by
      rw [hD]
      ring
    rw [eD] at hno
    by_contra hcon
    refine hno ⟨(not_lt.mp hcon).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le), ?_⟩
    have h1 := (not_lt.mp hcon).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    have h2 : (C * gap ^ (4 / 5 : ℝ)) ^ 5 = C ^ 5 * gap ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (gap ^ (4 / 5 : ℝ)) 5, ← Real.rpow_mul hD0]
      norm_num
    rw [← h2]
    exact (Odd.strictMono_pow (by decide : Odd 5)).monotone h1
  -- the new field, read in the group
  have hch : ∀ y μ, ∃ g : SU2Group, quat g = u y μ := fun y μ ↦ exists_quat_eq (huu y μ)
  choose w hw using hch
  refine ⟨8 ^ (i + 1), Nat.pow_le_pow_right (by norm_num) hi,
    fun y μ ↦ if InnerOf (8 ^ (i + 1)) y μ then w y μ else b y μ, fun y μ h ↦ ?_, ?_⟩
  · exact ite_eq_right h
  · have h1 := boxSum_charPlaq_sub (fun y μ ↦ if InnerOf (8 ^ (i + 1)) y μ then w y μ else b y μ) b
      (8 ^ (i + 1))
    have h2 : (fun (y : Fin 4 → ℤ) (μ : Fin 4) ↦
        quat (if InnerOf (8 ^ (i + 1)) y μ then w y μ else b y μ)) = u := by
      funext y μ
      by_cases h : InnerOf (8 ^ (i + 1)) y μ
      · rw [ite_eq_left h, hw]
      · rw [ite_eq_right h, huo y μ h, hq]
    rw [h2, ← hq] at h1
    linarith

private abbrev Plane := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

private lemma fits_product {α : Type} (B : Finset α) (P : α → (Fin 4 → ℤ) × Plane)
    (c : Fin 4 → Finset ℤ) (h : ∀ p ∈ B, ∀ μ, (P p).1 μ ∈ c μ) :
    B.image P ⊆ Fintype.piFinset c ×ˢ (Finset.univ : Finset Plane) := by
  refine Finset.image_subset_iff.mpr (fun p hp ↦ ?_)
  rw [Finset.mem_product]
  exact ⟨Fintype.mem_piFinset.mpr (h p hp), Finset.mem_univ _⟩

/-- Lift every actual charged square of the seven-slice box exactly once
to a square in the box of half side eight. -/
theorem mass_le_lifted {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ, 16 < N μ)
    (x : Site4D N) (U : Link4D N → SU2Group) :
    mass Finset.univ x U ≤ boxEnergy (fun y i ↦ quat (fieldOver x U y i)) 8 := by
  classical
  let B := box Finset.univ x
  let I := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-((8 : ℕ) : ℤ)) (8 : ℕ)
  let P := fun p : Plaquette4D N ↦ (above x 3 p.1, p.2)
  let f := fun a : (Fin 4 → ℤ) × Plane ↦
    if a.1 a.2.1.1 < ((8 : ℕ) : ℤ) ∧ a.1 a.2.1.2 < ((8 : ℕ) : ℤ)
    then defect (fun y i ↦ quat (fieldOver x U y i)) a.1 a.2.1.1 a.2.1.2 ^ 2 else 0
  have hb : ∀ p ∈ B, ∀ μ, -3 ≤ above x 3 p.1 μ ∧ above x 3 p.1 μ ≤ 3 := by
    intro p hp
    have hi := (box_mem _ _ _).mp hp
    have he : ∀ μ, ∃ r : ℤ, -3 ≤ r ∧ r ≤ 3 ∧ p.1 μ = x μ + r :=
      fun μ ↦ (hi μ (Finset.mem_univ μ)).1
    choose y hy₀ hy₁ hy using he
    have h : p.1 = under x y := funext hy
    rw [h, above_under x 3 (y := y) (fun μ ↦ by
      have := hN μ
      have := hy₀ μ
      have := hy₁ μ
      omega)]
    exact fun μ ↦ ⟨hy₀ μ,hy₁ μ⟩
  have hs : B.image P ⊆ I ×ˢ (Finset.univ : Finset Plane) := by
    refine fits_product B P (fun _ ↦ Finset.Icc (-((8 : ℕ) : ℤ)) (8 : ℕ)) (fun p hp μ ↦ ?_)
    change above x 3 p.1 μ ∈ Finset.Icc (-((8 : ℕ) : ℤ)) (8 : ℕ)
    have := hb p hp μ
    exact Finset.mem_Icc.mpr (by omega)
  have hinj : Set.InjOn P ↑B := by
    intro p _ q _ he
    have h := congrArg (fun a : (Fin 4 → ℤ) × Plane ↦ under x a.1) he
    change under x (above x 3 p.1) = under x (above x 3 q.1) at h
    rw [under_above, under_above] at h
    have he₂ := congrArg (fun a : (Fin 4 → ℤ) × Plane ↦ a.2) he
    exact Prod.ext h he₂
  have hf : ∀ p ∈ B, deficit p U = f (P p) := by
    intro p hp
    let y := above x 3 p.1
    have h : y p.2.1.1 < ((8 : ℕ) : ℤ) ∧ y p.2.1.2 < ((8 : ℕ) : ℤ) := by
      unfold y
      have hu := hb p hp p.2.1.1
      have hv := hb p hp p.2.1.2
      omega
    have he : fieldPlaq (fieldOver x U) y p.2.1.1 p.2.1.2 = plaquetteHolonomy4D U p := by
      unfold fieldPlaq fieldOver plaquetteHolonomy4D
      dsimp only
      rw [under_add_single, under_add_single, show under x y = p.1 from under_above _ _ _]
    change 2 - χ (plaquetteHolonomy4D U p) =
      if y p.2.1.1 < ((8 : ℕ) : ℤ) ∧ y p.2.1.2 < ((8 : ℕ) : ℤ)
      then defect (fun z i ↦ quat (fieldOver x U z i)) y p.2.1.1 p.2.1.2 ^ 2 else 0
    rw [ite_eq_left h, ← he, charPlaq_eq_two_sub, norm_quat_fieldPlaq, sub_sub_cancel]
  calc
    _ = ∑ p ∈ B, f (P p) := Finset.sum_congr rfl hf
    _ = ∑ a ∈ B.image P, f a := (Finset.sum_image hinj).symm
    _ ≤ ∑ a ∈ I ×ˢ (Finset.univ : Finset Plane), f a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun a _ _ ↦
        boxEnergy_term_nonneg (fun y i ↦ quat (fieldOver x U y i)) 8 a.1 a.2
    _ = _ := Finset.sum_product I Finset.univ f

/-- The physical single-window bound. The held exterior and every incoming
factor with the indicated log oscillation are arbitrary. Neither the chosen
plaquette direction nor the coupling enters the constants. -/
theorem six_at_every_outside {s rate : ℝ}
    (hrate : 0 ≤ rate) (hs : rate < 1089 / 50 - 2 * s - 26 / 25 * s ^ 2) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
      [∀ μ, NeZero (Nc μ)] (x : Site4D Nf) (σ : Equiv.Perm (Fin 4))
      (T : Link4D Nf → Prop) [DecidablePred T] (h f : (Link4D Nf → SU2Group) → ℝ)
      (β b : ℝ) (Vc : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group),
      (∀ μ, 16 < Nf μ) → (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink x R e → T e) →
      Continuous h → (∀ V, 0 < h V) → Measurable f → (∀ V, 0 ≤ f V) → (∀ V, f V ≤ 1) →
      (∀ V, 0 < f V → six x σ V ≤ s) → 0 ≤ β →
      (∀ V W : Link4D Nf → SU2Group, (∀ e, ¬ BallLink x R e → V e = W e) → h V ≤ Real.exp b * h W) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun V ↦ wilsonBoltzmann4D χ β V * h V) T f Vc U ≤ C * Real.exp (b - β * rate) := by
  classical
  let δ := (1089 / 50 - 2 * s - 26 / 25 * s ^ 2) - rate
  have hδ : 0 < δ := sub_pos.mpr hs
  obtain ⟨R, hsave⟩ := save_box (D := rate + δ/2) (ε := δ/2) (by positivity) (by positivity)
  have hc : Continuous χ := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨C, hC, hall⟩ := price_of_saving hc hδ rate ((2 * R) ^ 4 * 4)
  refine ⟨R, C, hC, ?_⟩
  intro Nf Nc _ _ x σ T _ h f β b Vc U h16 hN hT hh hpos hfm hf0 hf1 hsup hβ hb
  have hW : Continuous fun V : Link4D Nf → SU2Group ↦ wilsonBoltzmann4D χ β V * h V :=
    (continuous_wilsonBoltzmann4D SU2Group hc β).mul hh
  refine setMean_le_of_inner hW (fun V ↦ mul_pos (Real.exp_pos _) (hpos V)) (BallLink x R) T hT
    hfm (B := 1) (fun V ↦ by rw [abs_of_nonneg (hf0 V)]; exact hf1 V) Vc (fun U₀ ↦ ?_) U
  refine hall Nf Nc (BallLink x R) h f β b Vc U₀ (card_ballLink_le x R) hh hpos hfm hf0 hf1 hβ
    (fun V W hv hw ↦ hb V W fun e he ↦ (hv e he).trans (hw e he).symm) fun V hV hf ↦ ?_
  have h5 : ∀ μ, 5 ≤ Nf μ := fun μ ↦ by have := h16 μ; omega
  have he := (six_charge h5 x σ V (hsup V hf)).trans (mass_le_lifted h16 x V)
  obtain ⟨r, hr, u, hu, hgain⟩ := hsave (fieldOver x V) (by unfold δ; linarith only [he])
  have change_sum := sum_down_sub (x₀ := x) (R := r) (fun μ ↦ by have := hN μ; omega) χ hu
  refine ⟨down x r u, fun e hn ↦ ?_, by linarith only [hgain, change_sum]⟩
  exact (down_off hu (fun he ↦ hn (ballLink_mono hr he))).trans (hV e hn)

/-- The exact exponent used for the remote layers. -/
theorem tenth_margin : (0 : ℝ) ≤ 53899/2500 ∧
    (53899/2500 : ℝ) < 1089/50 - 2*(1/10) - 26/25*(1/10)^2 ∧
    4 < (53899/2500 : ℝ) * (11 / (6 * (22/7)^2)) := by norm_num

end

end Aperanton.SixStaplesAtEveryOutsideOfAFreeWilsonWindow4D
