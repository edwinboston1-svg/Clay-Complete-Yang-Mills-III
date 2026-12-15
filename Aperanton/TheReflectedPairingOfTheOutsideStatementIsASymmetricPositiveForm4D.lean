/-
  Aperanton.TheReflectedPairingOfTheOutsideStatementIsASymmetricPositiveForm4D
  The pairing of reflection positivity of the outside statement, on sequences of smooth tests
  with compact support at positive times and distinct points: additive and homogeneous in each
  slot, Hermitian, unchanged when a translation along the time axis is moved from one slot to
  the other, not negative on the diagonal.
-/
import Aperanton.SeparatedTensorsOfTheOutsideStatementAreFlatAtCollisions4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The reflected pairing of the outside statement is a symmetric positive form

## What it binds
The clauses `normalized`, `linear`, `euclidean`, `permutation`, `reflectionReal` and
`reflectionPositive` of `WilsonOS.EuclideanAxioms`; `WilsonOS.pairing`,
`WilsonOS.reflectedProduct`, `WilsonOS.translate`, `WilsonOS.Flat`, `WilsonOS.PositiveTime`;
the derivatives of a test with a closed carrier (root 1271, `good_partialDeriv`).

## The class of tests
`CarriedIn U F`: the test `F` is smooth and its support lies in a compact set inside `U`.
`CarriedPos F`: `U` is the set of configurations of distinct points at positive times.
`CarriedSeq Φ`: every `Φ n` is `CarriedPos` and finitely many `Φ n` are not zero.

## What it proves
* `RP1` (`flatOutside_of_carriedIn`): a test carried in `U` is `FlatOutside U`.
* `RP2` (`carried_reflectedProduct`): the reflected product of two tests carried at positive
  times is carried by configurations of distinct points; it is `Flat`.
  `carried_translate`: a translation forward along the time axis keeps `CarriedPos`.
  `carried_tensor`: the tensor of a separated family carried by `0 < x 3` is `CarriedPos`.
* `RP3` (`S_zero`, `S_add`, `S_smul`, `S_translate`, `S_reindex`, `S_reflectConj`): FROM the
  Euclidean axioms: the Schwinger function of every order, zero included, is additive and
  homogeneous on flat tests, invariant under a translation of all points, invariant under a
  renumbering of the points, and conjugated by the reflected conjugate.
* `RP4` (`pairing_add_left`, `pairing_add_right`, `pairing_smul_left`, `pairing_smul_right`):
  the pairing is additive and real-homogeneous in each slot on carried sequences.
* `RP5` (`pairing_conj_symm`): the pairing is Hermitian: `pairing S Ψ Φ` is the conjugate of
  `pairing S Φ Ψ`.
* `RP6` (`pairing_translate`): a translation forward along the time axis moves from the first
  slot to the second.
* `RP7` (`pairing_self_nonneg`): the pairing of a carried sequence with itself has real part
  not negative (the clause `reflectionPositive`).
* `RP8` (`pairing_single`): the pairing of two sequences with one term each is one Schwinger
  function of the reflected product.

## From which hypotheses
`WilsonOS.EuclideanAxioms S`, a clause of the outside statement, in every statement on `S`.
-/

namespace Aperanton.OutsidePairing

open Filter Topology Set
open scoped ContDiff ENNReal ComplexConjugate
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat

noncomputable section

variable {n : ℕ}

/-! ## Part 1. Tests carried by a compact set -/

/-- A test that is smooth and whose support lies in a compact set inside `U`. -/
def CarriedIn (U : Set (WilsonOS.Config n)) (F : WilsonOS.Test n) : Prop :=
  ContDiff ℝ ∞ F ∧ ∃ K : Set (WilsonOS.Config n), IsCompact K ∧ tsupport F ⊆ K ∧ K ⊆ U

/-- A test carried by configurations of distinct points at positive times. -/
abbrev CarriedPos (F : WilsonOS.Test n) : Prop :=
  CarriedIn {x : WilsonOS.Config n | Function.Injective x ∧ ∀ i, 0 < x i 3} F

/-- A test carried by configurations of distinct points. -/
abbrev CarriedInj (F : WilsonOS.Test n) : Prop :=
  CarriedIn {x : WilsonOS.Config n | Function.Injective x} F

theorem carriedIn_zero (U : Set (WilsonOS.Config n)) : CarriedIn U (0 : WilsonOS.Test n) :=
  ⟨(contDiff_const : ContDiff ℝ ∞ fun _ : WilsonOS.Config n => (0 : ℂ)), ∅, isCompact_empty,
    (tsupport_eq_empty_iff.mpr rfl).le, empty_subset _⟩

theorem CarriedIn.add {U : Set (WilsonOS.Config n)} {F G : WilsonOS.Test n}
    (hF : CarriedIn U F) (hG : CarriedIn U G) : CarriedIn U (F + G) := by
  obtain ⟨KF, hKF, hsF, hUF⟩ := hF.2
  obtain ⟨KG, hKG, hsG, hUG⟩ := hG.2
  refine ⟨hF.1.add hG.1, KF ∪ KG, hKF.union hKG, ?_, union_subset hUF hUG⟩
  refine closure_minimal (fun x hx => ?_) (hKF.union hKG).isClosed
  by_contra hmem
  rw [mem_union, not_or] at hmem
  apply hx
  have h1 : F x = 0 := image_eq_zero_of_notMem_tsupport fun h => hmem.1 (hsF h)
  have h2 : G x = 0 := image_eq_zero_of_notMem_tsupport fun h => hmem.2 (hsG h)
  rw [Pi.add_apply, h1, h2, add_zero]

theorem CarriedIn.smul {U : Set (WilsonOS.Config n)} {F : WilsonOS.Test n}
    (hF : CarriedIn U F) (c : ℂ) : CarriedIn U (c • F) := by
  obtain ⟨K, hK, hs, hU⟩ := hF.2
  refine ⟨hF.1.const_smul c, K, hK, ?_, hU⟩
  refine closure_minimal (fun x hx => ?_) hK.isClosed
  by_contra hmem
  apply hx
  have h1 : F x = 0 := image_eq_zero_of_notMem_tsupport fun h => hmem (hs h)
  rw [Pi.smul_apply, h1, smul_zero]

/-- The action of a real number on a test is the action of the same complex number. -/
theorem real_smul_test (c : ℝ) (F : WilsonOS.Test n) : c • F = (c : ℂ) • F := by
  funext x
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- **`RP1`.** A test carried in `U` is flat outside `U`: smooth, every seminorm finite, every
partial derivative zero outside `U`. -/
theorem flatOutside_of_carriedIn {U : Set (WilsonOS.Config n)} {F : WilsonOS.Test n}
    (hF : CarriedIn U F) : WilsonOS.FlatOutside U F := by
  obtain ⟨K, hKc, hsK, hKU⟩ := hF.2
  have hKcl : IsClosed K := hKc.isClosed
  have hgood : ContDiff ℝ ∞ F ∧ tsupport F ⊆ K := ⟨hF.1, hsK⟩
  have hder := fun α : WilsonOS.Index n => good_partialDeriv hKcl α hgood
  refine ⟨hgood.1, fun k _ => ?_, fun x hx α => ?_⟩
  · have hweight : Continuous fun x : WilsonOS.Config n =>
        (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) := by
      refine Continuous.rpow_const ?_ fun x => Or.inr (by positivity)
      exact continuous_const.add (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (continuous_apply i)).pow 2)
    have hbd : ∀ α : WilsonOS.Index n, ∃ C : ℝ, ∀ x : WilsonOS.Config n,
        (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α F x‖ ≤ C := by
      intro α
      have hcont : Continuous fun x : WilsonOS.Config n =>
          (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α F x‖ :=
        hweight.mul (hder α).1.continuous.norm
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun x => ?_⟩
      by_cases hxK : x ∈ K
      · have h := hC x hxK
        rw [Real.norm_eq_abs] at h
        exact (le_abs_self _).trans (h.trans (le_max_left _ _))
      · have hz : WilsonOS.partialDeriv α F x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem => hxK ((hder α).2 hmem)
        rw [hz, norm_zero, mul_zero]
        exact le_max_right _ _
    choose C hC using hbd
    have hfin := finite_index_le n k
    have hle : WilsonOS.seminorm k F ≤ ENNReal.ofReal (∑ α ∈ hfin.toFinset, max (C α) 0) := by
      unfold WilsonOS.seminorm
      refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
      refine ENNReal.ofReal_le_ofReal ((hC α x).trans ((le_max_left (C α) 0).trans ?_))
      exact Finset.single_le_sum (f := fun β => max (C β) 0) (fun _ _ => le_max_right _ _)
        (hfin.mem_toFinset.mpr hα)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · exact image_eq_zero_of_notMem_tsupport fun hmem => hx (hKU ((hder α).2 hmem))

theorem flat_of_carriedInj {F : WilsonOS.Test n} (hF : CarriedInj F) : WilsonOS.Flat F :=
  flatOutside_of_carriedIn hF

theorem positiveTime_of_carriedPos {F : WilsonOS.Test n} (hF : CarriedPos F) :
    WilsonOS.PositiveTime F :=
  flatOutside_of_carriedIn hF

/-! ## Part 2. The reflection, the reflected product, the translation, the tensor -/

theorem reflect_reflect (y : Point) : WilsonOS.reflect (WilsonOS.reflect y) = y := by
  funext μ
  fin_cases μ <;> simp [WilsonOS.reflect]

theorem reflect_three (y : Point) : WilsonOS.reflect y 3 = -y 3 := by
  simp [WilsonOS.reflect]

theorem reflect_add_single (y : Point) (t : ℝ) :
    WilsonOS.reflect (y + Pi.single 3 t) = WilsonOS.reflect y - Pi.single 3 t := by
  funext μ
  fin_cases μ
  · simp [WilsonOS.reflect]
  · simp [WilsonOS.reflect]
  · simp [WilsonOS.reflect]
  · simp only [WilsonOS.reflect]
    simp
    ring

theorem contDiff_reflect : ContDiff ℝ ∞ WilsonOS.reflect := by
  refine contDiff_pi.mpr fun μ => ?_
  fin_cases μ
  · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4) : ContDiff ℝ ∞ fun y : Point => y 0)
  · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4) : ContDiff ℝ ∞ fun y : Point => y 1)
  · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4) : ContDiff ℝ ∞ fun y : Point => y 2)
  · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)).neg :
      ContDiff ℝ ∞ fun y : Point => -y 3)

variable {p q : ℕ}

/-- The configuration made of a reflected left block and a right block. -/
def glue (a : WilsonOS.Config p) (b : WilsonOS.Config q) : WilsonOS.Config (p + q) :=
  Fin.append (fun i => WilsonOS.reflect (a i)) b

theorem glue_left (a : WilsonOS.Config p) (b : WilsonOS.Config q) (i : Fin p) :
    glue a b (Fin.castAdd q i) = WilsonOS.reflect (a i) := by
  simp only [glue, Fin.append_left]

theorem glue_right (a : WilsonOS.Config p) (b : WilsonOS.Config q) (j : Fin q) :
    glue a b (Fin.natAdd p j) = b j := by
  simp only [glue, Fin.append_right]

theorem continuous_glue :
    Continuous fun ab : WilsonOS.Config p × WilsonOS.Config q => glue ab.1 ab.2 := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    simp only [glue_left]
    exact contDiff_reflect.continuous.comp ((continuous_apply i).comp continuous_fst)
  | right j =>
    simp only [glue_right]
    exact (continuous_apply j).comp continuous_snd

theorem contDiff_reflectedProduct {F : WilsonOS.Test p} {G : WilsonOS.Test q}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (WilsonOS.reflectedProduct F G) := by
  have h1 : ContDiff ℝ ∞ fun z : WilsonOS.Config (p + q) =>
      Complex.conjCLE (F fun i => WilsonOS.reflect (z (Fin.castAdd q i))) :=
    Complex.conjCLE.contDiff.comp (hF.comp (contDiff_pi.mpr fun i =>
      contDiff_reflect.comp (contDiff_apply ℝ (fun _ : Fin (p + q) => Point) (Fin.castAdd q i))))
  have h2 : ContDiff ℝ ∞ fun z : WilsonOS.Config (p + q) => G fun j => z (Fin.natAdd p j) :=
    hG.comp (contDiff_pi.mpr fun j =>
      contDiff_apply ℝ (fun _ : Fin (p + q) => Point) (Fin.natAdd p j))
  exact h1.mul h2

/-- **`RP2`.** The reflected product of two tests carried at positive times is carried by
configurations of distinct points. -/
theorem carried_reflectedProduct {F : WilsonOS.Test p} {G : WilsonOS.Test q}
    (hF : CarriedPos F) (hG : CarriedPos G) : CarriedInj (WilsonOS.reflectedProduct F G) := by
  obtain ⟨KF, hKF, hsF, hUF⟩ := hF.2
  obtain ⟨KG, hKG, hsG, hUG⟩ := hG.2
  have hKc : IsCompact ((fun ab : WilsonOS.Config p × WilsonOS.Config q => glue ab.1 ab.2) ''
      (KF ×ˢ KG)) := (hKF.prod hKG).image continuous_glue
  refine ⟨contDiff_reflectedProduct hF.1 hG.1, _, hKc, ?_, ?_⟩
  · refine closure_minimal (fun z hz => ?_) hKc.isClosed
    have hzF : F (fun i => WilsonOS.reflect (z (Fin.castAdd q i))) ≠ 0 := by
      intro h0
      apply hz
      simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, h0, map_zero, zero_mul]
    have hzG : G (fun j => z (Fin.natAdd p j)) ≠ 0 := by
      intro h0
      apply hz
      simp only [WilsonOS.reflectedProduct, h0, mul_zero]
    refine ⟨(fun i => WilsonOS.reflect (z (Fin.castAdd q i)), fun j => z (Fin.natAdd p j)),
      ⟨hsF (subset_tsupport _ hzF), hsG (subset_tsupport _ hzG)⟩, ?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => simp only [glue_left, reflect_reflect]
    | right j => simp only [glue_right]
  · rintro z ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    obtain ⟨hainj, hapos⟩ := hUF ha
    obtain ⟨hbinj, hbpos⟩ := hUG hb
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [glue_left] at hij
        have h1 : a i = a j := by
          have h := congrArg WilsonOS.reflect hij
          simpa only [reflect_reflect] using h
        rw [hainj h1]
      | right j =>
        simp only [glue_left, glue_right] at hij
        have h3 := congrFun hij 3
        rw [reflect_three] at h3
        have h4 := hapos i
        have h5 := hbpos j
        linarith
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [glue_left, glue_right] at hij
        have h3 := congrFun hij 3
        rw [reflect_three] at h3
        have h4 := hapos j
        have h5 := hbpos i
        linarith
      | right j =>
        simp only [glue_right] at hij
        rw [hbinj hij]

/-- A translation forward along the time axis keeps the carrier at positive times. -/
theorem carried_translate {F : WilsonOS.Test n} (hF : CarriedPos F) {t : ℝ} (ht : 0 ≤ t) :
    CarriedPos (WilsonOS.translate (Pi.single 3 t) F) := by
  obtain ⟨K, hK, hs, hU⟩ := hF.2
  have hmv : Continuous fun x : WilsonOS.Config n => fun i => x i + (Pi.single 3 t : Point) :=
    continuous_pi fun i => (continuous_apply i).add continuous_const
  have hKc := hK.image hmv
  refine ⟨?_, _, hKc, ?_, ?_⟩
  · exact hF.1.comp (contDiff_pi.mpr fun i =>
      (contDiff_apply ℝ (fun _ : Fin n => Point) i).sub contDiff_const)
  · refine closure_minimal (fun x hx => ?_) hKc.isClosed
    have hx' : F (fun i => x i - Pi.single 3 t) ≠ 0 := hx
    refine ⟨fun i => x i - Pi.single 3 t, hs (subset_tsupport F (Function.mem_support.mpr hx')), ?_⟩
    funext i
    exact sub_add_cancel _ _
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨hinj, hpos⟩ := hU hy
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hij' : y i + (Pi.single 3 t : Point) = y j + Pi.single 3 t := hij
      exact hinj (add_right_cancel hij')
    · have h3 : (y i + (Pi.single 3 t : Point)) 3 = y i 3 + t := by simp
      have h4 := hpos i
      change 0 < (y i + (Pi.single 3 t : Point)) 3
      rw [h3]
      linarith

/-- The tensor of a separated family carried by positive times is carried at positive times and
distinct points. -/
theorem carried_tensor {f : Fin n → Point → ℝ} (hf : Separated f)
    (hpos : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) : CarriedPos (WilsonOS.tensor f) := by
  refine ⟨contDiff_tensor hf, supportBox f, isCompact_supportBox hf,
    tsupport_tensor_subset f (isCompact_supportBox hf).isClosed,
    fun x hx => ⟨?_, fun i => hpos i (hx i (Set.mem_univ i))⟩⟩
  intro i j hij
  by_contra hne
  have hi : x i ∈ tsupport (f i) := hx i (Set.mem_univ i)
  have hj : x j ∈ tsupport (f j) := hx j (Set.mem_univ j)
  rw [← hij] at hj
  exact (Set.disjoint_left.mp (hf.2 hne)) hi hj

/-! ## Part 3. The Schwinger functions on flat tests of every order -/

variable {S : WilsonOS.Family}

/-- **`RP3`, zero.** -/
theorem S_zero (hS : WilsonOS.EuclideanAxioms S) (N : ℕ) : S N (0 : WilsonOS.Test N) = 0 := by
  cases N with
  | zero =>
    rw [hS.normalized]
    rfl
  | succ m =>
    have hflat : WilsonOS.Flat (0 : WilsonOS.Test (m + 1)) :=
      flatOutside_of_carriedIn (carriedIn_zero _)
    have h := hS.linear m 0 0 0 0 hflat hflat
    simpa using h

/-- **`RP3`, additivity.** -/
theorem S_add (hS : WilsonOS.EuclideanAxioms S) (N : ℕ) {A B : WilsonOS.Test N}
    (hA : WilsonOS.Flat A) (hB : WilsonOS.Flat B) : S N (A + B) = S N A + S N B := by
  cases N with
  | zero =>
    rw [hS.normalized, hS.normalized, hS.normalized]
    rfl
  | succ m =>
    have h := hS.linear m A B 1 1 hA hB
    simpa using h

/-- **`RP3`, homogeneity.** -/
theorem S_smul (hS : WilsonOS.EuclideanAxioms S) (N : ℕ) (c : ℂ) {A : WilsonOS.Test N}
    (hA : WilsonOS.Flat A) : S N (c • A) = c * S N A := by
  cases N with
  | zero =>
    rw [hS.normalized, hS.normalized]
    rfl
  | succ m =>
    have h := hS.linear m A A c 0 hA hA
    simpa using h

/-- **`RP3`, translation.** -/
theorem S_translate (hS : WilsonOS.EuclideanAxioms S) (N : ℕ) {A : WilsonOS.Test N}
    (hA : WilsonOS.Flat A) (v : Point) : S N (fun x => A fun i => x i - v) = S N A := by
  cases N with
  | zero =>
    rw [hS.normalized, hS.normalized]
    congr 1
    funext i
    exact i.elim0
  | succ m =>
    have h := hS.euclidean m A hA 1 (one_mem _) v
    simpa using h

/-- **`RP3`, renumbering.** -/
theorem S_reindex (hS : WilsonOS.EuclideanAxioms S) {a b : ℕ} (e : Fin a ≃ Fin b)
    {A : WilsonOS.Test a} (hA : WilsonOS.Flat A) : S b (fun w => A fun i => w (e i)) = S a A := by
  have h : a = b := by simpa using Fintype.card_congr e
  subst h
  cases a with
  | zero =>
    rw [hS.normalized, hS.normalized]
    exact congrArg A (Subsingleton.elim _ _)
  | succ k => exact hS.permutation k A hA e

/-- **`RP3`, reflection.** -/
theorem S_reflectConj (hS : WilsonOS.EuclideanAxioms S) (N : ℕ) {A : WilsonOS.Test N}
    (hA : WilsonOS.Flat A) : S N (WilsonOS.reflectConj A) = conj (S N A) := by
  cases N with
  | zero =>
    rw [hS.normalized, hS.normalized]
    exact congrArg (fun c : WilsonOS.Config 0 => conj (A c)) (Subsingleton.elim _ _)
  | succ m => exact hS.reflectionReal m A hA

/-! ## Part 4. The algebra of the reflected product -/

theorem rp_zero_left (G : WilsonOS.Test q) :
    WilsonOS.reflectedProduct (0 : WilsonOS.Test p) G = 0 := by
  funext z
  simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, Pi.zero_apply, map_zero, zero_mul]

theorem rp_zero_right (F : WilsonOS.Test p) :
    WilsonOS.reflectedProduct F (0 : WilsonOS.Test q) = 0 := by
  funext z
  simp only [WilsonOS.reflectedProduct, Pi.zero_apply, mul_zero]

theorem rp_add_left (F F' : WilsonOS.Test p) (G : WilsonOS.Test q) :
    WilsonOS.reflectedProduct (F + F') G =
      WilsonOS.reflectedProduct F G + WilsonOS.reflectedProduct F' G := by
  funext z
  simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, Pi.add_apply, map_add, add_mul]

theorem rp_add_right (F : WilsonOS.Test p) (G G' : WilsonOS.Test q) :
    WilsonOS.reflectedProduct F (G + G') =
      WilsonOS.reflectedProduct F G + WilsonOS.reflectedProduct F G' := by
  funext z
  simp only [WilsonOS.reflectedProduct, Pi.add_apply, mul_add]

theorem rp_smul_left (c : ℝ) (F : WilsonOS.Test p) (G : WilsonOS.Test q) :
    WilsonOS.reflectedProduct (c • F) G = (c : ℂ) • WilsonOS.reflectedProduct F G := by
  funext z
  simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, smul_eq_mul, mul_assoc]

theorem rp_smul_right (c : ℝ) (F : WilsonOS.Test p) (G : WilsonOS.Test q) :
    WilsonOS.reflectedProduct F (c • G) = (c : ℂ) • WilsonOS.reflectedProduct F G := by
  funext z
  simp only [WilsonOS.reflectedProduct, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- A translation along the time axis in the first slot is the translation in the second slot
followed by a translation of all points. -/
theorem rp_translate_left (F : WilsonOS.Test p) (G : WilsonOS.Test q) (t : ℝ) :
    WilsonOS.reflectedProduct (WilsonOS.translate (Pi.single 3 t) F) G =
      fun z => WilsonOS.reflectedProduct F (WilsonOS.translate (Pi.single 3 t) G)
        (fun i => z i - (-(Pi.single 3 t : Point))) := by
  funext z
  simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, WilsonOS.translate, sub_neg_eq_add,
    reflect_add_single, add_sub_cancel_right]

/-- The reflected conjugate of a reflected product is the reflected product in the other order,
with the two blocks of points exchanged. -/
theorem rp_flip (F : WilsonOS.Test p) (G : WilsonOS.Test q) :
    WilsonOS.reflectConj (WilsonOS.reflectedProduct F G) =
      fun z => WilsonOS.reflectedProduct G F (fun i => z (finAddFlip i)) := by
  funext z
  simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, map_mul, Complex.conj_conj,
    reflect_reflect, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  ring

/-! ## Part 5. The pairing on carried sequences -/

/-- A sequence of tests, each carried at positive times and distinct points, finitely many not
zero. -/
def CarriedSeq (Φ : WilsonOS.Sequence) : Prop :=
  (∀ m, CarriedPos (Φ m)) ∧ {m | Φ m ≠ 0}.Finite

theorem carriedSeq_zero : CarriedSeq (0 : WilsonOS.Sequence) :=
  ⟨fun _ => carriedIn_zero _, by simp⟩

theorem carriedSeq_add {Φ Ψ : WilsonOS.Sequence} (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) :
    CarriedSeq (Φ + Ψ) := by
  refine ⟨fun m => (hΦ.1 m).add (hΨ.1 m), (hΦ.2.union hΨ.2).subset fun m hm => ?_⟩
  by_contra hcon
  rw [mem_union, not_or] at hcon
  apply hm
  have h1 : Φ m = 0 := not_not.mp hcon.1
  have h2 : Ψ m = 0 := not_not.mp hcon.2
  rw [Pi.add_apply, h1, h2, add_zero]

theorem carriedSeq_smul (c : ℝ) {Φ : WilsonOS.Sequence} (hΦ : CarriedSeq Φ) :
    CarriedSeq (c • Φ) := by
  refine ⟨fun m => ?_, hΦ.2.subset fun m hm h0 => hm ?_⟩
  · rw [Pi.smul_apply, real_smul_test]
    exact (hΦ.1 m).smul _
  · rw [Pi.smul_apply, h0, smul_zero]

theorem carriedSeq_single {F : WilsonOS.Test p} (hF : CarriedPos F) :
    CarriedSeq (Pi.single p F : WilsonOS.Sequence) := by
  refine ⟨fun m => ?_, (Set.finite_singleton p).subset fun m hm => ?_⟩
  · by_cases h : m = p
    · subst h
      rw [Pi.single_eq_same]
      exact hF
    · rw [Pi.single_eq_of_ne h]
      exact carriedIn_zero _
  · by_contra hne
    exact hm (Pi.single_eq_of_ne hne F)

theorem carriedSeq_translate {Φ : WilsonOS.Sequence} (hΦ : CarriedSeq Φ) {t : ℝ} (ht : 0 ≤ t) :
    CarriedSeq (fun m => WilsonOS.translate (Pi.single 3 t) (Φ m)) := by
  refine ⟨fun m => carried_translate (hΦ.1 m) ht, hΦ.2.subset fun m hm h0 => hm ?_⟩
  change WilsonOS.translate (Pi.single 3 t) (Φ m) = 0
  rw [h0]
  rfl

theorem admissible_of_carriedSeq {Φ : WilsonOS.Sequence} (hΦ : CarriedSeq Φ) :
    WilsonOS.Admissible Φ :=
  ⟨fun m => positiveTime_of_carriedPos (hΦ.1 (m + 1)), hΦ.2⟩

theorem flat_rp {Φ Ψ : WilsonOS.Sequence} (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ)
    (r : ℕ × ℕ) : WilsonOS.Flat (WilsonOS.reflectedProduct (Φ r.1) (Ψ r.2)) :=
  flat_of_carriedInj (carried_reflectedProduct (hΦ.1 r.1) (hΨ.1 r.2))

theorem support_term_finite (hS : WilsonOS.EuclideanAxioms S) {Φ Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) :
    (Function.support fun r : ℕ × ℕ =>
      S (r.1 + r.2) (WilsonOS.reflectedProduct (Φ r.1) (Ψ r.2))).Finite := by
  refine (hΦ.2.prod hΨ.2).subset fun r hr => ?_
  rw [Function.mem_support] at hr
  refine ⟨fun h0 => hr ?_, fun h0 => hr ?_⟩
  · rw [h0, rp_zero_left, S_zero hS]
  · rw [h0, rp_zero_right, S_zero hS]

/-- **`RP4`, the first slot, sums.** -/
theorem pairing_add_left (hS : WilsonOS.EuclideanAxioms S) {Φ Φ' Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΦ' : CarriedSeq Φ') (hΨ : CarriedSeq Ψ) :
    WilsonOS.pairing S (Φ + Φ') Ψ = WilsonOS.pairing S Φ Ψ + WilsonOS.pairing S Φ' Ψ := by
  unfold WilsonOS.pairing
  rw [← finsum_add_distrib (support_term_finite hS hΦ hΨ) (support_term_finite hS hΦ' hΨ)]
  refine finsum_congr fun r => ?_
  rw [Pi.add_apply, rp_add_left, S_add hS _ (flat_rp hΦ hΨ r) (flat_rp hΦ' hΨ r)]

/-- **`RP4`, the second slot, sums.** -/
theorem pairing_add_right (hS : WilsonOS.EuclideanAxioms S) {Φ Ψ Ψ' : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) (hΨ' : CarriedSeq Ψ') :
    WilsonOS.pairing S Φ (Ψ + Ψ') = WilsonOS.pairing S Φ Ψ + WilsonOS.pairing S Φ Ψ' := by
  unfold WilsonOS.pairing
  rw [← finsum_add_distrib (support_term_finite hS hΦ hΨ) (support_term_finite hS hΦ hΨ')]
  refine finsum_congr fun r => ?_
  rw [Pi.add_apply, rp_add_right, S_add hS _ (flat_rp hΦ hΨ r) (flat_rp hΦ hΨ' r)]

/-- **`RP4`, the first slot, real multiples.** -/
theorem pairing_smul_left (hS : WilsonOS.EuclideanAxioms S) (c : ℝ) {Φ Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) :
    WilsonOS.pairing S (c • Φ) Ψ = (c : ℂ) * WilsonOS.pairing S Φ Ψ := by
  unfold WilsonOS.pairing
  rw [mul_finsum]
  refine finsum_congr fun r => ?_
  rw [Pi.smul_apply, rp_smul_left, S_smul hS _ _ (flat_rp hΦ hΨ r)]

/-- **`RP4`, the second slot, real multiples.** -/
theorem pairing_smul_right (hS : WilsonOS.EuclideanAxioms S) (c : ℝ) {Φ Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) :
    WilsonOS.pairing S Φ (c • Ψ) = (c : ℂ) * WilsonOS.pairing S Φ Ψ := by
  unfold WilsonOS.pairing
  rw [mul_finsum]
  refine finsum_congr fun r => ?_
  rw [Pi.smul_apply, rp_smul_right, S_smul hS _ _ (flat_rp hΦ hΨ r)]

/-- The Schwinger function of a reflected product in the other order is the conjugate. -/
theorem S_rp_swap (hS : WilsonOS.EuclideanAxioms S) {F : WilsonOS.Test p} {G : WilsonOS.Test q}
    (hF : CarriedPos F) (hG : CarriedPos G) :
    S (q + p) (WilsonOS.reflectedProduct G F) =
      conj (S (p + q) (WilsonOS.reflectedProduct F G)) := by
  have hFG : WilsonOS.Flat (WilsonOS.reflectedProduct F G) :=
    flat_of_carriedInj (carried_reflectedProduct hF hG)
  have hGF : WilsonOS.Flat (WilsonOS.reflectedProduct G F) :=
    flat_of_carriedInj (carried_reflectedProduct hG hF)
  rw [← S_reflectConj hS _ hFG, rp_flip]
  exact (S_reindex hS finAddFlip hGF).symm

/-- **`RP5`. THE PAIRING IS HERMITIAN.** -/
theorem pairing_conj_symm (hS : WilsonOS.EuclideanAxioms S) {Φ Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) :
    WilsonOS.pairing S Ψ Φ = conj (WilsonOS.pairing S Φ Ψ) := by
  unfold WilsonOS.pairing
  have h1 : conj (∑ᶠ r : ℕ × ℕ, S (r.1 + r.2) (WilsonOS.reflectedProduct (Φ r.1) (Ψ r.2))) =
      ∑ᶠ r : ℕ × ℕ, conj (S (r.1 + r.2) (WilsonOS.reflectedProduct (Φ r.1) (Ψ r.2))) :=
    map_finsum (starRingEnd ℂ) (support_term_finite hS hΦ hΨ)
  have h2 : (∑ᶠ r : ℕ × ℕ, conj (S (r.1 + r.2) (WilsonOS.reflectedProduct (Φ r.1) (Ψ r.2)))) =
      ∑ᶠ r : ℕ × ℕ, conj (S (r.2 + r.1) (WilsonOS.reflectedProduct (Φ r.2) (Ψ r.1))) :=
    (finsum_comp_equiv (Equiv.prodComm ℕ ℕ)
      (f := fun r : ℕ × ℕ =>
        conj (S (r.1 + r.2) (WilsonOS.reflectedProduct (Φ r.1) (Ψ r.2))))).symm
  rw [h1, h2]
  exact finsum_congr fun r => S_rp_swap hS (hΦ.1 r.2) (hΨ.1 r.1)

/-- The real part of the pairing is symmetric. -/
theorem pairing_re_symm (hS : WilsonOS.EuclideanAxioms S) {Φ Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) :
    (WilsonOS.pairing S Φ Ψ).re = (WilsonOS.pairing S Ψ Φ).re := by
  rw [pairing_conj_symm hS hΦ hΨ, Complex.conj_re]

/-- **`RP6`. A TRANSLATION FORWARD ALONG THE TIME AXIS MOVES FROM ONE SLOT TO THE OTHER.** -/
theorem pairing_translate (hS : WilsonOS.EuclideanAxioms S) {Φ Ψ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) (hΨ : CarriedSeq Ψ) {t : ℝ} (ht : 0 ≤ t) :
    WilsonOS.pairing S (fun m => WilsonOS.translate (Pi.single 3 t) (Φ m)) Ψ =
      WilsonOS.pairing S Φ (fun m => WilsonOS.translate (Pi.single 3 t) (Ψ m)) := by
  unfold WilsonOS.pairing
  refine finsum_congr fun r => ?_
  rw [rp_translate_left]
  exact S_translate hS _
    (flat_of_carriedInj (carried_reflectedProduct (hΦ.1 r.1) (carried_translate (hΨ.1 r.2) ht))) _

/-- **`RP7`. THE PAIRING IS NOT NEGATIVE ON THE DIAGONAL.** -/
theorem pairing_self_nonneg (hS : WilsonOS.EuclideanAxioms S) {Φ : WilsonOS.Sequence}
    (hΦ : CarriedSeq Φ) : 0 ≤ (WilsonOS.pairing S Φ Φ).re :=
  (hS.reflectionPositive Φ (admissible_of_carriedSeq hΦ)).2

/-- **`RP8`.** The pairing of two sequences with one term each. -/
theorem pairing_single (hS : WilsonOS.EuclideanAxioms S) (F : WilsonOS.Test p)
    (G : WilsonOS.Test q) :
    WilsonOS.pairing S (Pi.single p F) (Pi.single q G) =
      S (p + q) (WilsonOS.reflectedProduct F G) := by
  unfold WilsonOS.pairing
  rw [finsum_eq_single _ (p, q)]
  · change S (p + q) (WilsonOS.reflectedProduct (Pi.single p F p) (Pi.single q G q)) = _
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · intro r hr
    by_cases h1 : r.1 = p
    · have h2 : r.2 ≠ q := fun h2 => hr (Prod.ext h1 h2)
      rw [Pi.single_eq_of_ne h2, rp_zero_right, S_zero hS]
    · rw [Pi.single_eq_of_ne h1, rp_zero_left, S_zero hS]

end

end Aperanton.OutsidePairing
