import Aperanton.OneRungFourPointRatioEnlargement4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D

/- FORGED CONTROL. A false claim that must be rejected: the enlargement is claimed to HALVE the
   constant (from the four-point inequality over `S_a` with the constant `C`, the inequality
   over `S_a ∪ S_b` with the constant `C / 2`). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b]
    (hdisj : ∀ e : Link4D Nf, S_a e → ¬ S_b e)
    {f g : (Link4D Nf → G) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ U₁ U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₀ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₁))
    (U₁ U₀ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U₀ ≤
      C / 2 * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U₁) :=
  stepSetIntegral_fourPoint_union G hs a β S_a S_b hdisj hf hg Vc C hfour U₁ U₀
