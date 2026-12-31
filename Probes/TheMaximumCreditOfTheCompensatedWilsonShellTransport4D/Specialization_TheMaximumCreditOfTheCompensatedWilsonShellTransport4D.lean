import Aperanton.TheMaximumCreditOfTheCompensatedWilsonShellTransport4D

open Aperanton.WilsonPriceTransport4D
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont edge_range)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.WilsonWallDrift4D (vWall)
open Aperanton.WilsonTransportLoss4D (twelve price_le limitCost tiny)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

open Aperanton.WilsonReturnBand4D (touches ratio)
open Aperanton.WilsonInnerRecord4D (shell)
open Aperanton.WilsonWallCutoff4D (late_geometry)

open Aperanton.SignedOrderWilson4D (cleanPrice)
open Aperanton.WilsonWallDrift4D (allEnds)
open Aperanton.HeldOriginWilson4D (origin)
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)

-- Each side uses the normalizer of its own pinned parent.
example (β : ℝ) (R d : ℕ) (x : Λ) (c : Bool → ℝ)
    (V W : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := source β R c (fun _ : Fin 1 ↦ false) (fun _ ↦ false) (fun _ ↦ x)
    let T := inward R d x
    let w := fun U ↦ fasten T blank U
    let F := fun U ↦ parent β (w U) (fun X ↦ tilt H t X * H X) / parent β (w U) (tilt H t)
    (∀ U, 0 < parent β (w U) (tilt H t)) ∧
      F V - F W ≤ localPrice β H blank T ∧
      gain β H blank T V W ≤ localPrice β H blank T ^ 2 := by
  intro H T w F
  have hh : Continuous H := source_cont _ _ _ _ _ _
  exact ⟨fun U ↦ denominator_pos β t hh (w U),
    redraw_sub_le_localPrice β hh blank T V W ht,
    gain_le_localPrice_sq β hh blank T V W⟩

example (β : ℝ) (R d : ℕ) (x : Λ) (c : Bool → ℝ)
    (V W : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := source β R c (fun _ : Fin 1 ↦ false) (fun _ ↦ true) (fun _ ↦ x)
    let T := inward R d x
    let w := fun U ↦ fasten T blank U
    let F := fun U ↦ parent β (w U) (fun X ↦ tilt H t X * H X) / parent β (w U) (tilt H t)
    (∀ U, 0 < parent β (w U) (tilt H t)) ∧
      F V - F W ≤ localPrice β H blank T ∧
      gain β H blank T V W ≤ localPrice β H blank T ^ 2 := by
  intro H T w F
  have hh : Continuous H := source_cont _ _ _ _ _ _
  exact ⟨fun U ↦ denominator_pos β t hh (w U),
    redraw_sub_le_localPrice β hh blank T V W ht,
    gain_le_localPrice_sq β hh blank T V W⟩

example (β : ℝ) (R d : ℕ) (x : Λ) (c : Bool → ℝ)
    (V W : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := source β R c (fun _ : Fin 1 ↦ true) (fun _ ↦ false) (fun _ ↦ x)
    let T := inward R d x
    let w := fun U ↦ fasten T blank U
    let F := fun U ↦ parent β (w U) (fun X ↦ tilt H t X * H X) / parent β (w U) (tilt H t)
    (∀ U, 0 < parent β (w U) (tilt H t)) ∧
      F V - F W ≤ localPrice β H blank T ∧
      gain β H blank T V W ≤ localPrice β H blank T ^ 2 := by
  intro H T w F
  have hh : Continuous H := source_cont _ _ _ _ _ _
  exact ⟨fun U ↦ denominator_pos β t hh (w U),
    redraw_sub_le_localPrice β hh blank T V W ht,
    gain_le_localPrice_sq β hh blank T V W⟩

example (β : ℝ) (R d : ℕ) (x : Λ) (c : Bool → ℝ)
    (V W : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := source β R c (fun _ : Fin 1 ↦ true) (fun _ ↦ true) (fun _ ↦ x)
    let T := inward R d x
    let w := fun U ↦ fasten T blank U
    let F := fun U ↦ parent β (w U) (fun X ↦ tilt H t X * H X) / parent β (w U) (tilt H t)
    (∀ U, 0 < parent β (w U) (tilt H t)) ∧
      F V - F W ≤ localPrice β H blank T ∧
      gain β H blank T V W ≤ localPrice β H blank T ^ 2 := by
  intro H T w F
  have hh : Continuous H := source_cont _ _ _ _ _ _
  exact ⟨fun U ↦ denominator_pos β t hh (w U),
    redraw_sub_le_localPrice β hh blank T V W ht,
    gain_le_localPrice_sq β hh blank T V W⟩

example (β : ℝ) (R d : ℕ) (x : Λ) (u v : L → Option G)
    (V W : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := mixed β (fun _ ↦ 0) u v
    let T := outward R d x
    let w := fun U ↦ fasten T u U
    let F := fun U ↦ parent β (w U) (fun X ↦ tilt H t X * H X) / parent β (w U) (tilt H t)
    (∀ U, 0 < parent β (w U) (tilt H t)) ∧
      F V - F W ≤ localPrice β H u T ∧
      gain β H u T V W ≤ localPrice β H u T ^ 2 := by
  intro H T w F
  have hh : Continuous H := edge_cont β u v
  exact ⟨fun U ↦ denominator_pos β t hh (w U),
    redraw_sub_le_localPrice β hh u T V W ht,
    gain_le_localPrice_sq β hh u T V W⟩

example (β : ℝ) (R d : ℕ) (x : Λ) (u v : L → Option G) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (y : Fin n → Λ)
    (V W : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := mixed β (source β R c b σ y) u v
    let T := outward R d x
    let w := fun U ↦ fasten T u U
    let F := fun U ↦ parent β (w U) (fun X ↦ tilt H t X * H X) / parent β (w U) (tilt H t)
    (∀ U, 0 < parent β (w U) (tilt H t)) ∧
      F V - F W ≤ localPrice β H u T ∧
      gain β H u T V W ≤ localPrice β H u T ^ 2 := by
  intro H T w F
  have hh : Continuous H := mixed_cont β (source_cont _ _ _ _ _ _) u v
  exact ⟨fun U ↦ denominator_pos β t hh (w U),
    redraw_sub_le_localPrice β hh u T V W ht,
    gain_le_localPrice_sq β hh u T V W⟩

-- Use the same D, P, exteriors and five masks as the normalized comparison.
set_option maxHeartbeats 1800000 in
-- Elaborate the normalized laws, all masks and the transport terms together.
example {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (V W : Fin n → ℕ → Link4D (cube4 M₂) → G),
    let T := fun j i ↦ inward R i (x j)
    let Z := fun j i ↦ outward R i (x j)
    let B := ∑ j, balance β (localHead β R c (b j) (σ j) (x j)) blank
      (T j) (4 * D) J (V j) (W j)
    allEnds β q (source β R c b σ x) blank (fun i ↦ joined x R (i * D)) ≤ 2 * B ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let O := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (O j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let B' := ∑ j, balance β (edge β (u j) (v j)) (u j) (Z j) (4 * D) J (V j) (W j)
    let S := (∑ j, innerPrice β R (R / 32) c (b j) (σ j) (x j)) +
      ∑ j, outerPrice β R (R / 32) (x j) (u j) (v j)
    (S / 2 ≤ B + B' ∧ B + B' ≤ S) ∧ A ≤ 2 * (B + B') ∧
      C ≤ 6 * (B + B') + ε * n / 4 := by
  obtain ⟨D, P, hD, hP, h⟩ := physical_transport (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D, P, hD, hP, ?_⟩
  intro c ε hε
  filter_upwards [h c ε hε, five_budget (M₁ := M₁) hℓ hδ hb hd hK hP D c] with m h₁ h₂
  intro R β M₂ q J
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  intro n b σ x sep V W T Z B
  have h₃ := h₁.2.2 n b σ x sep V W
  exact ⟨h₃.2.1, fun u v hu hv E he ↦
    ⟨h₂.2.2 n b σ x u v hu hv V W V W, h₃.2.2 u v hu hv E he⟩⟩

end
