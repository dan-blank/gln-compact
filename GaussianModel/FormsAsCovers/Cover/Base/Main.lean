import GaussianModel.FormsAsCovers.Cover.Base.DegreeEqualsMass
import GaussianModel.FormsAsCovers.Cover.Model.Tropical

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Powers.Bands FormsAsCovers.Close Link GraphMeasures Filter Topology MeasureTheory NumberField
open Over (extra Total Realises)
open Grand.Limit (units Divisors)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {P : Type} (E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) (x : P → Pair n × (ℕ → ℝ))

def IsOrderOf (T : Triple L' Z) (V : P → ℝ) : Prop :=
  T ∈ triples R ∧ ∃ χ, E χ = balance R (base n) T ∧ ∀ p, V p = extra (x p).2 χ + T.deg₁ * (x p).1.det.z + T.deg₂ * (x p).1.det.mirror.z

variable {R} [IsPrincipalIdealRing (𝓞 (Fld n))]

structure IsTrue [Divisors P] {A 𝒯} (D : Period.Base ((boxes (n := base n) R Γ).only A) (total P) 𝒯) : Prop where
  orders : HasOrders (fun p => (x p).1.det) D.order D
  obeys : GraphMeasures.Obeys ((boxes (n := base n) R Γ).only A) 𝒯 (fun p => (x p).1.det) D.order D.fibre ⊤
  nonneg {f V} : IsOrderOf R E x (f, 0, 0) V → 0 ≤ f → 0 ≤ V
  fibre (J : A) : IsOrderOf R E x (0, J.1.div, 0) ((fdeg n * ∫ v, J.1.div v) • D.fibre J)
  le {θ f V p} : θ ∈ weightDominated _ 2 → IsOrderOf R E x (f, 0, 0) V → profileDivisor (n := base n) Γ θ ≤ f → (x p).1.det.z = 0 → D.order p θ ≤ V p
  above {θ} : θ ∈ weightDominated _ 2 → Continuous θ → ∀ ε > 0, ∃ f V, IsOrderOf R E x (f, 0, 0) V ∧ profileDivisor (n := base n) Γ θ ≤ f ∧ |Rules.comass f - ∫ y, θ y| ≤ ε
  near {ψ} : ψ ∈ 𝒯 → ∀ᶠ j in atTop, ∃ θ ∈ D.thetas, (∃ V, IsOrderOf R E x (profileDivisor (n := base n) Γ θ, 0, 0) V) ∧ ∀ y, 2 * |θ y - ψ y| ≤ D.slack j y
  slack (j : ℕ) : ∃ W, Late 2 W ∧ D.slack j = 2 • (W ∘ (flow Γ).pos) ∧ ∀ t, W t ≤ 1 / (j + 1) * Real.exp (-|t| / 8)
  slack_le : ∀ ε > 0, ∀ᶠ j in atTop, ∃ f V, IsTheta R.curve.square f ∧ IsOrderOf R E x (f, 0, 0) V ∧ profileDivisor (n := base n) Γ (D.slack j) ≤ f ∧ Rules.comass f ≤ ε

variable [NeZero n] [IsGauss (Fld n)] (le : legField L (base n) ≤ N.field) (group : Γ.group = Graph.Base.fixing le)
include group

variable (R) in
theorem exists_ready (lie : Z.Lie) : ∃ (𝓕 : Set (flow Γ → ℝ)) (Θ : _) (s : Set (Z → ℝ)), Approximates 𝓕 ∧ s.Countable ∧
    ∀ 𝓔 : Submodule ℝ _, (∀ f ∈ s, IsTheta R.curve.square f → f ∈ 𝓔) → Ready (n := base n) R 𝓔 𝓕 Θ := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  obtain ⟨_, G⟩ := Bands.exists_spectrum R
  obtain ⟨𝓕, count, near, signed⟩ := exists_approximates (n := base n) (Γ := Γ) G (group ▸ isHalf le)
  obtain ⟨⟨Θ, fast, pos, theta, -⟩, Ω, wide, big⟩ := And.intro (exists_profile le R lie le R lie) (exists_slow G)
  choose! b _ _ x y decay using fun θ m => (signed θ m).1
  have move (j : ℤ) := group ▸ (isHalf le).isTheta_move theta j
  exact ⟨𝓕, Θ, _, near, (((count.image b).union (count.image fun θ => profileDivisor (n := base n) Γ θ + b θ)).union
    (Set.countable_range fun j : ℤ => lift Γ.group (Θ <| · - j))).insert Ω, fun 𝓔 h => ⟨near, fun m => ⟨⟨_, h _ (.inr (.inl (.inl ⟨_, m, rfl⟩))) (y _ m),
      h _ (.inr (.inl (.inr ⟨_, m, rfl⟩))) (x _ m), x _ m, y _ m, decay _ m⟩, (signed _ m).2⟩, fast, pos, fun j => ⟨h _ (.inr (.inr ⟨j, rfl⟩)) (move j), move j⟩,
        Ω, h _ (.inl rfl) wide, wide, big⟩⟩

local notation "𝔽" => CoverField.of N

end FormsAsCovers.Cover
