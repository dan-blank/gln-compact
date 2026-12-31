import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Filter Topology ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def ActsOnSecondHomologyBy₃ {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] (μ : (κ ≃ₐ[K] κ) →* ℤ_[p]ˣ) (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) {g : ℕ} (a b : Fin g → P) : Prop :=
  Continuous μ ∧ ∀ (e : E) (c : P → P), (∀ x, j (c x) = e * j x * e⁻¹) → ∀ l m : P →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ a) (c ∘ b) l m = (μ (π e) : ℤ_[p]ˣ) * om p a b l m
def LA : Prop := ForallOrientationMotivesWeightsCurve fun _ m _ _ d => m → d
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
