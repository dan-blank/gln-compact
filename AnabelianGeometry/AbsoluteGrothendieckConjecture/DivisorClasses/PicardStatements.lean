import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def Cnt : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g : ℕ) (x₀ : J X) (φ ψ : J X →+ J X),
  IsRiemannGenus (Fb p) X.F g → Cor X X φ ψ → (∃ x : J X, ¬ DivisorClassCondition p X (x₀ + φ x)) → ∃ c : ℕ, ∀ n : ℕ, ¬ p ∣ n →
    {x : J X | x ∈ Tor X n ∧ DivisorClassCondition p X (x₀ + φ x)}.ncard ≤ c * n ^ (2 * g - 2)
end
end AbsoluteGrothendieck.CurvePicardCorrespondences
