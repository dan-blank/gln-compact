import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open IntermediateField Module Function Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
structure BoundedHomSpace₂ (p : ℕ) [Fact p.Prime] where
  E : Type
  [a : AddCommGroup E]
  [m : Module ℚ_[p] E]
  t : padicAbsGaloisGroup p → End ℚ_[p] E
  H : Set (padicAbsGaloisGroup p)
  rb : ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] (g : padicAbsGaloisGroup p → End ℚ_[p] M) (n : ℕ) (j : Fin n → M →ₗ[ℚ_[p]] E), (∀ σ ∈ H, Bijective (g σ) ∧ ∀ i, j i ∘ₗ g σ = t σ ∘ₗ j i) →
    LinearIndependent ℚ_[p] j → n ≤ 2 * finrank ℚ_[p] M
attribute [instance] BoundedHomSpace₂.a BoundedHomSpace₂.m
end ProPGrothendieck.MotivicMarkedExtensions.S
