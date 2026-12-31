import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FrobeniusEigenfunctions
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.CharacterCover
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {U : Unif p K} {N : ℕ}

def Cover.RankOne {ι : Type} [Fintype ι] (G : Cover p K ι) : Prop :=
  ∀ (τ : Emb p K) (f : G.X →+ ℂ_[p]), ⇑f ∈ G.D.hol → (∀ (a : K) x, f (a • x) = τ a * f x) → ∃ c, ∀ x, f x = c * G.q τ x

end ArtinSoluble.C.Rec
