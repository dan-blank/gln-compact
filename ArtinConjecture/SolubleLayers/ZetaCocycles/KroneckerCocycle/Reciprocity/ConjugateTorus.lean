import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.ConjugateThetaValues
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.Idele
noncomputable section
open Matrix NumberField Filter Topology Set
namespace ArtinSoluble.Z.K.Recip
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X X' : CMTypeData k p) (s : ℂ ≃+* ℂ)
local notation "ιk" => algebraMap k (Af k)

variable {X X' s} {J n : Type} [Fintype J] [Fintype n] {L : Submodule ℤ (n × X.Φ → ℂ)}

end ArtinSoluble.Z.K.Recip
