import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

instance d_isEmpty : IsEmpty {i : Fin n // n ≤ i.1} := ⟨fun i => by omega⟩

end CellEstimates
end
end
