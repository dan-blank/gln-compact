import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FilteredMeans
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.EigenformChoices

namespace FormsAsCovers.Summit.Main
open FormsAsCovers.Statement
open FormsOfAllRanks.Statement (Eigenform)
open AutomorphicGLn.Statement (Forms)

variable {k : Type} [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] {n : ℕ}

theorem geometry (f : Eigenform n k) (rank : 3 ≤ n) (allowed : Allowed f) : Close.Geometry f := geometry_of f (·.not_persists) rank allowed

end FormsAsCovers.Summit.Main
