import GaussianModel.FormsAsCovers.Statement
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import AutomorphicForms.GeneralLinear.EveryPlace.Statement

open Filter

namespace GeneralLinearForms.Link

def Realised (Q : AutomorphicGLn.Statement.RationalCuspForms) : Prop :=
  ∀ π : Q.Form, ∃ n ≥ 1, ∃ f : FormsOfAllRanks.Statement.Eigenform n ℚ,
    ∀ᶠ p : Weights.Statement.Place ℚ in cofinite, Q.α π (Weights.Statement.ResidueFieldSize p) = FormsAsCovers.Statement.params f p

end GeneralLinearForms.Link
