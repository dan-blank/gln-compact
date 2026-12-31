import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.CofinalLevels.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
variable (p : ℕ) [Fact p.Prime]
theorem levelChainCofinal_holds₅ : CofinalityStatement p := CofinalLevels.levelChainCofinal_holds₄ p
end AbsoluteGrothendieck.ProfiniteNodalTheorem
