import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs

namespace ProPGrothendieck.SO.N
open ProPGrothendieck.SO.U (Og)
def S0 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (s : MulAut Y.Q) (u v : ℤ_[p]ˣ), ∀ a ≠ (1 : Y.Q), HasMultiplier₂ s u → AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p a v (s a) → Og a a ∨ ¬ IsOfFinOrder (v ^ 2 / u) → IsOfFinOrder (v / u)
def S1 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (s : MulAut Y.Q) (v : ℤ_[p]ˣ) a, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HasMultiplier₂ s (v ^ 2) → ¬ IsOfFinOrder v → AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p a v (s a) → Og a a
end ProPGrothendieck.SO.N
