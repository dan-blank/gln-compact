import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open Module Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] {x y e : E}
def oneAndIndependentOverPolynomials (k : Type) [Field k] [Algebra k E] (x y : E) : Prop := ∀ u v : k[X], aeval x u + aeval x v * y = 0 → u = 0 ∧ v = 0
end ProPGrothendieck.CurveTowers.A.H
