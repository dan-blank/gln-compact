import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial IntermediateField Finset
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
def hasValueAtPlace₃ (V : ValuationSubring F) (a : F) (c : k) : Prop := V.valuation (a - algebraMap k F c) < 1
end ProPGrothendieck.CurveTowers.U
