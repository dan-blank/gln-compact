import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
import ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

attribute [local irreducible] H IsTateEquivalence IsEqv

def fib : GSp ⥤ SimplicialGammaGroup := exists_fibrant.choose
def toFib : 𝟭 GSp ⟶ fib ⋙ ofGrp := exists_fibrant.choose_spec.choose
attribute [irreducible] toFib fib

variable {ι : Type} (U : Filter ι)

end ArtinAllFields.GammaSpaceModel.Lim
