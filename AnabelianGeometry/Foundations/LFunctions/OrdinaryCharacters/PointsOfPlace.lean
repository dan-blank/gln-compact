import Mathlib
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.FiniteFieldReduction
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums
import AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldEmbeddings

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[reducible] def alg (v : HPlace k F) : Algebra k (IsLocalRing.ResidueField v.1) :=
  RingHom.toAlgebra ((IsLocalRing.residue v.1).comp (ConstantsToValuationRing₂ v))

attribute [local instance] alg

end ResidueFieldEmbeddings
end G
end PadicSections
