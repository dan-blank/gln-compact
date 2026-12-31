import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusPointInjective

open GenusZeroSpecialisation HR MoebiusChainField

section U
variable {K : Type} [Field K] (u : ValuationSubring (HE.Cl K))

def Inv (S : Set (Option (HE.Cl K))) : Prop := none ∈ S ∧ Set.InjOn (redPt u) S

variable {u}

end U

end MoebiusPointInjective
end G
end PadicSections
