import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.CharacterSubspace

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {p : ℕ}

section Kbar
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

def iA {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K) :
    AlgebraicClosure kk →+* ConstantsAndKummerRootField p y :=
  (Subfield.inclusion (closureConstantField_le₂ p y)).comp ((epR Fact.out hE).symm : AlgebraicClosure kk →+* ClosureConstantField (K := K) p)

end Kbar


end KummerConstantField
end G
end PadicSections
