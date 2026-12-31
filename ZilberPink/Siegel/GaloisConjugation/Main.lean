import ZilberPink.Siegel.GaloisConjugation.ThetaDescent
import ZilberPink.Siegel.GaloisConjugation.ConjugateDomains
import ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem thetaCharacteristicShift_of_action : L2 → ThetaCharacteristicShift := fun _ => th0
theorem oC0 : L2 → GaloisMarkingSymplecticCompat → GaloisMarkingInverse → C0 := c0
theorem oC1 : ThetaCharacteristicShift → GaloisMarkingTransfer → C0 → C1 := c1
theorem conjugationAuxiliary_holds : C3a := c3a
theorem oC3 : L3 → C3a → C3 := fun _ => c3
theorem oC9 : L3 → L4 → GaloisMarkingInverse → C0 → C3a → C9 := fun _ _ => c9
theorem weaklySpecialConjugate_of_parts : GoodLevelExists → FixedPartForBranch → L4 → L9 → TightHullExists → SpecialDomainsAdmissible → CMPointsDense → CMPointsCountable → C0 → C3 → C7 → C8 → C9 → WeaklySpecialConjugate := conj
end P1
end SiegelZilberPink
