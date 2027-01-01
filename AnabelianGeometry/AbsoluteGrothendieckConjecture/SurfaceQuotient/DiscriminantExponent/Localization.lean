import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section

section
variable {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] (π : S) [hP : (Ideal.span {π}).IsPrime]

abbrev localizationAtPrimeElement : Type := Localization.AtPrime (Ideal.span {π})

instance instIsDomainLocalizationAtPrimeElement : IsDomain (localizationAtPrimeElement π) := IsLocalization.isDomain_of_local_atPrime hP

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
