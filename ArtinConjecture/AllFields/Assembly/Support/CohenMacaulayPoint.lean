import ArtinConjecture.AllFields.CharacterSpaces.Completion
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
namespace ArtinAllFields.Top
open ArtinSoluble ArtinSoluble.CA IsLocalRing

theorem ResolutionSupport.complete {A R : Type} [CommRing A] [CommRing R] [IsCNL R] (x : A →+* R) {I : Ideal A} (le : I ≤ (maximalIdeal R).comap x) :
    IsAdicComplete (I.map x) R := complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _)
  ((Ideal.map_le_of_le_comap le).trans Ideal.le_radical)

end ArtinAllFields.Top
