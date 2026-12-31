import Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Reciprocity.RegularWeight.NumberFields.Places.LocalDecomposition
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

noncomputable section
namespace Classicality
namespace LocalDatumAllPlaces
open HalfSetOfPlaces LocalDataConstruction

theorem locExA_of (hEx : T.LocEx) : T.LocExA := by
  intro l _ L _ _ hspl E hfd hσ
  obtain ⟨w₀, hw₀⟩ := PlacesOverPrimeNonempty.placesOver_nonempty₂ (l := l) (L := L)
  obtain ⟨_, -, -, Lc, pv, κ, v₀, eb, hloc, -, -, -, -, hd, heb, -⟩ :=
    hEx l L w₀ hw₀ hspl E (fun o => rfl) (fun x => rfl) hfd hσ
  refine ⟨Lc.dbl, paD pv, κD pv κ, eb, isLocA hloc, fun p => hd p.1, ?_⟩
  rintro ⟨e, b⟩ x
  cases b
  · exact (heb e x).1
  · rw [(heb e x).2, (heb e (star x)).1]
    have h' : cP (cP (pv (Lc.pl e))) = pv (Lc.pl e) := UnitaryLift.conjPlace_conjPlace₆ _
    have h2 : UnitaryLift.cL h' (algebraMap L _ x) = algebraMap L _ (star x) := UnitaryLift.completionConj_embedding h' x
    show _ = (Lc.τ e ((κ (Lc.pl e)).symm (UnitaryLift.cL h' (algebraMap L _ x))) : Ql l)
    rw [h2]
end LocalDatumAllPlaces
end Classicality
end
end
section

noncomputable section
namespace Classicality
theorem locExAOf_holds : T.LocExAOf := LocalDatumAllPlaces.locExA_of
end Classicality

end
end
section

namespace Classicality
theorem locExA_thm : T.LocExA := locExAOf_holds locEx_holds
end Classicality
end
