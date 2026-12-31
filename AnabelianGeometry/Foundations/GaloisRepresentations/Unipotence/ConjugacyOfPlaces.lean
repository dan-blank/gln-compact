import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.Defs
import AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius
import AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import AnabelianGeometry.Foundations.LFunctions.PlacesAbove.ResidueDegree

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem placesOverConjugate_holds : PlacesOverConjugate := by
  intro K _ w w' h
  exact InfinitelyManyPlacesLemmas.conj w w' h

theorem residueFieldCardOverPlace_holds : ResidueFieldCardOverPlace := by
  intro ka K _ _ _ _ hK x w hw
  obtain ⟨p, hp⟩ := CharP.exists ka
  have hpp : p.Prime := CharP.char_is_prime ka p
  rw [FunctionFieldLFunctionRoots.qw, ResidueCardinalityDegree.card_res_congr hw]
  exact FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hpp hK x

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
