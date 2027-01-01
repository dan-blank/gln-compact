import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.LocalComponents
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistPoleCount
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St

namespace ArtinGaloisProofs.UnitaryDescentSetup

section ConjugatePlace₂
variable {k : Fld} [NumberField k] [IsCMField k]

theorem isConjugatePlace_complexConj (v : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace v (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) := by
  intro x y hxy
  have e : RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv y = x := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.mapRingEquiv_apply, hxy]
    simp [IsCMField.complexConj_apply_apply]
  simp only [AutomorphicRepresentationsGL.plE, IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv]
  show x ∈ v.asIdeal ↔ RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv y ∈ v.asIdeal
  rw [e]

end ConjugatePlace₂
end ArtinGaloisProofs.UnitaryDescentSetup
