import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Defs
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.GaloisTower
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.InductionBaseChangeParameters
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.Fam

theorem uniqueComplexParameter_holds : ArtinGalois.Fam.UniqueComplexParameter₂ := by
  unfold ArtinGalois.Fam.UniqueComplexParameter₂ ArtinGalois.Fam.ForAllSphericalCuspForms
  intro K _ n φ hn hc w hw
  obtain ⟨π, -, hP, -⟩ := ArtinGaloisProofs.F8B_inf.core hn φ hc.1 hc.2
  exact ⟨_, (hP w hw _).2 rfl, fun P h => (hP w hw P).1 h⟩

end ArtinGalois.Fam
