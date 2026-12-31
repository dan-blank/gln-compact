import ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.CuspForms
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ExactInduction
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.AutomorphicRepresentation
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
import ArtinConjecture.SolubleLayers.AutomorphicForms.GammaFactors.Coprime
import ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.Main
import ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.SphericalConvergence
import ArtinConjecture.GaloisFields.LFunctions.LocalDuality.EpsilonProduct
import ArtinConjecture.GaloisFields.LFunctions.LocalDuality.DualParameters
import ArtinConjecture.SolubleLayers.LinearMethod.Assembly.GodementJacquet
namespace ArtinSoluble.L.Fam.Partner
open ArtinGalois.ZZ

theorem LocalPreliminaries.lent : Lent := ⟨AutomorphicRepMainTheorems.functoriality, AutomorphicRepMainTheorems.checks, AutomorphicRepMainTheorems.checks3, by simp only [AutomorphicRepMainTheorems.localLanglands, and_self], AutomorphicRepMainTheorems.cuspidality.1, AutomorphicRepMainTheorems.parameters, AutomorphicRepMainTheorems.lFunctions,
  AutomorphicRepMainTheorems.lFunctions2.2.2.1, by have := AutomorphicRepMainTheorems.lFunctions2; simp only [this]⟩

theorem LocalPreliminaries.godementJacquet_generic : ArtinGalois.Z.GodementJacquetGeneric := Nodes.godementJacquet_generic AutomorphicRepMainTheorems.localLanglands.1 AutomorphicRepMainTheorems.localLanglands.2.1
theorem LocalPreliminaries.linkF : FinitePartCuspidalRealisation := X.D10.finiteFactorAgreementImplication_holds LocalPreliminaries.lent
theorem LocalPreliminaries.link : Link := X.D10.exists_automorphicRepresentation_of_form LocalPreliminaries.lent LocalPreliminaries.linkF
open LocalPreliminaries
theorem LocalPreliminaries.extra : Extra := ⟨lent, linkF, link, X.ConductorStepBounds.Bd.ins.loc, epsDualN_holds lent godementJacquet_generic, dualLocN_holds lent, genLocN_holds lent⟩

end ArtinSoluble.L.Fam.Partner
