import ArtinConjecture.GaloisFields.Statements.BaseChange.Implications
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Complements
import Functoriality.Statements.AutomorphicForms.ModelComparison.CuspForms
import Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Functoriality.SmallRank.Assembly.SolubleTransfers.Main
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
set_option autoImplicit false
namespace ArtinGalois.EJ
theorem jLent_holds : ArtinGalois.EJ.CombinedFunctorialityInputs := by
  unfold ArtinGalois.EJ.CombinedFunctorialityInputs
  refine ⟨?_, ?_, SolubleTowers.all.2.2.2.2.2.2.1⟩
  · exact
      { fn := AutomorphicRepMainTheorems.functoriality
        ck := AutomorphicRepMainTheorems.checks
        ck3 := AutomorphicRepMainTheorems.checks3
        xh := AutomorphicRepMainTheorems.lFunctions
        h4 := AutomorphicRepMainTheorems.lFunctions2.2.2.1.1
        sat := fun a ε r h => ⟨(AutomorphicRepMainTheorems.conductors.1.2 a ε r h).1, (AutomorphicRepMainTheorems.conductors.1.2 a ε r h).2.1⟩
        bcC := CyclicBaseChange.baseChangeC
        bcA := SolubleTowers.all.1 }
  · have kit : AutomorphicRepComparison.AutomorphicHypotheses := AutomorphicRepComparison.automorphicHypotheses_of_assumption ModusPonensForm.ga1
    exact
      { auxiliaryHypotheses₃ := kit
        liftC := AutomorphicRepComparison.tLc kit
        liftS := AutomorphicRepComparison.tLs kit (AutomorphicRepComparison.tLc kit)
        models := AutomorphicRepComparison.models
        inn := SolubleTowers.M.I
        ac := CyclicBaseChange.C.arthurClozel_totallyComplex
        cogdellPiatetskiShapiroConverse₃ := CyclicBaseChange.C.converseTheoremEntire_holds
        archimedeanBoundAllTwists_holds := CyclicBaseChange.C.archimedeanBoundAllTwists_holds
        pq := CyclicBaseChange.C.pQ
        checks := AutomorphicRepMainTheorems.localLanglands.2.1
        further := AutomorphicRepMainTheorems.localLanglands.2.2.2.1
        cond := AutomorphicRepMainTheorems.conductors.2.1 }
end ArtinGalois.EJ
