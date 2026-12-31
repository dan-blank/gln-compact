import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FieldExtensionData
import Functoriality.SmallRank.Statements.CMFields.FunctionalEquationConductor
import Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelCommutativeAlgebra
import Functoriality.SmallRank.ClassFieldTheory.ChevalleyCongruence.DegreeOneModuli
import Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.FromComparison
namespace ModularityOverCMFields
theorem main_results_of_degreeShifting (d : LocalGlobalTorsion.DegreeShiftingUniform) :
    Main ∧ ModularityOverCMViaEndomorphismRing ∧ EllipticModularityCMField.Main ∧ HasseWeilCMField ∧ FunctionalEquationConductorCMField ∧ EllipticLocalGlobalCompatibility ∧ ModLift ∧ GaloisRepWeightZeroCMField :=
  have h := DerivedPatching.lifting_of_degree_shifting d
  have g := DerivedPatching.localGlobal_at_p_of_degreeShifting d
  ⟨final1 h g, finalE h g, finalB h g, finalZ h g, finalC h g, finalL h g, modLiftOf h,
    galCMOf (DerivedPatching.Q.galois_representation_base_field (DerivedPatching.crystalline_galois_rep_of_degree_shifting d Q.resB'))⟩
end ModularityOverCMFields
