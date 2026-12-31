import Functoriality.AdmissibleClasses.IteratedClass.CyclicLifts
import Functoriality.AdmissibleClasses.IteratedClass.Towers
import Functoriality.AdmissibleClasses.TensorProducts.StrongMultiplicityOne
import Functoriality.AdmissibleClasses.TensorProducts.SplitPlaces
import Functoriality.AdmissibleClasses.TensorProducts.CyclicSteps
import Functoriality.AdmissibleClasses.TensorProducts.TemperedInduction
import Functoriality.AdmissibleClasses.SolubleCase.Part06
import Functoriality.AdmissibleClasses.IteratedClass.SolubleMatching
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.DegreeInduction
namespace AdmissibleClasses.Q
open CharactersWithLocalConditions
theorem strongMultiplicityOneCoprime_holds : StrongMultiplicityOneCoprime := T.strongMultiplicityOneCoprime_of_inputs SolubleTowers.M.I
theorem towerBaseChange_holds : TowerBaseChange := T.towerBaseChangeReduction_holds SolubleTowers.M.I aCa infAa
theorem classPropertyAscends_holds : ClassPropertyAscends := T.classPropertyAscends_of_open SolubleTowers.M.O
theorem tensorProductAscent_holds : TensorProductAscent := tensorProductAscentReduction_holds strongMultiplicityOneCoprime_holds towerBaseChange_holds solQ (T.step1G SolubleTowers.M.I strongMultiplicityOneCoprime_holds) T.auxiliarySolubleField_holds
theorem upG : Up IsIterationField := tGqUp (T.cyclicStepReduction_holds SolubleTowers.M.I aCa) tensorProductAscent_holds
theorem weakTensorProductOnClass_holds : WeakTensorProductOnClass := weakTensorProductReduction_holds solQ
theorem admissibleFieldsInClass_holds : AdmissibleFieldsInClass := admissibleInClassReduction_holds solQ
theorem solubleArtinOnClass_holds : SolubleArtinOnClass := @P.SO.M.solubleArtinOverTower_holds ⟨IsIterationField, fun _ _ => True⟩
  (@P.NumberFieldClassFrame.mk ⟨IsIterationField, fun _ _ => True⟩ upG (fun k _ h => (admissibleFieldsInClass_holds k ((SolubleTowers.twF.2.2.2.2.2.1 k).1 h)).1) aCa infAa weakTensorProductOnClass_holds)
theorem p2 : LocalSpanOnClass ∧ RealizationComparisonOnClass ∧ T3G ∧ ExactTensorProductOnClass ∧ ExactCyclicLiftOnClass := D.tP2 aCa upG weakTensorProductOnClass_holds solubleArtinOnClass_holds
end AdmissibleClasses.Q
