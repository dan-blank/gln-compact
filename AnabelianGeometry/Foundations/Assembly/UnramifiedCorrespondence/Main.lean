import AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.ConditionalUnramified
import AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.ConditionalTheorem
import AnabelianGeometry.Foundations.Assembly.CuspFormsGLn.Part10
import AnabelianGeometry.Foundations.Assembly.CuspFormsGLn.Part09
import AnabelianGeometry.Foundations.LFunctions.ProductFormula.Assembly

namespace PadicSections.G.FunctionFieldLanglands
namespace UnramifiedCorrespondenceAssembly

theorem hLang_holds : LanglandsCorrespondenceForAll :=
  let j := ProductFormulaTraceTheory.join5d
  conditional_langlands B2.U2H_KF B2.hrs_holds B2.orthogonality_property_holds B2.hClo_holds ⟨j.2.1, j.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.1⟩ j.1 j.2.2.2.2.2.2.2.2.2.1 j.2.2.2.2.2.1

end UnramifiedCorrespondenceAssembly
end PadicSections.G.FunctionFieldLanglands
