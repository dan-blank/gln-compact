import AnabelianGeometry.SectionConjecture.HypothesisComparison.GeometricGaloisGroup
import AnabelianGeometry.ReciprocityLaw.FunctionField


noncomputable section
namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity

@[reducible] def Ext.toLaw {K : Type} [Field K] (X : Ext K) : AnabelianReciprocityLaw.Extension K where
  E := X.E
  proj := X.pr.toMonoidHom
  continuous := X.pr.continuous
  surjective := X.onto
  cuspGroups := X.cusps

end SectionsAndComplements.FunctionField₂
