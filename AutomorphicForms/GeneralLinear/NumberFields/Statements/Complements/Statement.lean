import AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.CuspidalSpectrumStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.NewformsStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.RankinSelbergStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Cuspidality.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.ReciprocityStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.LeastEigenvalueStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.EllipticCurvesStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ShapeStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.UniquenessStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.Statement

open NumberField

namespace GeneralLinearForms.MainStatements₂

structure UnconditionalComplements : Prop where
  spectrum : Spectrum.Free
  analytic : Analytic.Free
  newforms : Newforms2.Free
  pairs : Pairs.Free
  cusp : Cusps2.Free
  recip : Recip.Free
  least : Least2.Free
  classical : Classical2.Free
  sato : Sato2.Free
  variety : Varieties.Free
  elliptic : Elliptic.Free
  unique : LanglandsGroupUniqueness.Free
  weil : Weil2.Free

structure ComplementsOverField (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  spectrum : Spectrum.OnGood 𝒢 K
  analytic : Analytic.OnGood 𝒢 K
  pairs : Pairs.OnGood 𝒢 K
  cusp : Cusps2.OnGood 𝒢 K
  recip : Recip.OnGood 𝒢 K
  least : Least2.OnGood 𝒢 K
  classical : Classical2.OnGood 𝒢 K
  sato : Sato2.OnGood 𝒢 K
  variety : Varieties.OnGood 𝒢 K
  elliptic : Elliptic.OnGood 𝒢 K
  group : Group.OnGood 𝒢 K
  unique : LanglandsGroupUniqueness.OnGood 𝒢 K
  weil : Weil2.OnGood 𝒢 K

structure LanglandsGroupComplements (L : Langlands) : Prop where
  classical : Classical2.Shape L
  shape : Shape.Shape L
  group : Group.Shape L
  weil : Weil2.Shape L
  params : Params.Shape L

structure LanglandsGroupLawsOverField (𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  analytic : Analytic.Group 𝒢 L K
  pairs : Pairs.Group 𝒢 L K
  least : Least2.Group 𝒢 L K
  group : Group.Group 𝒢 L K
  weil : Weil2.Group 𝒢 L K
  params : Params.Group 𝒢 L K

abbrev Every : FieldClass := fun _ _ _ => True

structure AllFieldsComplements : Prop where
  free : UnconditionalComplements
  fields (F : Type) [Field F] [NumberField F] : ComplementsOverField Every F
  group : ∃ L : Langlands, LanglandsGroupComplements L ∧ ∀ (F : Type) [Field F] [NumberField F], L.Laws F ∧ LanglandsGroupLawsOverField Every L F ∧ Group.GroupOnTransfers L F
  sato (F : Type) [Field F] [NumberField F] : Sato2.OnTransfers F

end GeneralLinearForms.MainStatements₂
