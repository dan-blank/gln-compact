import AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.ModelExistence
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.CuspidalSpectrum
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Transfers
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.Newforms
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.RankinSelberg
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Cuspidality.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.Reciprocity
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.LeastEigenvalue
import AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.EllipticCurves
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Shape
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Uniqueness
import AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

namespace GeneralLinearForms.MainStatements₂
theorem moreFree [Footing] : UnconditionalComplements := ⟨Spectrum.free, Fields2.free, Analytic.free, Newforms2.free, Pairs.free, Cusps2.free, Recip.free, Least2.free, Classical2.free, Sato2.free, Varieties.free, Elliptic.free, LanglandsGroupUniqueness.free, Weil2.free⟩
theorem moreOver [Footing] (F : Type) [Field F] [NumberField F] (g : Good F) : ComplementsOverField Good F := ⟨Spectrum.onGood F g, Analytic.onGood F g, Pairs.onGood F g, Cusps2.onGood F g, Recip.onGood F g, Least2.onGood F g, Classical2.onGood F g, Sato2.onGood F g, Varieties.onGood F g, Elliptic.onGood F g, Group.onGood F g, LanglandsGroupUniqueness.onGood F g, Weil2.onGood F g⟩
theorem moreShape [Footing] (W : CommonWitness) : LanglandsGroupComplements W.L := ⟨Classical2.shape W, Shape.shape W, Group.shape W, Weil2.shape W, Params.shape W⟩
theorem moreLaws [Footing] (W : CommonWitness) (F : Type) [Field F] [NumberField F] (g : Good F) : LanglandsGroupLawsOverField Good W.L F := ⟨Analytic.group W F g, Pairs.group W F g, Least2.group W F g, Group.group W F g, Weil2.group W F g, Params.group W F g⟩

theorem theorem_and_complements_of_transfers : AdelicTransferComparison.Transfers → Result ∧ AllFieldsComplements := fun t => have := Footing.second t; world.elim fun W =>
  have e : Every = @Good := by funext F _ _; exact (eq_true (allGood t F)).symm
  ⟨representations_theorem_of_transfers t, moreFree, fun F _ _ => e ▸ moreOver F (allGood t F), ⟨W.L, moreShape W, fun F _ _ => ⟨Langlands.laws_of t (W.laws F (allGood t F)), e ▸ moreLaws W F (allGood t F), Group.groupOnTransfers t W F⟩⟩, Sato2.onTransfers t⟩

end GeneralLinearForms.MainStatements₂
