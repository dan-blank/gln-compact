import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)

abbrev Systems : Type 1 := ∀ (K : Type) [Field K] [NumberField K], Sys K → Prop
end GeneralLinearForms.Soluble
