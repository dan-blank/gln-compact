import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps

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
def Factors (R : Systems) : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ S τ, IsUnimodularCuspidalOff S τ → R K τ → ∀ p (j : ℕ+), sm (lr (inductionToRat τ)) p j = sm (lr τ) p j) ∧
  ∀ b, R K b → ∀ᶠ p in cofinite, ∀ S τ, IsUnimodularCuspidalOff S τ → R K τ → ∀ j : ℕ+, sm (lr (inductionToRat (tn b τ))) p j = sm (tn b (lr τ)) p j
end GeneralLinearForms.Soluble
