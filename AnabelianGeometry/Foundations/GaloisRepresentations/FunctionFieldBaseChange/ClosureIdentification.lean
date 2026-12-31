import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
import AnabelianGeometry.Foundations.FieldTheory.Derivations.Integrality
import AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ClosureIdentification
open HE HR FunctionFieldLanglands CommonElement ProductFormulaTraceTheory.LocalFrobenius
variable {K K' : Type} [Field K] [Field K']
structure Tr (K' : Type) [Field K'] (H : Subgroup (GK K)) where
  j : Cl K' ≃+* Cl K
  i : GK K' ≃* H
  c : Continuous i
  e : ∀ g x, j (g x) = (i g).1 (j x)
variable {H : Subgroup (GK K)} (T : Tr K' H)
variable {l : ℕ} [Fact l.Prime] {r : ℕ}
end PadicSections.G.PurityGeneralLinear.ClosureIdentification
