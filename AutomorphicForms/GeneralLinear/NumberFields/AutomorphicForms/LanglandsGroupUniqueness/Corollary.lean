import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Statement
import GaussianModel.FiniteCovers.Main

open LanglandsGroupTheory

namespace GeneralLinearForms.Unique

def PartOne : Prop := Nonempty Model ∧ ∀ (E : Type) [Field E] [NumberField E], (∀ M : Model, Nonempty (Labels M.N E)) ∧
  ∀ (M M' : Model) (Λ : Labels M.N E) (Λ' : Labels M'.N E), SameClasses (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ')

def Result : Prop := PartOne ∧ (∀ M : Model, ∃ γ, M.IsGal γ) ∧ ∀ (M M' : Model) γ γ', M.IsGal γ → M'.IsGal γ' → Same M.Fr M'.Fr γ γ'

end GeneralLinearForms.Unique
