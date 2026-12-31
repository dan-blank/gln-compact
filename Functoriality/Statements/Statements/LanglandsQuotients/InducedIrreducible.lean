import Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
open NumberField
noncomputable section
namespace LanglandsQuotient
open AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n r : ℕ} {m : Fin r → ℕ}
def MultFree {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : Prop :=
  ∃ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s ∧ ∀ i j, l i ≠ 0 → l i = l j → s i = s j → i = j
abbrev Cond := ∀ {F : Type} [Field F] [NumberField F] {n : ℕ} {τ : F →+* ℂ}, Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop
end LanglandsQuotient
