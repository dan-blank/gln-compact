import AnabelianGeometry.ReciprocityLaw.LFunctions.HasseWeil
import Results.Clauses.AbelianVarieties.AbstractNumberField.Main
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

theorem satisfiesHasseWeil {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]
    {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]} (h : IsAbelian ρ) (ι : PadicAlgCl ℓ ≃+* ℂ) :
    SatisfiesHasseWeil ρ ι :=
  satisfiesHasseWeil_of ArithmeticGeometry.Field.abelianVarieties.1
    (ArithmeticGeometry.Field.abelianVarieties.2 AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings).1 h ι

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
