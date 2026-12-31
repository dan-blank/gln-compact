import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.Main

namespace PadicSections
namespace G

open HE

theorem blockK_of_kummerCharacterHypotheses
    (h : ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
      ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
        B.IsFunField ka K → ∀ D : Datum K, DensityEvaluationRootConditions p l D → KummerCharacterHypotheses p l D) : BlockK := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR
  exact exists_kummerCharacters_of_hypotheses hR (h p l hp hl hpl ka K hK D hR)

end G
end PadicSections
