import AnabelianGeometry.ReciprocityLaw.DeRham.Composition
import AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate
import AnabelianGeometry.ReciprocityLaw.DeRham.Descent
import AnabelianGeometry.ReciprocityLaw.DeRham.Lifting
import AnabelianGeometry.ReciprocityLaw.DeRham.Limit
import AnabelianGeometry.ReciprocityLaw.DeRham.Filtered
import AnabelianGeometry.ReciprocityLaw.DeRham.Subquotients
import AnabelianGeometry.ReciprocityLaw.DeRham.Sums
import AnabelianGeometry.ReciprocityLaw.DeRham.Multiplier
import AnabelianGeometry.ReciprocityLaw.DeRham.Duality
import AnabelianGeometry.ReciprocityLaw.DeRham.Graph
import AnabelianGeometry.ReciprocityLaw.DeRham.Approximation
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import AnabelianGeometry.ReciprocityLaw.Layers.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

theorem abelianOfWeights (basis : Step.AbelianOfBasis) (pure : Step.AbelianPure)
    (homology : HomologyIsSum)
    (ring : ∀ (p : ℕ) [Fact p.Prime], ∃ P : DeRhamRing p, FontaineMazur P ∧ ConstituentsAreDeRham P) :
    Step.AbelianOfWeights := by
  refine abelianOfWeights_of layersExist basis Weights.fillingsExist filtrationOfWeights
    poincareDuality approximation homology fun p _ _ => ?_
  obtain ⟨P, fontaineMazur, constituents⟩ := ring p
  have tate := axSenTate p
  have lift := lifting P tate
  exact ⟨P, sumsAreDeRham tate lift constituents, limitIsDeRham tate (weightDescent p) lift,
    filteredIsDeRham tate (weightDescent p) lift,
    abelianOfDeRham tate lift fontaineMazur (subquotientsAreDeRham P tate lift) pure⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
