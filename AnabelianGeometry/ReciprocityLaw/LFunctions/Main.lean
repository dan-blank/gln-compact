import AnabelianGeometry.ReciprocityLaw.LFunctions.Constants
import AnabelianGeometry.ReciprocityLaw.LFunctions.CyclotomicTheorem
import AnabelianGeometry.ReciprocityLaw.LFunctions.Pole
import AnabelianGeometry.ReciprocityLaw.Composition


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

theorem abelianOfNoPole (four : IntegralRep.Main) (G : GaloisSteps) (pure : Step.AbelianPure)
    (homology : DeRham.HomologyIsSum) (ring : ∀ (p : ℕ) [Fact p.Prime],
      ∃ P : DeRham.DeRhamRing p, DeRham.FontaineMazur P ∧ DeRham.ConstituentsAreDeRham P) :
    AbelianOfNoPole :=
  abelianOfNoPole_of G.abelianOfBasis (abelianOrCyclotomic G.abelianIffWeil pure homology ring)
    (zetaFactorOfCyclotomic G.abelianIffWeil) (poleOfZetaFactor four)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
