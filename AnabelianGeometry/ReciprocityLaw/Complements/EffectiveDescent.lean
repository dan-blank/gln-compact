import AnabelianGeometry.ReciprocityLaw.Complements.AffineNeighbourhood
import AnabelianGeometry.ReciprocityLaw.Complements.GaloisQuotient
import AnabelianGeometry.ReciprocityLaw.Complements.JacobianStatements


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements

theorem effectiveDescent : EffectiveDescent := by
  intro K L _ _ _ _ _ _ A u one mul semilinear
  have := AffineNeighbourhood.isSeparated_of_hom A.X.hom
  obtain ⟨Z, q, g, h⟩ := (GaloisQuotient.SemilinearAction.mk u one mul semilinear).exists_model
    fun x => AffineNeighbourhood.exists_isAffineOpen fun s => u s x
  exact ⟨.mk g, q, h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
