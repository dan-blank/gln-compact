import AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import AnabelianGeometry.ReciprocityLaw.Layers.Existence


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem layersExist : Step.LayersExist :=
  fun _ _ _ X hX => ⟨X.exists_level, fun Y ℓ _ => hX.nonempty_layer Y ℓ⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
