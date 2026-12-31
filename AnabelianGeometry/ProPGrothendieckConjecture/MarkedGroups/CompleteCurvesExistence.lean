import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
theorem Sp_padic₂ (p : ℕ) [Fact p.Prime] : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, IntermediateField.fg_of_noetherian ⊤, ⟨.id _⟩⟩
end ProPGrothendieck.MarkedSurfaceGroups
