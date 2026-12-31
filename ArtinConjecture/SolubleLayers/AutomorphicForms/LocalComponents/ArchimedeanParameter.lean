import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.ArchimedeanParameter
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter

namespace ArtinSoluble.X.D9
open Filter
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}

theorem complexParameter_iff₂ (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (u : π.Unitary) (ne : φ ≠ 0) (s : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v))
    (w : AutomorphicRepresentationsGL.CP K) (P) : ArtinGalois.Aut.HasComplexLocalParameter w.1 w.2 φ P ↔ P = π.parC w := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  exact ⟨ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e he (ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e he hn π u φ s) _ _ P, fun h => h ▸ ArtinGaloisProofs.StepInfinitesimalCharacter.parC_form_of_representation e he
    (ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e he hn π u φ (s.mono fun _ h => ⟨_, h⟩) (s.mono fun _ h _ k => ArtinGaloisProofs.F8B_cen.sat_unique ne k h)) _ _⟩

end ArtinSoluble.X.D9
