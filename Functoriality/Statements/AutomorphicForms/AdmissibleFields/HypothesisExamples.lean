import Functoriality.Statements.AutomorphicForms.AdmissibleFields.TotallyRealComposita
import Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtension
section
namespace AdmissibleField
theorem checkFields : CheckFields := SolubleGaloisTower.checkFields
theorem checkKernel : CheckKernel := SolubleGaloisTower.checkKernel
theorem checkMore : SolubleConjugationFieldExamples := SolubleGaloisTower.checkMore
end AdmissibleField
end
section
open NumberField RamanujanSelberg SolubleTowers
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
namespace AdmissibleHypotheses

theorem nonNormal (h : TransfersOverAdmissibleFields) : NonNormal := fun K _ _ a =>
  ⟨fun K' _ _ _ s => (h K a).2.1 K' (checkFields.2.1 K K' s a), fun f f' t => by
    obtain ⟨S, h1, h2, h3⟩ := (h K a).1 f f'
    exact ⟨S, h1, (h3 (.inl t)).1, h2, (h3 (.inl t)).2⟩, (h K a).2.2.2.2.2.1,
    fun N ρ cρ i H => (h K a).2.2.2.2.2.2 N ρ cρ i (checkKernel K N ρ cρ (.inl ⟨a, H⟩))⟩

end AdmissibleHypotheses

end AdmissibleField
end
end
