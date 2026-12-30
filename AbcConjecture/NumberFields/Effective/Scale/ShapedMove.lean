import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem rename_conj {Γ : Type} (g h : GG) (X : NameSampleSpace → Γ) : variableMap₂ (g * h * g⁻¹) (variableMap₂ g X) = variableMap₂ g (variableMap₂ h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end AbcNumberFields.E.Scale
