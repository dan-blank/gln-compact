import Functoriality.AdmissibleClasses.Statements.FieldClass
open NumberField
namespace AutomorphicRepresentation
def HasCyclicOrA5Sections (Γ : Type) [Group Γ] : Prop := ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsSimpleGroup (H ⧸ N) →
  IsCyclic (H ⧸ N) ∨ Nonempty (H ⧸ N ≃* alternatingGroup (Fin 5))
end AutomorphicRepresentation
