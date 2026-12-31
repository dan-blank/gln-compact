import ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.AcyclicCoefficients
import ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFields.Ch

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

omit [Fact p.Prime] [NumberField K] in
theorem allow_empty (X : Side p K) (T : Set (Pl K)) : X.allow T ⟨∅, ∅⟩ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, h, _⟩, _⟩ => h

end ArtinAllFieldsProofs.FineGroupModule
