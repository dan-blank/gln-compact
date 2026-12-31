import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem numberField_prime_aux_property (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : IsSubPadic p K :=
  let ⟨ι, L, _, m⟩ := AbsoluteGenusZero.exists_embedding_padicAlgCl_finite_subextension p K K
  ⟨L, _, inferInstance, IntermediateField.fg_top _ _, ⟨ι.codRestrict L m⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.X
