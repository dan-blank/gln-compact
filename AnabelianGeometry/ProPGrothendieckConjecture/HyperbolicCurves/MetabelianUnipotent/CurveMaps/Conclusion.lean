import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem isomorphismGeometricOnHomology_of_scalarOnForms (uk : IsomorphismOnHomologyOfScalar) (fb1 : ScalarOnFormsGeneral) : IsomorphismGeometricOnHomology := fun p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' φ R a b c d e f g i j =>
  uk p Ω P Q M M' h h' φ R a b c d e f g i j (.inl fb1)
end ProPGrothendieck.HyperbolicCurves
