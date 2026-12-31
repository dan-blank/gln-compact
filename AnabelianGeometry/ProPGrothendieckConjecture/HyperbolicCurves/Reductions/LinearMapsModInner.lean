import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerElements
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def X0 : Prop := ForAllOuterActionKernels fun G _ I _ _ => I.Normal ∧ I.index = 0 ∧ ∀ g ∉ I, ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ I ≤ U ∧ g ∉ U
end ProPGrothendieck.HyperbolicCurves
