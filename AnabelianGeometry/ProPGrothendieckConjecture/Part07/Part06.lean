import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Cardinal

theorem rat_fg_and_isAlgClosure : IsFinitelyGeneratedField ℚ ∧ IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
  ⟨⟨∅, Subsingleton.elim _ _⟩, AlgebraicClosure.instIsAlgClosure ℚ⟩
end FinitelyGeneratedFields
end ProPGrothendieck
