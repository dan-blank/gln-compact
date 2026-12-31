import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField Polynomial

def ZL' : Prop :=
  ∀ (k N : Type) [Field k] [Field N] [Algebra k N] [IsAlgClosed k] [CharZero k],
    (⊤ : IntermediateField k N).FG → ∀ x y : N, AlgebraicIndependent k ![x, y] →
      {c : k | ¬ ∀ z : N, IsAlgebraic (IntermediateField.adjoin k {x + c • y}) z →
        z ∈ IntermediateField.adjoin k {x + c • y}}.Finite

example : ZL' ↔ PencilMembersRelativelyClosed := by
  have e : ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (L : IntermediateField k N),
      (∀ z : N, IsAlgebraic L z → z ∈ L) ↔ algebraicClosure L N = ⊥ := by
    intro k N _ _ _ L
    rw [eq_bot_iff]
    refine forall_congr' fun z => imp_congr mem_algebraicClosure_iff.symm ?_
    rw [mem_bot]
    exact ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩
  constructor
  · intro h k N _ _ _ _ _ x y h1 h2
    simpa only [e] using h k N h1 x y h2
  · intro h k N _ _ _ _ _ h1 x y h2
    simpa only [e] using h k N x y h1 h2

end ProPGrothendieck.HigherDimensionalSources
