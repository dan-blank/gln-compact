import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.LinearIndependence
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

namespace PadicSections
namespace G

theorem finiteDimensional_algebraicClosure_of_essFiniteType {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F] :
    FiniteDimensional K (algebraicClosure K F) := by
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis K F
  let E := IntermediateField.adjoin K (Set.range ((↑) : t → F))
  have : Algebra.IsAlgebraic E F := ht.isAlgebraic_field
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  have : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsAlgebraic K (algebraicClosure K F).toSubalgebra :=
    inferInstanceAs (Algebra.IsAlgebraic K (algebraicClosure K F))
  have key : ∀ u : Finset (algebraicClosure K F),
      (LinearIndependent K fun i : u => (i : algebraicClosure K F)) →
        u.card ≤ Module.finrank E F := by
    intro u hu
    have h1 := cFinCoreA_linIndepE (algebraicClosure K F).toSubalgebra ht.1
      (b := fun i : u => (i : (algebraicClosure K F).toSubalgebra)) hu
    simpa using h1.fintype_card_le_finrank
  have hr : Module.rank K (algebraicClosure K F) ≤ Module.finrank E F := rank_le key
  exact Module.rank_lt_aleph0_iff.mp (hr.trans_lt (Cardinal.natCast_lt_aleph0))

end G
end PadicSections
