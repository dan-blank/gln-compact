import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GaussSums.Nonvanishing
import AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem nCond_inv {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type}
    [CommMonoid R] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) :
    HeckeConductorPlaces M ch⁻¹ = HeckeConductorPlaces M ch := by
  unfold HeckeConductorPlaces
  congr 1
  funext v
  simp only [MonoidHom.inv_apply, ne_eq, inv_eq_one]

theorem finite_resP_of_isFunField {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (v : B.HPlace ka K) : Finite (PlaceResidueField ka K v) := by
  have hres := (base_holds ka K hK).2.2.2.2.2.2.1 v
  exact Nat.finite_of_card_ne_zero (by rw [hres.2]; exact pow_ne_zero _ Nat.card_pos.ne')

end FunctionFieldLFunctionRoots
end G
end PadicSections
