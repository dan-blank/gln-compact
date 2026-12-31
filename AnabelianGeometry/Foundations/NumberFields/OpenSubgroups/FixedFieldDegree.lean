import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

theorem isGalois_rat_closure : IsGalois ℚ (HE.Cl ℚ) :=
  @IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _

theorem fixingSubgroup_Fx_of_isOpen (W : Subgroup (HE.GK ℚ)) (hW : IsOpen (W : Set (HE.GK ℚ))) :
    (Fx W).fixingSubgroup = W := by
  have : IsGalois ℚ (HE.Cl ℚ) := isGalois_rat_closure
  exact InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := HE.Cl ℚ) ⟨W, W.isClosed_of_isOpen hW⟩

end RealQuadraticModularity
end G
end PadicSections
