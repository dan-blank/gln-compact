import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.TrivialPoint
import AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ConstantImageZero
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionPointField
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem FL_le_FL_of_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (hL : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hL))

end PadicSections.G
