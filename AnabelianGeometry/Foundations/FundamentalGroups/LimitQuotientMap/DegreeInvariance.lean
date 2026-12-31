import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

theorem isGalois_tower_field (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l : ℕ) (S : Set (B.HPlace K F)) : IsGalois F (twT K F E l S) := by
  unfold twT
  have h1 : ∀ i : {E' : IntermediateField F E // FiniteDimensional F E' ∧ IsGalois F E' ∧
      (∃ a : ℕ, Module.finrank F E' = l ^ a) ∧ twUnramOff K F E S E'}, Normal F i.1 :=
    fun i => i.2.2.1.to_normal
  have h2 : ∀ i : {E' : IntermediateField F E // FiniteDimensional F E' ∧ IsGalois F E' ∧
      (∃ a : ℕ, Module.finrank F E' = l ^ a) ∧ twUnramOff K F E S E'}, Algebra.IsSeparable F i.1 :=
    fun i => i.2.2.1.to_isSeparable
  exact IsGalois.mk

end UltralimitFunctionField
end G
end PadicSections
