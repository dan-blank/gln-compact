import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PlaceExtension
import AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.LayerLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamilyPoints
import AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace CuspStabilizerSeparation

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem layer (S : Set (HPlace k L)) (a : twT k L A l S) :
    ∃ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧
      a ∈ IntermediateField.fixedField H := by
  have hA : Algebra.IsAlgebraic L (twT k L A l S) := by
    unfold twT
    exact IntermediateField.isAlgebraic_iSup fun i => by
      have := i.2.1
      infer_instance
  have hi : IsIntegral L a := (hA.isAlgebraic a).isIntegral
  have : FiniteDimensional L (IntermediateField.adjoin L {a}) :=
    IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin L {a}).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _, ?_⟩
  have hle : IntermediateField.adjoin L {a} ≤
      IntermediateField.fixedField (IntermediateField.adjoin L {a}).fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).2 le_rfl
  exact hle (IntermediateField.mem_adjoin_simple_self L a)

end CuspStabilizerSeparation

end G
end PadicSections
