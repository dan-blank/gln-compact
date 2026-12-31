import Mathlib
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Uniqueness
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.CyclotomicCharacter
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants
import AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def sigmaFixedLayer (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (Si : Set ℕ)
    (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) : IntermediateField L A :=
  (IntermediateField.fixedField N).map (sgT k L A Si S).val

instance fixedLayer_algebra (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    Algebra k (sigmaFixedLayer k L A Si S N) :=
  intermediateFieldConstAlgebra k L A (sigmaFixedLayer k L A Si S N)

instance fixedLayer_isScalarTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    IsScalarTower k L (sigmaFixedLayer k L A Si S N) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end ProSigmaTower
end G
end PadicSections
