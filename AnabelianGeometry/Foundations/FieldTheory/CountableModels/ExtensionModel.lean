import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.AdjoinSpan

noncomputable section

namespace PadicSections
namespace G
namespace FiniteExtensionModel

open IntermediateField B

variable {k1 K L1 L A E1 : Type} [Field k1] [Field K] [Field L1] [Field L] [Field A] [Field E1]
  [Algebra k1 K] [Algebra k1 L1] [Algebra L1 L] [Algebra k1 L] [Algebra K L]
  [IsScalarTower k1 K L] [IsScalarTower k1 L1 L] [Algebra L A] [Algebra L1 E1]
  [FiniteDimensional L1 E1]

theorem fd (j : E1 →+* A)
    (hj : ∀ x : L1, j (algebraMap L1 E1 x) = algebraMap L A (algebraMap L1 L x)) :
    FiniteDimensional L (adjoin L (Set.range j)) := by
  have hV : FiniteDimensional L (Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1))) :=
    FiniteDimensional.span_of_finite L (Set.finite_range _)
  have hle : (adjoin L (Set.range j)).toSubalgebra.toSubmodule ≤
      Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1)) :=
    fun x hx => AdjoinLeSpan.adj_le_span j hj x hx
  exact Submodule.finiteDimensional_of_le hle

def jE (j : E1 →+* A) : E1 →+* adjoin L (Set.range j) :=
  j.codRestrict (adjoin L (Set.range j)).toSubfield fun y => subset_adjoin L _ ⟨y, rfl⟩

@[simp] theorem coe_extensionModelEmbedding (j : E1 →+* A) (y : E1) : ((jE (L := L) j y : adjoin L (Set.range j)) : A) = j y := rfl

end FiniteExtensionModel
end G
end PadicSections
