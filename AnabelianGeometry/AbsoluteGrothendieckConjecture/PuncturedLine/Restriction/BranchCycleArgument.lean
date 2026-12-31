import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.DecompositionSurjective

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] in
theorem algebraMap_ratFunc_X_ne_zero : algebraMap (RatFunc K) Ω RatFunc.X ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
