import AbcConjecture.NumberFields.AlgebraicPoints.Assembly
import AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.Main
import AbcConjecture.NumberFields.AlgebraicPoints.SheetAtPoint
import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Main
import AbcConjecture.NumberFields.AlgebraicPoints.LocusDimensionDrop
import AbcConjecture.NumberFields.AlgebraicPoints.IsolatedPointHeight
import AbcConjecture.NumberFields.AlgebraicPoints.InitialLocus
import AbcConjecture.NumberFields.AlgebraicPoints.DescentStep
import AbcConjecture.NumberFields.AlgebraicPoints.SubvarietyDescent
import AbcConjecture.NumberFields.AlgebraicPoints.FrameDeterminantBound
import AbcConjecture.NumberFields.AlgebraicPoints.IntoTorus
import AbcConjecture.NumberFields.AlgebraicPoints.FrameInequality
import AbcConjecture.NumberFields.AlgebraicPoints.QuotientFrameInequality

namespace AbcNumberFields.Points

theorem framesTower : FramesTower :=
  framesTower_of
    ⟨traceWitnessOf, sheetAtPointOf, normalFieldsOf, nextLocusOf, isolatedHeightOf, initialLocus, descentStepOf,
      torusViolatorOf, gainOfFramesOf, intoTorus, framesOf⟩

end AbcNumberFields.Points
