import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitChoiceStatement

namespace AbcNumberFields.DegreeFree.Layer

def PairCountingLawsOf₂ : Prop := PairCount → PairCountingLaws
def HouseFactsOf : Prop := HouseFacts
def TransferOf : Prop := PairCountingLaws → Transfer
def GramBoundsOf : Prop := GramBounds
def ExactPointLawsOf₂ : Prop := ExactPointLaws
def RepresentativeMoveLawsOf₂ : Prop := RepresentativeMoveLaws
def BoxFactsOf : Prop := BoxFacts
def ScaleBoxOf : Prop := ScaleBox
def RepMetricOf : Prop := PairCountingLaws → Transfer → ExactPointLaws → RepMetric
def RepSumOf : Prop := PairCountingLaws → Transfer → ExactPointLaws → RepresentativeMoveLaws → RepSum
def FibreRedOf : Prop := PairCountingLaws → HouseFacts → FibreRed
def FibreRepOf : Prop := PairCountingLaws → ExactPointLaws → FibreRed → FibreRep
def ShapedFiltrationLawsOf₂ : Prop := PairCountingLaws → Transfer → ExactPointLaws → ShapedFiltrationLaws
def SpreadDoubleOf : Prop := SpreadDouble
def SymDoubleOf : Prop := PairCountingLaws → Transfer → SpreadDouble → SymDouble
def SlopeTopOf : Prop := Transfer → SymDouble → SlopeTop
def MidpointOf : Prop := Midpoint
def RepBlockOf : Prop := ExactPointLaws → RepresentativeMoveLaws → RepBlock
def HalfLabelsOf : Prop := HalfLabels
def LiftSharpOf : Prop := PairCountingLaws → HouseFacts → ExactPointLaws → RepresentativeMoveLaws → BoxFacts → FibreRed → HalfLabels → Finish → LiftSharp
def LeafBoundsOf : Prop := LeafBounds
def WindowExistsOf : Prop := PairCount → WindowExists
end AbcNumberFields.DegreeFree.Layer
