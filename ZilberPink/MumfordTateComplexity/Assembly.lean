import ZilberPink.MumfordTateComplexity.DescentStatements

namespace SiegelZilberPink.MumfordTateComplexityBound

structure Leaves : Prop where
  hA1 : MumfordTateComplexity.A1
  hA2 : MumfordTateComplexity.A2
  hA3 : MumfordTateComplexity.A2 → MumfordTateComplexity.A3
  hA4 : MumfordTateComplexity.A4
  hA5 : MumfordTateComplexity.A4 → MumfordTateComplexity.A5
  hB1 : MumfordTateComplexity.B1
  hB2 : MumfordTateComplexity.B2
  hB3 : MumfordTateComplexity.B3
  hB4 : MumfordTateComplexity.B4
  hB5 : MumfordTateComplexity.B1 → MumfordTateComplexity.B2 → MumfordTateComplexity.B3 → MumfordTateComplexity.B4 → MumfordTateComplexity.B5
  hC0 : MumfordTateComplexity.C0
  hC1 : MumfordTateComplexity.C1
  firstComplexityImplication : MumfordTateComplexity.A1 → MumfordTateComplexity.C2a
  secondComplexityImplication : MumfordTateComplexity.C0 → MumfordTateComplexity.C2a → MumfordTateComplexity.C2b
  thirdComplexityCondition : MumfordTateComplexity.C2c
  hC2 : MumfordTateComplexity.A1 → MumfordTateComplexity.A3 → MumfordTateComplexity.B5 → MumfordTateComplexity.C1 → MumfordTateComplexity.C2a → MumfordTateComplexity.C2b → MumfordTateComplexity.C2c → MumfordTateComplexity.C2
  hC3 : MumfordTateComplexity.C3
  hC4 : MumfordTateComplexity.A1 → MumfordTateComplexity.A5 → MumfordTateComplexity.C4
  hC5 : MumfordTateComplexity.A1 → MumfordTateComplexity.C5
  hThmP : MumfordTateComplexity.A1 → MumfordTateComplexity.C2 → MumfordTateComplexity.C3 → MumfordTateComplexity.C4 → MumfordTateComplexity.C5 → MumfordTateComplexity.PeriodTheoremStatement
  hD0 : MumfordTateComplexity.A1 → MumfordTateComplexity.D0
  hD3 : MumfordTateComplexity.D3
  hD5 : MumfordTateComplexity.D5
  hR1 : MumfordTateComplexity.R1
  hZ1 : MumfordTateComplexity.Z1
  hZ2 : MumfordTateComplexity.R1 → MumfordTateComplexity.Z1 → MumfordTateComplexity.Z2
  hK0 : MumfordTateComplexity.R1 → MumfordTateComplexity.K0
  hLemN : MumfordTateComplexity.TraceDivisibilityBound
  hE1 : MumfordTateComplexity.E1
  hE2 : MumfordTateComplexity.D5 → MumfordTateComplexity.R1 → MumfordTateComplexity.E2
  hE3 : MumfordTateComplexity.PeriodTheoremStatement → MumfordTateComplexity.D5 → MumfordTateComplexity.E3
  hE4 : MumfordTateComplexity.D5 → MumfordTateComplexity.R1 → MumfordTateComplexity.E1 → MumfordTateComplexity.E4
  hE5 : MumfordTateComplexity.C0 → MumfordTateComplexity.Z1 → MumfordTateComplexity.Z2 → MumfordTateComplexity.TraceDivisibilityBound → MumfordTateComplexity.E2 → MumfordTateComplexity.E3 → MumfordTateComplexity.E4 → MumfordTateComplexity.E5
  hF0 : MumfordTateComplexity.F0
  hF1 : MumfordTateComplexity.C1 → MumfordTateComplexity.F1
  hF2 : MumfordTateComplexity.C1 → MumfordTateComplexity.F2
  hD1 : L1 → D1
  complexityFourthStepOfParts : L1 → ThetaBaseExists → D1 → D1b
  hD2 : D2
  hG1 : ThetaBaseExists → GaloisMarkingExists → GaloisMarkingComposition → D1b → MumfordTateComplexity.C2a → G1
  hG2 : L1 → GaloisMarkingInverse → MumfordTateComplexity.F0 → G2
  hG3 : TightHullExists → WeaklySpecialConjugate → D1b → G3
  hG4 : L2 → LieTransportOfStructure → G4
  hG5 : S4 → MumfordTateComplexity.F2 → G5
  hG6 : L5 → ReducedIntegralTensorBound → MumfordTateComplexity.Z1 → G6
  hG7 : L1 → L3 → L4 → L5 → L9 → TightHullExists → SpecialDomainsAdmissible → G7
  hG8 : L4 → SpecialDomainsAdmissible → D1b → MumfordTateComplexity.Z2 → G6 → G7 → G8
  hT1 : L1 → L3 → L5 → L6 → L7 → L8 → L9 → T1
  hK1 : K1
  hT2 : L2 → L3 → L5 → TightHullExists → LieTransportOfStructure → GaloisMarkingInverse → WeaklySpecialConjugate → MumfordTateComplexity.K0 → K1 → T2
  firstDescentImplication : L1 → L2 → L3 → L5 → S1 → S3 → S4 → S5 → S8 → T3a
  secondDescentImplication : L1 → L3 → L4 → L9 → SpecialDomainsAdmissible → T3b
  hT3 : L1 → L2 → L3 → L4 → L5 → L9 → TightHullExists → LieTransportOfStructure → S4 → S5 → ReducedIntegralTensorBound → D1b → MumfordTateComplexity.Z2 → G6 → T3a → T3b → T3
  hT4 : L2 → D1b → MumfordTateComplexity.F1 → T4
  hT5 : L1 → L4 → TightHullExists → T5
  hT6 : SiegelReductionExists → L2 → L4 → L9 → SpecialDomainsAdmissible → LieTransportOfStructure → MumfordTateComplexity.Z2 → G4 → G6 → T6
  hG9 : G9
  estimateOfInputs₂ : EstimateOfInputs
  hLemT : DescentAlongIdealOfInputs
  hCX : ComplexityBoundOfInputs

structure Frame : Prop where
  hL1 : L1
  hL2 : L2
  hL3 : L3
  hL4 : L4
  hL5 : L5
  hL6 : L6
  hL7 : L7
  hL8 : L8
  hL9 : L9
  tightHullExists₂ : TightHullExists
  specialDomainsAdmissible₃ : SpecialDomainsAdmissible
  lieTransportOfStructure₃ : LieTransportOfStructure
  hS1 : S1
  hS3 : S3
  hS4 : S4
  hS5 : S5
  hS8 : S8
  hLemS : ReducedIntegralTensorBound
  thetaBaseExists₂ : ThetaBaseExists
  siegelReductionExists₂ : SiegelReductionExists
  galoisMarkingExistsHyp : GaloisMarkingExists
  galoisMarkingInverseHyp : GaloisMarkingInverse
  galoisMarkingCompositionHyp : GaloisMarkingComposition
  weaklySpecialConjugate₂ : WeaklySpecialConjugate

end SiegelZilberPink.MumfordTateComplexityBound
