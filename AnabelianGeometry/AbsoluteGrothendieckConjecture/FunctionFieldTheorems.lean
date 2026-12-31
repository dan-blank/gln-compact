import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticInvolution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRochSpaces
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PowerSeriesExpansion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
theorem w63_Ord (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    OrderStatement k F := primitivePartOrderPPoint_holds

theorem poleDivisorDegree_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PoleDivisorDegree k F := poleDivisorDegree_holds₂

theorem riemannRochTheorem_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    RiemannRochTheorem k F := rr

theorem cliffordInequality_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CliffordInequality k F := cliffordInequality_holds₃

theorem cliffordEqualityCase_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CliffordEqualityCase k F := clifford_equality_case

theorem canonicalMapDegree_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CanonicalMapDegree k F := canonical_map_birational_or_hyperelliptic

theorem w63_G0 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    GenusZeroStatement k F := g0

theorem functionField_degreeBound_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    DegreeLowerBound k F := degs

theorem fundamentalEquality_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    FundamentalEquality k F := fund

theorem riemannHurwitzFormula_holds₄ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    RiemannHurwitzFormula k F := rh

theorem functionField_extensionStatement_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    ExtensionStatement k F := ext

theorem w63_Pts (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    ClassPointsExist k F := pts

theorem generalMemberSimpleZeros_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    GeneralMemberSimpleZeros k F := hyp

theorem conormProperties_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PullbackProperties k F := pull

theorem curveUniqueness_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CurveUniqueness k F := same

theorem everyGenusOccurs_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : EveryGenusOccurs k := instEx

theorem placeStabiliserProP_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PlaceStabiliserProP k F := placeStabiliserProP_holds₂

end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
