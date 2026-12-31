import Results.AllFields.NonUnitaryPairs.GrandRiemannHypothesis
import Results.AllFields.ZerosAndPoles.CompletedOrders
import Results.AllFields.ZerosAndPoles.InfinitelyManyZeros

set_option autoImplicit false

theorem SectionsAndComplements.Close.NonUnitaryPairs.top : SectionsAndComplements.Close.NonUnitaryPairs.Result ∧ MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Orders := ⟨SectionsAndComplements.Close.NonUnitaryPairs.main, MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.orders MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.s_zeros⟩
