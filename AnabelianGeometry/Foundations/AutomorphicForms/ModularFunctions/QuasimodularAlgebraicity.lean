import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

theorem isDomain_mvPowerSeries₂ (σ K : Type) [Field K] : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

attribute [local instance] isDomain_mvPowerSeries₂

abbrev MeromorphicPowerSeries (F : Type) [Field F] [NumberField F] : Type := MvPowerSeries (T F) (HolomorphicFractionField F)

abbrev SeriesFractionAlgClosure (F : Type) [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Type :=
  AlgebraicClosure (FractionRing (MeromorphicPowerSeries F))

def iS {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : MeromorphicPowerSeries F →+* SeriesFractionAlgClosure F :=
  (algebraMap (FractionRing (MeromorphicPowerSeries F)) (SeriesFractionAlgClosure F)).comp (algebraMap (MeromorphicPowerSeries F) (FractionRing (MeromorphicPowerSeries F)))

def iP {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : P F →+* SeriesFractionAlgClosure F := (iS (F := F)).comp MvPolynomial.coeToMvPowerSeries.ringHom

@[reducible] def seriesFractionAlgClosureAlgebra {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Algebra (P F) (SeriesFractionAlgClosure F) := (iP (F := F)).toAlgebra

attribute [local instance] seriesFractionAlgClosureAlgebra

end

end PadicSections.G.HilbertQuasimodularForms
