import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def InVol (m : SymplecticMeasureData F S0 n) : Prop := m.μ m.D < ⊤
end WhittakerFunctionals
