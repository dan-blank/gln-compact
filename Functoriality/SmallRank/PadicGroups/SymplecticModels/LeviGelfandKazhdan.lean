import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.OpenCell
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {μ : SymplecticIndex₂ n → ℤ}
instance : LocallyCompactSpace ((spD v n).L μ) := locallyCompactSpace_closed_subgroup ((spD v n).L_closed _)
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
