import AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions
import AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import AutomorphicForms.GeneralLinear.Background.QuadraticSymbol
import AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors
import AutomorphicForms.GeneralLinear.UniformDecay.Statement
import AutomorphicForms.GeneralLinear.InducedSystems.TowerStatements
import AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.TowerSystems

def St_hLI : Prop := PrimeInduction → PrimeBaseChange → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Reach F → (Module.finrank F E).Prime → HasL F E ∧ HasWeakInductions F E

end GeneralLinearForms.WeakTransferTowers
