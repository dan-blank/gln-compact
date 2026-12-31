import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Foundation
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
theorem valAll : ValStmt := valueStatement_holds moduleSystemLawsStatement_holds module_systems_all_laws_hold piecesStatement_holds
end JetModuleSystems
