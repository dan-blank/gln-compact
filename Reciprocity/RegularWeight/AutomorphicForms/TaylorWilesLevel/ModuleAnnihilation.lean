import Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.LevelProjection
import Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem modcore_of (hB : CohomologyModelComparison) : ModCore := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm fd hJ hF hTw S₂ d b j W h a I hS hcS hTW hsp hsph hI
  obtain ⟨a', ha', hk⟩ := IntegralDuality.KillingAtTaylorWilesLevel.kill_K1 IntegralDuality.partGL IntegralDuality.shP hTw.proj hJ hS hcS (fun i => (hTW.off i).1) hsph hI
  exact hB L m l E J S E₀ q n Q Y hm fd hJ hF hTw S₂ d b j W a' I hS hcS hTW hsp (fun i => (ha' i).trans rfl) hk
end WeightedShifting
