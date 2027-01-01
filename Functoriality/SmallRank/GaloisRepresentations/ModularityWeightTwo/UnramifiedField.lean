import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.FieldModel
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open EllipticTateModule (IsOpenKernelHom ez um IsValuationRingOf SplC)
noncomputable section
namespace TotallyRealModularity.NumberFieldModelTransfer
variable {l : ℕ} [Fact l.Prime]

theorem ia (g : G) (x : Qb) : g⁻¹ (g x) = x := g.symm_apply_apply x

end TotallyRealModularity.NumberFieldModelTransfer
namespace TotallyRealModularity
open NumberFieldModelTransfer
theorem mdlEx : NumberFieldModelExists := NumberFieldModelTransfer.numberFieldModelExists_holds
end TotallyRealModularity
