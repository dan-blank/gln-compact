import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke RP)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big IsUnitaryConjSelfDual apM c1)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open AutomorphicTensorProduct (Isob CF cf WBC)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
noncomputable section
namespace TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]
def hw (q : ℕ) (w : ℤ) (s : Multiset ℂ) : ℂ[X] := (s.map fun α : ℂ => X - C ((q : ℂ) ^ ((w : ℂ) / 2) * α)).prod
end TotallyRealModularity.G
