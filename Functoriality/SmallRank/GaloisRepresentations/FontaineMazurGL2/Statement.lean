import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big IsUnitaryConjSelfDual HasArithmeticProgressionWeights apM)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open AutomorphicTensorProduct (Isob CF cf WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI isobaricInfinitesimalCharacter)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity.G
def InfinitesimalCharWeakBaseChange : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k →
  TotallyRealFunctoriality.IsTotallyRealOrCM₂ K → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ φ : K →+* ℂ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (AutomorphicRepresentationsGL.incl h))
end TotallyRealModularity.G
