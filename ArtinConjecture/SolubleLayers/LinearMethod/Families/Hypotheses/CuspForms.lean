import ArtinConjecture.SolubleLayers.AutomorphicForms.GammaFactors.Coprime
import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Dual
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
namespace ArtinGalois.Z
export ArtinGalois.ZZ (IsType IsOverTotallyComplexField epsF gamInf IsDual)
end ArtinGalois.Z

namespace ArtinSoluble.L.Fam.Partner
open ArtinGalois.ZZ
open ArtinGalois.Z (epsF)
theorem cuspForm_hypothesis_holds : HeckePolynomialsCoprime := X.d10.gammaFactor_coprimality_holds
end ArtinSoluble.L.Fam.Partner
