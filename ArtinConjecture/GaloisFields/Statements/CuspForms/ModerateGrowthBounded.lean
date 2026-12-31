import ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
section defs
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
def HasTrivialInfiniteComponents (u : RamanujanSelberg.G k N) : Prop := ∀ i j, (u.val i j).1 = if i = j then 1 else 0
end defs

end ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound
