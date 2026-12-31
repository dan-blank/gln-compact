import ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalIntegrand
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.FieldAutomorphism
import Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces

def UnitaryCentralCharacterOfSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (f f' : RamanujanSelberg.G k N → ℂ),
  (∀ᶠ u in cofinite, ∃ a, RamanujanSelberg.Sat u f a ∧ RamanujanSelberg.Sat u f' a) → ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan f ⊔ ArtinGalois.Aut.SatakeSpan f', ∀ g, ψ (RamanujanSelberg.blockScalarDiagonal N z * g) = c * ψ g

end ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter
