import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
def SatUnit : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (ψ : RamanujanSelberg.G k f.n → ℂ)
  (b : Multiset ℂ), ψ ∈ SatakeSpan f.φ → ψ ≠ 0 → RamanujanSelberg.Sat v ψ b → b.map star = b.map (·⁻¹)
end ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness
