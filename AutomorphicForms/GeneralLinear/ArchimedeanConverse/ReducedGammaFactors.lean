import AutomorphicForms.GeneralLinear.Background.ExponentsAdd
import AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import AutomorphicForms.GeneralLinear.ArchimedeanModels.Statement
import AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount
import AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def pL (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => iL 𝕜 (x.1, s + x.2)).prod
def reducedGammaFactorProd (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => iR 𝕜 (x.1, s + x.2)).prod
def Red (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (q : ℂ[X]) (l l' : ℂ → ℂ) : Prop := q ≠ 0 ∧ ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips l ∧ ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips l' ∧
  (∀ s, pL 𝕜 L s = q.eval s * l s ∧ reducedGammaFactorProd 𝕜 L s = q.eval s * l' s) ∧ ∀ s, ¬ (l s = 0 ∧ l' s = 0)
def UnitaryHaarProbabilityExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (n : ℕ), ∃ ν : Measure (GL (Fin n) 𝕜), NuK ν
def St_rat : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (L L' : List CharacterEntry), w ≠ 0 →
  GG μ j L w → GG μ j L' w → ∀ s, pL 𝕜 L s * reducedGammaFactorProd 𝕜 L' s = pL 𝕜 L' s * reducedGammaFactorProd 𝕜 L s
end GeneralLinearForms.ArchimedeanConverse
