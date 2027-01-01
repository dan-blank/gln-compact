import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthDefs
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldBound
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.BraidRelations
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.KirillovLemma
import AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.HeckeEigenfunction
import AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.AndrianovFactorisation
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.HeightsFirstSuccessiveMinimum
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.CoefficientOffShortLatticeVectors
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Cusps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.Kernel
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LevelOneWhittaker
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CentralWeight
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BaseFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.WhittakerIntegrand
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.TruncatedWhittakerProperties
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.KeyLemma
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ChoiceOfParameters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.LanglandsLemma
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.IwahoriWhittaker
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalFactors
import AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.LowerBlockOperators
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Limit
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.PointwiseBound
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.Totality
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.FirstSupremumBound
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumBound

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate ComplexOrder

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Steinberg
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.ConverseTheoremPreliminaries (tR)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry rA)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Descent (IR)

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] (S : Finset (Pl k))
def Fam (γ : Sys k) {r : ℕ} (c : Fin r → Sys k) (n : Fin r → ℕ) : Prop := (∀ i, IsCuspidalSystemOfRank S (n i) (c i)) ∧ ∀ v ∉ S, γ v = ∑ i, c i v
def Flat (N : ℕ) (γ : Sys k) : Prop := ∀ v ∉ S, (γ v).card ≤ N ∧ ∀ z ∈ γ v, ‖z‖ = 1
end

def LocalFactorsProductInduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) n (τ : Sys k), IsCuspidalSystemOfRank S n τ →
  (∀ γ, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (tn γ τ) → ∀ v ∉ S, lr (tn γ τ) v = ten (lr γ v) (τ v)) ∧ (IsWeaklyAutomorphic (inductionToRat τ) → lr (inductionToRat τ) = inductionToRat (lr τ))

end GeneralLinearForms.NoTransfers
