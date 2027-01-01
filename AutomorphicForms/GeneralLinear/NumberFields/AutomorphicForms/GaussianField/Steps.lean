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
def Big (lo hi : ℕ) (γ : Sys k) : Prop := ∃ (r : ℕ) (c : Fin r → Sys k) (n : Fin r → ℕ), Fam S γ c n ∧ (∀ i, lo < n i) ∧ ∑ i, n i ≤ hi
def Flat (N : ℕ) (γ : Sys k) : Prop := ∀ v ∉ S, (γ v).card ≤ N ∧ ∀ z ∈ γ v, ‖z‖ = 1
def HasSamePartialLFunction (α : Sys k) (S' : Finset (Pl k')) (β : Sys k') : Prop := ∀ Λ, IsEuler S (fun v => eulerFactorPolynomial (α v)) Λ ↔ IsEuler S' (fun v => eulerFactorPolynomial (β v)) Λ
def HasMeromorphicFactorization (γ : Sys k) (H : ℂ → ℂ) (U : Multiset ℝ) : Prop := (∃ N, Flat S N γ) ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧
  IsEuler S (fun v => eulerFactorPolynomial (γ v)) fun s => H s / (U.map fun u : ℝ => s - 1 - u * I).prod
end

def St_euler : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Finset (Pl ℚ)) (S : Finset (Pl K)) N α, Over P S → Flat S N α → HasSamePartialLFunction S α P (inductionToRat α)
def RiemannHypothesisIsobaric : Prop := ∀ γ : Sys ℚ, IsWeaklyAutomorphic γ → ∃ S H U, HasMeromorphicFactorization S γ H U ∧ ∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0

def St_cond : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) c, AnalyticConductorGrowth S c → ∀ (N j₀ : ℕ) (A b : ℝ) (B : ℕ → ℝ), ∀ θ > (1 : ℝ), ∃ C : ℝ,
  ∀ γ r (d : Fin r → Sys k) n Λ (W : ℝ → ℝ), Fam S γ d n → (∀ i, 2 ≤ n i) → ∑ i, n i ≤ N → IsEntirePartialLFunction₃ S γ Λ → (∀ y, 1 ≤ W y ∧ ∀ y', |y' - y| ≤ 1 → W y' ≤ A * W y) →
    (∀ j ≥ j₀, Even j → ∀ y : ℝ, ‖Λ (1 / 2 - (j : ℕ) + y * I)‖ ≤ B j * W y ^ (j + b : ℝ)) → ∀ y, ∏ i, c (d i) y ≤ C * W y ^ θ
def St_testOf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] n (D : Data k n), ∀ m ≥ 1, ∀ α, U.TestOf D m α →
  JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m D.ℓ α ∧ ∃ τ, IsCuspidalSystemOfRank D.S m τ ∧ τ =ᶠ[cofinite] sysOf α
def St_criterion : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] [Field k'] [NumberField k'] (n : ℕ), ∀ e ≥ 1, ∃ m > n * e + 1,
  ∀ (D : Data k (n * e)) (S' : Finset (Pl k')) c c' (π : Sys k') (π' : Sys k) (M : ℕ), AnalyticConductorGrowth D.S c → AnalyticConductorGrowth S' c' → IsCuspidalSystemOfRank S' n π → Big D.S 0 e π' →
    (∀ α τ, U.TestOf D m α → IsCuspidalSystemOfRank D.S m τ → τ =ᶠ[cofinite] sysOf α →
      ∃ Y, Big S' n M Y ∧ HasSamePartialLFunction S' Y D.S (tn π' τ) ∧ HasSamePartialLFunction S' (tn π Y) D.S (tn (cj D.sys) τ)) → IsWeaklyAutomorphic D.sys
def St_unr : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (Y : RealIsobaricSum k) γ, Has Y γ →
  (∀ v ∉ S, (lr γ v).card = Y.rank ∧ ∀ z ∈ lr γ v, ‖z‖ = 1) → ∃ c, Fam S (lr γ) c fun i => (Y.f i).n
def LocalFactorsProductInduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) n (τ : Sys k), IsCuspidalSystemOfRank S n τ →
  (∀ γ, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (tn γ τ) → ∀ v ∉ S, lr (tn γ τ) v = ten (lr γ v) (τ v)) ∧ (IsWeaklyAutomorphic (inductionToRat τ) → lr (inductionToRat τ) = inductionToRat (lr τ))

end GeneralLinearForms.NoTransfers
