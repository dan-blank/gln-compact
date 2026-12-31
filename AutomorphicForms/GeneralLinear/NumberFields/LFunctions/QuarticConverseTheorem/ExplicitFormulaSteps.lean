import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Steps
import GaussianModel.Signature
import GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts
import GaussianModel.RankTwo.Automorphic.Covers.Curve.MaximumPrinciple

open Filter Topology Complex MeasureTheory
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros QuaternionForms
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open Automorphic (IsChar)
open Automorphic.Curve (zeros poisson)

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
abbrev LocalWeilGroupProdSphere (p : Nat.Primes) : Type := WeilGroup p × GaussianFoundations.Lie.S3
def cnd {p : Nat.Primes} (φ : LocalWeilGroupProdSphere p → ℂ) : ℝ≥0∞ := ∫⁻ g in {g | WeilGroup.deg g.1 = 0}, .ofReal ((φ 1).re - (φ g).re) ∂WeilGroup.measure p
def LocalRamificationGroup (p : Nat.Primes) (s : ℝ) : Subgroup (LocalWeilGroupProdSphere p) := (WeilGroup.ramificationGroup p s).prod ⊥
def dec (μ : Multiset ℂ) (ξ : ℝ) : ℂ := (μ.map fun m => LFun.decay m ξ).sum
structure Weil {Y : Flow} (S : Spectrum Y) (κ : Measure Y) (ι : WeilReal →ₜ* Y) (j : ∀ p, LocalWeilGroupProdSphere p →ₜ* Y) : Prop where
  pos_real (x) : Y.pos (ι x) = WeilReal.pos x
  pos_prime (p : Nat.Primes) (x) : Y.pos (j p x) = WeilGroup.deg x.1 * Real.log (p : ℕ)
  integral : S.Integral
  explicit : FiniteCoverTheory.Diffusion.Explicit S κ
  weil (f : Y → ℝ≥0∞) : Measurable f → (∀ x y, f (x * y) = f (y * x)) → f 1 = 0 → ∫⁻ y, f y ∂κ = Sig.weil ι j f
def Fits (a : ℝ → ℂ) (u : Terms) (μ : Multiset ℂ) : Prop := (∀ (p : Nat.Primes) (k : ℕ+), a ((k : ℕ) * Real.log (p : ℕ)) = u p k) ∧ a =ᵐ[volume] dec μ
end GeneralLinearForms.Converse
