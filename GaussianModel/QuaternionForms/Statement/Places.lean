import GaussianModel.Foundations.CompactLieGroups.Defs
import GaussianModel.QuaternionForms.Statement.LocalGroups
import GaussianModel.QuaternionForms.Statement.Threefold

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Quaternion MeasureTheory
open GaussianFoundations (Flow)
open GaussianFoundations.Lie (IsLie)
open GaussianFoundations.Motives (GalQ IsFrobenius)

def WeilReal.measure : Measure WeilReal :=
  (Classical.epsilon fun μ : Measure WeilReal => μ.IsHaarMeasure ∧ μ.map WeilReal.pos = volume).withDensity fun w => ‖w.1.1‖ₑ ^ 2 / ‖1 - w.1.1‖ₑ ^ 2

namespace Translations
variable {K L G V : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] (α : Translations K Flow.line) {Z : Flow}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {α} in
def Extension.IsNumbers (E : α.Extension (.prod GalQ)) : Prop := ∀ (U : Subgroup GalQ) [U.Normal], IsOpen (U : Set GalQ) →
  E.Frobenius (fun σ => (Flow.snd GalQ σ : GalQ ⧸ U)) fun p g => ∃ σ, IsFrobenius p σ ∧ σ = g

section
variable (ι : WeilReal →ₜ* Flow.line × G) (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Flow.line × G)

def IsCompleted (π : Representation ℂ G V) (Ξ : ℂ → ℂ) : Prop := Differentiable ℂ Ξ ∧ ∃ (gamma : _) (L : Nat.Primes → ℂ → ℂ),
  FactorOf WeilReal.Basic (fun w => (π (ι w).2).trace ℂ V) gamma ∧ (∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun w => (π (j p w).2).trace ℂ V) (L p)) ∧
    ∀ s : ℂ, 1 < s.re → ∃ P, HasProd (L · s) P ∧ Ξ s = (s * (s - 1)) ^ Module.finrank ℂ π.invariants * (gamma s * P)

structure TestFunctionTerm where
  V : Type
  [group : NormedAddCommGroup V] [space : InnerProductSpace ℂ V] [finite : FiniteDimensional ℂ V]
  π : Representation ℂ G V
  unitary : IsUnitaryRep π
  Ξ : ℂ → ℂ
  completed : IsCompleted ι j π Ξ
  c : ℂ
  φ : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ

attribute [instance] TestFunctionTerm.group TestFunctionTerm.space TestFunctionTerm.finite

end

end Translations
end QuaternionForms
