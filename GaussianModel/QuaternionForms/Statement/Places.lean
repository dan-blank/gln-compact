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

namespace Place.Completion
variable {α} {o : α.Place} (C : o.Completion)

def _root_.QuaternionForms.PreDisc.Configurations {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
    (Δ : PreDisc S) (Y : Shape D) : Prop := ∀ I : Type,
  (∃ f : (I → ℍˣ) → Pt (ConfigurationRing F I), Continuous f ∧ (∀ a, Δ.Places Y (fun i => (ConfigurationRing.var _ i).map (f a).hom) (a ·)) ∧
    (∀ a b, f a = f b ↔ ∃ g : S3, ∀ i, b i = g.1 * a i) ∧ ∀ p, (∀ i, (ConfigurationRing.var _ i).depthAt p ≠ 0) → (∀ i, (ConfigurationRing.var _ i).depthAt p ≠ ⊤) → p ∈ range f) ∧
  ∀ (E : Type) [VField E] (c : Const F →ᵣ 𝒪 E) (x : I → Point c) (a), Δ.Places Y x a →
    ∀ i j, (Δ.green (x i) (x j)).restrict {σ | x i ≠ S.move σ (x j)} = Y.measure (a i) (a j)

end Place.Completion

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

def Explicit : Prop := ∀ (n : ℕ) (T : Fin n → TestFunctionTerm ι j) (f : Flow.line × G → ℂ),
  (∀ σ, f σ = ∑ k, (T k).φ (Flow.line.pos σ.1) * ((T k).c * ((T k).π σ.2).trace ℂ _)) → 1 ∉ tsupport f →
    Integrable (f ∘ ι) WeilReal.measure ∧ (∀ p : Nat.Primes, Integrable (f ∘ j p) (WeilGroup.measure p)) ∧
    ∃ z : Fin n → ℂ, (∀ k, HasSum (fun s => analyticOrderNatAt (T k).Ξ s * ∫ ξ, (T k).φ ξ * Complex.exp (s * ξ)) (z k)) ∧
      HasSum (fun p : Nat.Primes => ∫ w, f (j p w) ∂WeilGroup.measure p)
        (∑ k, (T k).c * (Module.finrank ℂ (T k).π.invariants * (∫ ξ, (T k).φ ξ * (1 + Real.exp ξ) : ℝ) - z k) - ∫ w, f (ι w) ∂WeilReal.measure)

end

end Translations
end QuaternionForms
