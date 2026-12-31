import GaussianModel.Varieties.Statement.WeilCohomology
import GaussianModel.Varieties.Statement.Classical
import GaussianModel.Varieties.Pascal.Field

namespace GaussianVarieties.Statement
open Filter Topology MvPolynomial Setting

section
variable [Setting] {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z)

def FrobeniusCountsPoints : Prop := ∀ X, Tendsto (fun p => GaussianFoundations.Integers.placesOver Θ.primes p
  {v | (∃ z, modulus z = p ∧ Fixes z v) ∧ ∀ z, modulus z = p → Fixes z v → T.Counts X p z}ᶜ) cofinite (𝓝 0)

def TateAndRiemannHypothesis : Prop := ∀ X, T.Tate X ∧ ∀ θ : ℕ → Z, (∀ᶠ p in atTop, p.Prime → modulus (θ p) = p ∧ T.Counts X p (θ p)) →
  ∀ j, ∀ᶠ N in atTop, Riemann (fun p => (T.on X j (θ p)).charpoly.roots) N j (Module.finrank ℂ ↥(T.fixed X ⊓ T.deg X j))

def Holds : Prop := ∃ (γ : Germs F R) (σ : Z →* Qbar ≃+* Qbar) (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z),
  γ.const = const ∧ (∀ x, IsLocallyConstant (σ · x)) ∧ FrobeniusCountsPoints T ∧ TateAndRiemannHypothesis T

end

end GaussianVarieties.Statement
