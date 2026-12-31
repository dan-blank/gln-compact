import Motives.Weights.Statement

noncomputable section
namespace ShtukaTheory.Statement
open Weights.Statement NumberField Filter Polynomial TensorProduct WeierstrassCurve
open scoped Quaternion

variable (K : Type) [Field K] [NumberField K]

structure RationalSystem where
  ρ (q : ℕ) [Fact q.Prime] : Representation (PadicAlgCl q) (NumberFieldGaloisGroup K) (Fin 2 → PadicAlgCl q)
  continuous (q) [Fact q.Prime] : IsContinuous (ρ q)
  irreducible (q) [Fact q.Prime] : (ρ q).IsIrreducible
  det (q) [Fact q.Prime] (σ) : LinearMap.det (ρ q σ) = algebraMap ℚ_[q] _ (χ q σ)
  bad : Finset (Place K)
  a : Place K → ℤ
  bound : ∃ C : ℕ, ∀ v ∉ bad, |a v| ≤ ResidueFieldSize v ^ C
  unramified (q) [Fact q.Prime] : ∀ v ∉ bad, ↑q ∉ v.asIdeal → ∀ σ, IsInertiaAt v σ → ρ q σ = 1
  trace (q) [Fact q.Prime] : ∀ v ∉ bad, ↑q ∉ v.asIdeal → ∀ σ, IsFrobeniusAt v σ → LinearMap.trace _ _ (ρ q σ) = a v

variable {K}

namespace RationalSystem
variable (S : RationalSystem K)

def D (q : ℕ) [Fact q.Prime] : Subalgebra ℚ_[q] (Module.End (PadicAlgCl q) (Fin 2 → PadicAlgCl q)) :=
  Algebra.adjoin ℚ_[q] (Set.range (S.ρ q))

end RationalSystem

end ShtukaTheory.Statement
