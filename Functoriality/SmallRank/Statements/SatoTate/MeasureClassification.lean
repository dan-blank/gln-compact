import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.Key (μ : Measure (T n)) (F : IntLaurentPolynomialRing n) : Prop := F ≠ 0 ∧ (∀ s ∈ g.G, act s F = F) ∧ ∀ w : W n,
  (Nat.card g.G : ℂ) * ∫ t, ((‖ev t (F * g.h)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂μ =
    ∫ t, ((‖ev t (F * Del n ^ g.m)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂dz n
end
end SchurFunctorLifts
end
end
