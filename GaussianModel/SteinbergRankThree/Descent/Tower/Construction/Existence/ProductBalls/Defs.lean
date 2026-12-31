import GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Defs
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi
variable {A A' : Multi} {n : ℕ}

structure Origins₃ (A : Multi) where
  of (j : ℕ) : Origin₃ (A.ground j)

namespace Origins₃
variable (O : Origins₃ A) (u : ℕ → ℕ) (s : Finset (Fin n)) (B : Ball)

abbrev map (g : A.Hom A') : Origins₃ A' := ⟨fun j => (O.of j).map (g.ground j)⟩

def Small : Prop := ∀ j, (O.of j).Small B

def vanishing (E : Multiset Member) (j : Fin n) : SubsystemClass (MultiSurfaceFunctions n (A.gen n).k) :=
  (Fun.value (A.gen n).k j).subsystemMap ((A.point j).vanishing ((O.of j).prod E))

def ham (m : ℕ) : SubsystemClass (MultiSurfaceFunctions n (A.gen n).k) := among (m • s.val.map (O.vanishing B.members)) ⌈B.radius * m⌉₊

variable [NeZero n]

end Origins₃
end RankTwoForms.Hybrid
