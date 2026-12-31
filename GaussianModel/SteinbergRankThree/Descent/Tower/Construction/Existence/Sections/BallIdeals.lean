import GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.BallIdeals
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.ClassLimit
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.HammingIdeal

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Finset SubsystemClass
variable {A₀ A : Multi} {n q : ℕ} {u : ℕ → ℕ} {B : Ball} {s s' : Finset (Fin n)} {a b : Fin q} {l l' : ℕ} {j : Fin n}

namespace Origins₃
variable (O : Origins₃ A)

def idealAt (u : ℕ → ℕ) (B : Ball) (s : Finset (Fin n)) (a : Fin q) (l : ℕ) := (A.centre n q a).parts fun i => O.ham s B (l * u i)

@[simp] theorem idealAt_zero : O.idealAt u B s a 0 = 1 := funext fun _ => by simp [idealAt, Multi.Hom.parts, ham]

namespace Small
variable [NeZero n] {O} (h : O.Small B) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop)
local notation "𝓕" => Multi.scaled (A.upow (nestedTupleUltrafilter n q)) u n
include h pos top

end Small
end Origins₃
end RankTwoForms.Hybrid
