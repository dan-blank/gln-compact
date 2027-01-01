import GaussianModel.FormsAsCovers.RankModules.Heart.Koszul
import GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Hall.Angles

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {r : ℕ} {P : Perfect D r} {A B K M Q : D} {a b β θ w : ℝ} {steps : ℝ → ℕ}

def RightCont (σ : Stability D) : Prop := ∀ ⦃θ E⦄, σ.above θ E → ∀ ε > 0, ∃ w ∈ Ioc (0 : ℝ) (1 / 2), σ.mass (σ.lo (θ + w) E) ≤ ε

namespace Perfect

variable (P M) in
structure Sections where
  sec (a b : ℝ) : Set ((P.T a).obj M ⟶ (P.T b).obj M)
  narrow {a b s} {η : ℝ} : s ∈ sec a b → 0 < η →
    s ∈ AddSubgroup.closure {x | ∃ c ≤ b, c ≤ a + η ∧ ∃ n ∈ sec a c, ∃ y : P.T c ⟶ P.T b, x = n ≫ y.app M}

variable (fit : P.Fits σ β steps)
include fit

variable (cont : RightCont σ) (bdd : ∀ b, ∃ C, ∀ E, σ.mass ((P.T b).obj E) ≤ C * σ.mass E) (S : P.Sections M) {y : K ⟶ M}
  (lifts : ∀ {a b}, ∀ s ∈ S.sec a b, ∃ v, v ≫ (P.T b).map y = (P.T a).map y ≫ s)
include cont bdd lifts

end Perfect
end FormsAsCovers.Labels
