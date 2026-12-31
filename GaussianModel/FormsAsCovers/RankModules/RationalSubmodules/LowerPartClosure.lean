import GaussianModel.FormsAsCovers.RankModules.Heart.Koszul
import GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Hall.Angles

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {r : ℕ} {P : Perfect D r} {A B K M Q : D} {a b β θ w : ℝ} {steps : ℝ → ℕ}

def RightCont (σ : Stability D) : Prop := ∀ ⦃θ E⦄, σ.above θ E → ∀ ε > 0, ∃ w ∈ Ioc (0 : ℝ) (1 / 2), σ.mass (σ.lo (θ + w) E) ≤ ε

namespace Perfect
set_option linter.unusedSectionVars false

variable (P M) in
structure Sections where
  sec (a b : ℝ) : Set ((P.T a).obj M ⟶ (P.T b).obj M)
  narrow {a b s} {η : ℝ} : s ∈ sec a b → 0 < η →
    s ∈ AddSubgroup.closure {x | ∃ c ≤ b, c ≤ a + η ∧ ∃ n ∈ sec a c, ∃ y : P.T c ⟶ P.T b, x = n ≫ y.app M}

theorem Sections.eq_zero (S : P.Sections M) {f : A ⟶ M} {g : M ⟶ Q} {η : ℝ} (p : 0 < η)
    (h : ∀ c ≤ b, c ≤ a + η → ∀ n ∈ S.sec a c, (P.T a).map f ≫ n ≫ (P.T c).map g = 0) {s} (m : s ∈ S.sec a b) :
    (P.T a).map f ≫ s ≫ (P.T b).map g = 0 := by
  have k := S.narrow m p
  clear m
  induction k using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨c, u, v, n, k, y, rfl⟩ := m
    rw [Category.assoc, ← y.naturality, reassoc_of% h c u v n k, zero_comp]
  | zero => simp
  | add _ _ _ _ x y => simp [x, y]
  | neg _ _ x => simp [x]

variable (fit : P.Fits σ β steps)
include fit

variable (cont : RightCont σ) (bdd : ∀ b, ∃ C, ∀ E, σ.mass ((P.T b).obj E) ≤ C * σ.mass E) (S : P.Sections M) {y : K ⟶ M}
  (lifts : ∀ {a b}, ∀ s ∈ S.sec a b, ∃ v, v ≫ (P.T b).map y = (P.T a).map y ≫ s)
include cont bdd lifts

end Perfect
end FormsAsCovers.Labels
