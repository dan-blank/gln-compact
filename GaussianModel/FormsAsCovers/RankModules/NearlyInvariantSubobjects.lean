import GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.InvariantFormulas

noncomputable section
namespace FormsAsCovers.Labels.True
open CategoryTheory Limits Pretriangulated RamanujanBound FormsAsCovers.Hall.Angles Twists Finset

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {J : Type} [Fintype J] {A B N P Q M : D}

variable {σ : Stability D} {β l γ ρ : ℝ} {size : ℝ → ℕ} {W : Twists σ J β size} {f : A ⟶ W.total M} {h : W.total M ⟶ Q}

local notation "r" => RankFn.r (Stability.rankFn σ 0)

omit [IsTriangulated D] in
@[reassoc] theorem act_act {a b c : J} (s : W.T a ⟶ W.T b) (t : W.T b ⟶ W.T c) : W.act M s ≫ W.act M t = W.act M (s ≫ t) := by simp [act]

end FormsAsCovers.Labels.True
