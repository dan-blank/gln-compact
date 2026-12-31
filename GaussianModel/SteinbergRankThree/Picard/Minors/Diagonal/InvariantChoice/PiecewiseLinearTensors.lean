import GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Main

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Choice

open Half Vertex Function Filter Set MulAction

variable [Datum] {ι ι' : Type} {f g : Pt ι → ℝ} {F H : Pt ι → Pt ι → ℝ}

@[simps] def pull (γ : Γ) : Module.End ℝ (Pt ι → Pt ι → ℝ) where
  toFun F x y := F (γ • x) (γ • y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_pull (γ δ : Γ) : pull δ (pull γ F) = pull (γ * δ) F := by ext; simp [mul_smul]

@[simp] theorem pull_one : pull 1 F = F := by ext; simp

variable {M : Mesh ι}

end SteinbergRankThree.Picard.Minors.Choice
