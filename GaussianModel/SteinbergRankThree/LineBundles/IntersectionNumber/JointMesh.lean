import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Colourings

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V] {α κ κ₁ κ₂ κ₃ : Type} {Λ : Type*} [AddCommGroup Λ] {p : Polarisation P Γ} (M : Mesh P Γ V)

variable (Γ) in
abbrev IsKernel (k : H → V → V → V → α) : Prop := IsColour Γ fun g (v : V × V × V) => k g v.1 v.2.1 v.2.2

variable [IsLamination P Γ H]

variable {M} {wt : verticalFunctions P Γ H →+ Λ} {B : Form wt} {ι : Line.tame H p →+ Λ} {A : Set (H × P)} {y L} {f f' : H → V → V → V → ℝ}
  [Fintype κ] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] {c : H → V → κ} {c₁ : H → V → κ₁} {c₂ : H → V → κ₂} {c₃ : H → V → κ₃}

end SteinbergRankThree.Bundles.Number
