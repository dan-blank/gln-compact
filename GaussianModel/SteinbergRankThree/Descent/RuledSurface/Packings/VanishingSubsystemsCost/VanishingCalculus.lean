import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.VanishingSubsystemsCost.VanishingModuloSubspace

noncomputable section
namespace SteinbergRankThree.Surface.Var.Fresh
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {z : P}
  {o : v.Fresh z} {T : Frame Ω G P} {E E' α : Profile G} {X Y Y' Z Z' D : Sys Ω} {N A B B' C C' : Ω.Sub Unit}
  {δ δ' e e' ε θ η Λ : ℝ}

namespace Van
variable (h : o.Van E δ Z X)
include h

theorem mono (e : E' ≤ E) (l : δ ≤ δ') : o.Van E' δ' Z X := let ⟨C, N, A, B, s, x, c, i, j, b, h⟩ := h
  ⟨C, N, A, B, s, x, c, i, j, b.trans (mul_le_mul_of_nonneg_right l X.rank_nonneg), h.mono e le_rfl⟩

theorem mul_right (x : o.IsOverBaseField X) (y : o.IsOverBaseField Y) : o.Van E δ (Z * Y) (X * Y) :=
  have c := o.le.const y.1
  (h.low.mul h.low ((low_zero le_rfl).van (δ := 0) (.refl c) y.1 (by simp)) y.1 (by simp)).van (h.isSub.mul_right c) (x.mul y).1 (by simp [mul_assoc])

theorem trans (s : X.IsSub v.const Y) (d : 0 ≤ δ) : o.Van E δ Z Y := by
  obtain ⟨M, N, A, -, l, rfl, rfl⟩ := s
  obtain ⟨C, B, s, c, i, j, b, h⟩ := van_sys.1 h
  exact van_sys.2 ⟨C, B, s, c, i.trans l, j.trans l, by grw [b, l], h⟩

end Van

end SteinbergRankThree.Surface.Var.Fresh
