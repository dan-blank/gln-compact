import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Cutoff
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Defs
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Ideals

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {G : HaarGroup} {E E' Ψ : Profile G} {t δ ε : ℝ}

namespace Surface.Var
open Equations
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ]

structure Symmetries.Eqn (R : v.Symmetries Φ) where
  Y : Ω.Sub Unit
  A : Ω.Sub Unit
  left : R.field Y
  right : R.field A
  pos : 0 < exc ⊤ A

namespace Symmetries.Eqn
variable {R : v.Symmetries Φ} (q q' : R.Eqn) (φ χ : Φ)

def size (E : Profile G) : ℝ := E.area * v.acts E (R.act φ q.Y) (R.act φ q.A) / exc ⊤ q.A

@[simp] theorem size_zero : q.size φ 0 = 0 := by simp [size]

end Symmetries.Eqn

variable (R : v.Setting Φ)

end Surface.Var
end SteinbergRankThree
