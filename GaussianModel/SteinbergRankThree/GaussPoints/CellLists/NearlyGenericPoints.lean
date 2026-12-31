import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.FaithfulFibres
import GaussianModel.SteinbergRankThree.Surface.Sections

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Fibre

class SmallTileData (G : HaarGroup) where
  V : Set G
  mem : V ∈ 𝓝 1
  R : ℝ

variable {F : Lin} [Tensor F] [Complete F] {G : HaarGroup} [slim : SmallTileData G] {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

structure Question where
  T : Frame F G P
  mem : T ∈ v.frames
  n : ℕ
  α : Fin n → Profile G
  fits (j) : S.Fits T (α j)
  thin (j) : tsupport (α j) ⊆ slim.V ∧ slim.R * (α j).peak ≤ T.width
  g : G
  δ : ℝ
  fills : ∃ x : Fin n → P, rk (T.space ⊓ univ.inf fun j => T.K (x j) (α j)) < δ
  (R Q X : F.Sub Unit)
  const_R : v.const R
  const_Q : v.const Q
  R_le : R ≤ T.space
  Q_le : Q ≤ T.space

variable {v} {B : Fibre v.const} {A X : F.Sub Unit} {ε : ℝ}

namespace Question
variable (q : Question v)

abbrev sub (Y : B.κ.Sub Unit) : B.κ.Sub Unit := B.c q.R ⊔ B.c q.Q ⊓ (B.c q.X ⊓ Y)

abbrev K (j : Fin q.n) : F.Sub Unit := q.T.K (q.g • v.pt) (q.α j)

def Holds (τ : B.Test → ℝ) (Y : B.κ.Sub Unit) : Prop := rk (q.sub Y) ≤ q.δ + ∑ j, τ (q.K j, q.sub Y)

end Question

abbrev Answers (t : Finset (Question v)) (τ : B.Test → ℝ) (Y : B.κ.Sub Unit) : Prop := ∀ q ∈ t, q.Holds τ Y

variable [IsRich F]

end SteinbergRankThree.Gauss.Lists
