import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import GaussianModel.Foundations.Galois.LinearAlgebra

noncomputable section

namespace SteinbergRankThree.Descent.Matrices.Powers

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {F E : Lin} [Tensor F] [Tensor E] {β μ κ : Type} [Finite β] [Finite μ] [Finite κ] {S P R : Set Site} {r : ℝ}

structure Candidate (F : Lin) [Tensor F] (S P : Set Site) (κ : Type) [Finite κ] (r : ℝ) where
  {E : Lin}
  [tensor : Tensor E]
  σ : SitedFieldEmbedding F E
  X : E.Sub κ
  «on» : On (S ∪ P) X
  rk_eq : rk X = r

attribute [instance] Candidate.tensor

def source (g : β → Perm Site) (m : β → Mat μ κ) (X : E.Sub κ) : E.Sub μ := inter fun b => (perm (g b) X).comap (m b)

structure Form (R : Set Site) (f : Candidate F S P κ r → ℝ) where
  (β μ : Type)
  [finiteβ : Finite β]
  [finiteμ : Finite μ]
  g : β → Perm Site
  m : β → Mat μ κ
  Y : F.Sub μ
  size : ℝ
  apart (a b) : g a = g b ∨ Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))
  off (b) : On (g b '' S)ᶜ Y
  avoid : On Rᶜ Y
  fresh (b) : Disjoint R (g b '' (S ∪ P))
  eq (x : Candidate F S P κ r) : rk (source g m x.X) = size ∧ exc (source g m x.X) (x.σ Y) = f x

attribute [instance] Form.finiteβ Form.finiteμ

variable {f f' : Candidate F S P κ r → ℝ}

variable (s : S.Countable) (p : P.Countable)
include s p

end SteinbergRankThree.Descent.Matrices.Powers
