import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Defs

noncomputable section

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {K F E : Lin} [Tensor K] [Tensor F] [Tensor E] {α κ : Type} [Finite α] [Finite κ] {S P : Set Site}

def Stable (P : Set Site) (a δ : ℝ) (X : F.Sub κ) : Prop := ∀ ⦃B : F.Sub Unit⦄, On Pᶜ B → rk (X ⊓ B.pow κ) ≤ a * rk B + δ

def copies (g : α → Perm Site) (X : F.Sub κ) : F.Sub (α × κ) := pi fun a => perm (g a) X

structure Test (F : Lin) [Tensor F] (S P : Set Site) (κ : Type) [Finite κ] where
  (α ι : Type)
  [finiteα : Finite α]
  [finiteι : Finite ι]
  g : α → Perm Site
  Y : F.Sub (α × ι × κ)
  disjoint : Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))
  off : On (⋃ a, g a '' S)ᶜ Y

attribute [instance] Test.finiteα Test.finiteι

def Test.val (t : Test F S P κ) (σ : SitedFieldEmbedding F E) (X : E.Sub κ) : ℝ := rk (copies t.g (X.right t.ι) ⊓ σ t.Y)

def Keeps (S : Set Site) (G : F.Sub κ) (X : E.Sub κ) : Prop :=
  ∀ ⦃f : Mat κ κ⦄ ⦃g : Perm Site⦄, (∀ s ∈ S, g s = s) → G ≤ (perm g G).comap f → X ≤ (perm g X).comap f

end SteinbergRankThree.Descent.Matrices
