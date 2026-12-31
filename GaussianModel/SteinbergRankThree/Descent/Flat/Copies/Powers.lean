import GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Values
import GaussianModel.RankTwo.Algebraicity.Gauss.HullAsTestLimit

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset

variable {Λ ε : ℝ} {S P : Set Site} {α : Type}

namespace Base.Over.Hom

variable {G : HaarGroup} {A : Base G} {B E : A.Over} {C : B.k.Sub Unit} {g K Y : B.Ω.Sub Unit} {M : Sys B.Ω}

structure Rises (r : B.Hom E) (S P : Set Site) (C : B.k.Sub Unit) (C' : E.k.Sub Unit) : Prop where
  countable : (S ∪ P).Countable
  disjoint : Disjoint S P
  «on» : On (S ∪ P) C
  on_copy : On (S ∪ P) C'
  rk_eq : rk C' = rk C
  le {α ι : Type} [Finite α] [Finite ι] (γ : α → Equiv.Perm Site) {Z : B.k.Sub ((α × ι) × Unit)} :
    (Pairwise fun a b => Disjoint (γ a '' (S ∪ P)) (γ b '' (S ∪ P))) → On (⋃ a, γ a '' S)ᶜ Z →
      rk ((Lin.Sub.pi fun p : α × ι => perm (γ p.1) C) ⊓ Z) ≤ rk ((Lin.Sub.pi fun p : α × ι => perm (γ p.1) C') ⊓ r.emb Z)

def Near (r : B.Hom E) (ε : ℝ) (Y : B.Ω.Sub Unit) (Y' : E.Ω.Sub Unit) : Prop := ∃ S P C C' g K, r.Rises S P C C' ∧ On Pᶜ Y ∧ On Pᶜ Y' ∧
  B.v.const g ∧ g ≠ ⊥ ∧ On P g ∧ B.v.field K ∧ On P K ∧ B.const C ≤ g ⊔ K ∧ E.const C' ≤ r.fn.emb g ⊔ r.fn.emb K ∧
    dist (g ⊓ (B.const C ⊔ K)) (g ⊓ Y) ≤ ε * rk g ∧ dist (r.fn.emb g ⊓ (E.const C' ⊔ r.fn.emb K)) (r.fn.emb g ⊓ Y') ≤ ε * rk g

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding A.k k} {r : B.Hom (A.extend j)}

end Base.Over.Hom

end SteinbergRankThree.Descent
