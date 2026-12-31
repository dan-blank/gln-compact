import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Ranks

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] {R : Set Site} {a b p q : JetPiece Ω} {X Z A N r s : Ω.Sub Unit}

namespace Rotations

theorem exc_sup_inf_eq_of_indep (x : X ≤ N) (z : Z ≤ N) (i : Indep r N) (j : Indep A N) : exc X (Z ⊔ (r ⊔ A ⊓ N)) = exc X (Z ⊔ (r ⊔ A)) := by
  refine le_antisymm ?_ (by grw [inf_le_left (a := A)])
  grw [← Jets.excess_inf_of_le₈ (B := Z ⊔ (r ⊔ A)) x, sup_inf_assoc_of_le _ z, i.sup_inf j, inf_le_left (a := r)]

variable (Ω) in
structure Pads where
  (Q U U' : Set Site)
  (N K N' K' : Ω.Sub Unit)
  on : On U N ∧ On U K
  on' : On U' N' ∧ On U' K'
  le : K ≤ N
  le' : K' ≤ N'
  disjoint : Disjoint U (U' ∪ Q)
  disjoint' : Disjoint U' (U ∪ Q)

namespace Pads
variable (w : Pads Ω)

@[simps] def mark (q : JetPiece Ω) : JetPiece Ω := ⟨q.src ⊓ w.N', w.K' ⊔ q.rel ⊓ w.N', w.K ⊔ q.ker ⊓ w.N⟩

def size (s r : Ω.Sub Unit) (a : JetPiece Ω) : ℝ := exc (s ⊓ (a.src ⊓ w.N)) (r ⊔ (a.ker ⊔ a.rel ⊓ w.N))

end Pads
end Rotations

end SteinbergRankThree
