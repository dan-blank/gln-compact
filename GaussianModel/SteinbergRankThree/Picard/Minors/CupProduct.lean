import GaussianModel.SteinbergRankThree.Picard.Minors.CocycleNumber

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Function Finset

variable [Datum] {ι J : Type} {r : ℕ}

variable (ι) in
abbrev Quadric : Type := (ι → G) → Corner ι → Pt ι → Pt ι → ℝ

variable (ι) in
abbrev Link : Type := (ι → G) → Corner ι → Corner ι → Pt ι → Pt ι → ℝ

def Link.d (A : Link ι) (g : ι → G) (u v w : Corner ι) (x y : Pt ι) : ℝ := A g v w x y - A g u w x y + A g u v x y

variable [Finite ι]

namespace Mesh

variable (M : Mesh ι)

variable {M} {Θ : Quadric ι} {A : Link ι}

local macro "together" : term => `(fun _ ⟨z, a, b, c, d⟩ =>
  Mesh.together z (by simp [Fin.forall_fin_succ, a, b, Mesh.sees_lead c, Mesh.sees_lead d]) (Fin.forall_fin_two.2 ⟨by assumption, by assumption⟩))

end Mesh

end SteinbergRankThree.Picard.Minors
