import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoFactors
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Tree

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Divisor Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v} {I I' : ℕ}
  {b s : ℝ} {N : Set G} {g : G} (B : Branch 𝓛 I) (B' : Branch 𝓛 I') (k : Fin I → ℕ) (k' : Fin I' → ℕ) (T T' : Frame Ω G P) (β ψ : Profile G)

namespace Numbers

abbrev frames (o : Option (Fin I)) : Frame Ω G P := o.elim B.root fun j => (B.leaf j).frame (k j)

abbrev Edge (I I' : ℕ) := Option (Option (Fin I) ⊕ Option (Fin I'))

abbrev up (o : Edge I I') : Option (Edge I I') :=
  o.elim none (Sum.elim (·.elim none fun _ => some (some (.inl none))) (·.elim (some none) fun _ => some (some (.inr none))))

end Numbers

open Numbers

variable {B B' k k' T T' β ψ} (m : T ∈ v.frames ∧ T' ∈ v.frames) (f : Four T T' B.sites B'.sites) (near : ∀ x ∈ tsupport ψ, g * x ∈ N)
  (cell : tsupport β.star ⊆ N) (peak : b * ψ.peak ≤ s ∧ b * β.peak ≤ s ∧ b * ∑ j, (B.α j).peak ≤ s ∧ b * ∑ j, (B'.α j).peak ≤ s)
  (wide : 2 * s ≤ T.width ∧ 2 * s ≤ T'.width ∧ 2 * s ≤ B.root.width ∧ 2 * s ≤ B'.root.width)
  (l : ∀ j, tsupport (B.α j) ⊆ N ∧ b * (B.α j).peak ≤ ((B.leaf j).frame (k j)).width)
  (l' : ∀ j, tsupport (B'.α j) ⊆ N ∧ b * (B'.α j).peak ≤ ((B'.leaf j).frame (k' j)).width)

include m f near cell peak wide l l'

end SteinbergRankThree.Picard.Modules
