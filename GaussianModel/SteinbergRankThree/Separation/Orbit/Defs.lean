import GaussianModel.SteinbergRankThree.Separation.Contacts.Defs
import GaussianModel.SteinbergRankThree.Generation.Defs

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass CoordinateGeneration

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

def Surface.Var.DenseOrbits (v : S.Var) (H : Set G := .univ) : Prop :=
  ∀ (L : Lin) [Tensor L] [Complete L] (j : PartialFieldEmb v.const L) (z : Ω.Sub Unit → L.Sub Unit), v.IsValue z → (∀ X, v.const X → z X = j X) →
    ∀ (ι : Type) [Finite ι] (T : ι → Frame Ω G P) (ψ : ι → Profile G) (X), (∀ i, T i ∈ v.frames) → (∀ i, S.Fits (T i) (ψ i)) → v.const X → ∀ ε > 0,
      ∃ g ∈ H, rk (Lin.Sub.pi (fun i => z ((T i).K (g • v.pt) (ψ i))) ⊓ j X) < rk (Frame.block T ψ v.pt ⊓ X) + ε

end SteinbergRankThree
