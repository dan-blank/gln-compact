import GaussianModel.MaassForms.Curve.Defs

namespace Maass.Descent
open GaussianFoundations Filter

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] (C : Curve k G P)

def SharedCrossings (f : G) : Prop := ∃ (α : Profile G) (m : ℝ), α ≠ 0 ∧ ∀ s : Finset G, ∃ S : Divisor G P, ∀ᶠ w in atTop,
  ∃ T ∈ C.frames, ∃ T' ∈ C.frames, ∃ X ≤ T'.K 0, Disjoint T.sites T'.sites ∧ α.mass < T.width ∧ T'.width = w ∧ On T'.sites X ∧
    exc (T'.K 0) X ≤ T'.unit * m ∧ ∀ g ∈ s, ∃ ψ ψ' : Profile G,
      (∀ y : P, IsBox ψ (α.about y) (α.about y) ∧ IsBox ψ' (α.about ((g * f * g⁻¹) • y)) (α.about y)) ∧
        T.K 0 ⊓ (T'.K S ⊓ X) ≤ T.D T' ψ ⊔ T.D T' ψ'

end Maass.Descent
