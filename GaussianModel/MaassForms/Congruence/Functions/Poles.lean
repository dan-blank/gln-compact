import GaussianModel.MaassForms.Factor.Basic
noncomputable section
namespace Maass.Congruence
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Factor Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {E E' E'' A : Divisor G P} {δ δ' : ℝ} {T : Frame Ω G P} {R : Ω.Sub (ι ⊕ κ)}
  {f f' : Ω.Map ι κ} {g : Ω.Map κ μ}

abbrev Signed (P : Type) := (P → ℝ) × ℝ

def signed : Divisor G P →+ Signed P := ⟨⟨fun E => (E, E.mass), by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩

@[simp] theorem signed_snd : (signed E).2 = E.mass := rfl

end Maass.Congruence
