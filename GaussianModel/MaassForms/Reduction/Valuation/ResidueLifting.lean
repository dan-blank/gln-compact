import GaussianModel.MaassForms.Reduction.Defs
import GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {F k : Lin} {ι κ : Type} [Finite ι] [Finite κ]

section
variable [Ranked F] [Ranked k] {R : F.Sub (ι ⊕ κ)} {A' A X Y : F.Sub ι} {B' B : F.Sub κ}

theorem map_inf_of_sup (φ : Spec F k) (h : φ X ⊔ φ Y = ⊤) : φ (X ⊓ Y) = φ X ⊓ φ Y :=
  φ.map_inf_iff.2 (φ.map_sup_of_rk (by simpa [h] using rk_le_card _))

theorem map_sup_of_inf (φ : Spec F k) (h : φ X ⊓ φ Y = ⊥) : φ (X ⊔ Y) = φ X ⊔ φ Y := φ.map_inf_iff.1 (φ.map_inf_of_rk (by simp [h]))

end

variable [Tensor F] [Tensor k] {ρ : Point F k}

variable [Complete k] [IsRich k] {A' A : F.Sub ι} {B' B : F.Sub κ} {Y : k.Sub ι}

end Maass.Reduction.Valuation
