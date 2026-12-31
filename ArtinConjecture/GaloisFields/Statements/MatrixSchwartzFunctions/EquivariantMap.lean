import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix TensorProduct
noncomputable section
namespace ArtinGalois.SchwartzMatrixEquivariantMap
variable {x : LocalCorrespondence.LF} {n : ℕ}
def MatrixSchwartzSpace (x : LocalCorrespondence.LF) (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) x.K → ℂ) where
  carrier := {Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨h.1.comp fun z => c * z, h.2.smul_left⟩
end ArtinGalois.SchwartzMatrixEquivariantMap
