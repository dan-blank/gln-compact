import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Corollary
import GaussianModel.LanglandsGroup.Group.Morphisms
import GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

open Filter Function Matrix
open GaussianFoundations.Motives (GalQ)
open GaussianFoundations.Lie (IsLie)

noncomputable section
namespace GeneralLinearForms.Unique

def ph (Z : GaussianFoundations.Flow) : Z →ₜ* Z.ker := ⟨Z.phase.codRestrict Z.ker Z.pos_phase, Z.continuous_phase.subtype_mk _⟩
theorem proj_apply_of_mem_ker (Z : GaussianFoundations.Flow) (x : Z.ker) : ph Z x = x := Subtype.ext (by
  show Z.phase x = x
  rw [Z.phase_apply, show Z.pos x = 0 from x.2]; simp)

end GeneralLinearForms.Unique
