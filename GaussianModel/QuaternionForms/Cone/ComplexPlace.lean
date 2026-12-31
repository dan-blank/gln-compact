import GaussianModel.QuaternionForms.Cone.Main
import GaussianModel.QuaternionForms.Position.Algebra.Main
import GaussianModel.QuaternionForms.Cone.StandardRepresentation.FramedLattices

namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Cone Spin
open GaussianFoundations (Flow)
open GaussianFoundations.Lie.S3 (J)
variable {K : Type} [CField K] {α : Translations K Flow.line} [α.Integral] {o₀ : α.Place}

theorem Largest.real {C : o₀.Completion} (T : Largest C) : (Pt.ground C.F).algebra = ⊥ := T.obeys.real T.rigid ((Hat.of _).comp T.M.φ) fun γ m a => by
  simp [T.M.covers.apply_map, show T.M.π γ = 1 from o₀.pos_injective (by simpa using m)]

end QuaternionForms.Translations
