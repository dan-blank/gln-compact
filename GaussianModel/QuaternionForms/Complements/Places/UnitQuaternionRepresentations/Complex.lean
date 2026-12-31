import GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Compositum
import GaussianModel.QuaternionForms.Cone.ComplexPlace

noncomputable section
namespace QuaternionForms.Text.Spins.Compositum
open GaussianFoundations.Laurent Set Function Filter Cone Translations Spin
open GaussianFoundations (Flow)
open GaussianFoundations.Lie.S3 (I J)
variable {K E : Type} [CField K] [VField E] {α : Translations K Flow.line} [α.Integral] {Z : Flow} {X : α.Extension Z} {o : X.β.Place} {o₀ : α.Place}
  {C : o₀.Completion} {B : o.Completion} (Q : Compositum C B) {Y : Shape o.D}

attribute [local instance] Position.hasConst_int

omit [α.Integral] in
theorem map_eq_one {σ} : Q.π σ = 1 ↔ pos σ = 0 := by rw [← Q.π.pos_map]; exact Subtype.ext_iff

variable (y : B.disc.Obeys Y) (bot : Y.H = ⊥)
include y bot

include Q in
theorem real : (Pt.ground C.F).algebra = ⊥ :=
  (Q.obeys y bot).real (Q.rigid y bot) (Q.j.comp Q.φ) fun γ m a => by simp [Q.equivariant, Q.covers.apply_map, Q.map_eq_one.2 m]

end QuaternionForms.Text.Spins.Compositum
