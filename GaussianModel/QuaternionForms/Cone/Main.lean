import GaussianModel.QuaternionForms.Cone.LocalGroups

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Spin Quaternion
open GaussianFoundations (Flow)
variable {K E ι : Type} [CField K] [VField E] {α : Translations K Flow.line} [α.Integral] {o : α.Place} {C : o.Completion} {s : Spot}

namespace Largest
variable (T : Largest C)

theorem line (h : o.IsOver none) : Scaled.Line T.M.G := Spot.line (T.holds (eventually_image C h)).1

theorem ne_top (h : o.IsOver none) : T.Y.image (inertia _) ≠ ⊤ := ((T.holds (eventually_image C h)).2 _ _ T.obeys).elim fun g e => e ▸ conjBy_pin_ne g

end Largest
end QuaternionForms.Translations
