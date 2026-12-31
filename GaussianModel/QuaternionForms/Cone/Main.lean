import GaussianModel.QuaternionForms.Cone.LocalGroups

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Spin Quaternion
open GaussianFoundations (Flow)
variable {K E ι : Type} [CField K] [VField E] {α : Translations K Flow.line} [α.Integral] {o : α.Place} {C : o.Completion} {s : Spot}

namespace Largest
variable (T : Largest C)

theorem rigid : T.Y.Rigid := by
  obtain ⟨s, h⟩ := α.arithmetic.choose_spec.exists_spot o
  have im := (T.holds (eventually_image C h)).2 _ _ T.obeys
  cases s; exacts [im.elim fun g e => ⟨T.bot, e ▸ span_pin⟩, ⟨T.bot, Eq.symm im ▸ span_top⟩]

theorem unique {c : Const _ →ᵣ 𝒪 E} {x : ι → Point c} {a b} (h : T.disc.Places T.Y x a) (k : T.disc.Places T.Y x b) : ∃ g : S3, ∀ i, b i = g.1 * a i :=
  h.unique k T.rigid

theorem line (h : o.IsOver none) : Scaled.Line T.M.G := Spot.line (T.holds (eventually_image C h)).1

theorem ne_top (h : o.IsOver none) : T.Y.image (inertia _) ≠ ⊤ := ((T.holds (eventually_image C h)).2 _ _ T.obeys).elim fun g e => e ▸ conjBy_pin_ne g

end Largest
end QuaternionForms.Translations
