import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.NearlyRegularInterior
import GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.PolytopeToPolarisation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Filter Products Products.Rough
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple)

variable {P K : Type} [Divisors P] [OpField K] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {a b c e h u x z w : Deg H} {δ η : ℝ} {s t : Y.Ring}

def IsLinear (u : Deg H) : Prop := IsConvex u.1 ∧ IsConvex (-u).1

theorem Splits.mono (s : Splits U z w x δ) (l : δ ≤ η) : Splits U z w x η := ⟨s.1, s.2, by grw [s.3, l], by grw [s.4, l]⟩

end FormsAsCovers.Summit.Prime.Split
