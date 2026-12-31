import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.NearlyRegularInterior
import GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.PolytopeToPolarisation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Filter Products Products.Rough
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple)

variable {P K : Type} [Divisors P] [OpField K] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {a b c e h u x z w : Deg H} {δ η : ℝ} {s t : Y.Ring}

def IsLinear (u : Deg H) : Prop := IsConvex u.1 ∧ IsConvex (-u).1

theorem IsLinear.smul (l : IsLinear u) (r : ℝ) : IsLinear (r • u) := (le_total 0 r).elim (fun p => ⟨convex_smul l.1 p, convex_of (convex_smul l.2 p)⟩)
  fun p => ⟨convex_of (convex_smul l.2 (neg_nonneg.2 p)), convex_of (convex_smul l.1 (neg_nonneg.2 p))⟩

theorem Splits.mono (s : Splits U z w x δ) (l : δ ≤ η) : Splits U z w x η := ⟨s.1, s.2, by grw [s.3, l], by grw [s.4, l]⟩

end FormsAsCovers.Summit.Prime.Split
