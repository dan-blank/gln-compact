import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.SubquotientRounding
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic Grand.GradedComplexes
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.Hodge (boundaryConstantCost)

variable {ι : Type} {r N : ℕ} [NeZero r] {𝒰 : Ultrafilter ι} {L : ι → Stage r}

variable (r) in
def factors : ℕ := Robustness.Hodge.factors r + 1

abbrev widen (l : Stage r) {g : l.G} (nef : g ∈ l.A.nef) : Stage r :=
  { l with h := l.h + factors r • g, ample := ample_of l.ample (nef_of (nsmul_mem nef (factors r))) }

end FormsAsCovers.Summit.Prime.Split
