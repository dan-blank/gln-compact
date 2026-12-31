import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

def IsNonIsotrivial (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ J : Finset F, Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤ →
    ∃ x ∈ J, ∃ y ∈ J, AlgebraicIndependent (⊥ : Subfield F) ![x, y]

section G

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]

variable (k A) in
abbrev TT (F : Type) [Field F] [Algebra k F] [Algebra F A] (l : ℕ) : Type := ↥(PadicSections.G.twT k F A l ∅)

end G

end PadicSections.G.Mv
