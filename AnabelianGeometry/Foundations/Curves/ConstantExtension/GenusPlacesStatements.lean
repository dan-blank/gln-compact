import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

noncomputable section

namespace PadicSections
namespace G

open B

def ConstExtPlacesCard : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (S : Finset (HPlace ka K)),
    IsFunField ka K →
    (letI := constantExtensionAlgebra ka K; (constantExtensionPlacesOver ka K S).Finite ∧ ((constantExtensionPlacesOver ka K S).ncard : ℤ) = hcDegS S)

end G
end PadicSections

end
