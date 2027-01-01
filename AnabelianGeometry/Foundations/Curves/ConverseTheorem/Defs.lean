import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces

noncomputable section

namespace PadicSections
namespace G
namespace Cap

open B HR GeometricGaloisSubgroup

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  (T : IntermediateField L A)

abbrev TowerAutomorphismGroup : Type := T ≃ₐ[L0] T

variable {L0 T}

variable (L0 T)

end Cap
end G
end PadicSections
