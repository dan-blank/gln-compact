import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.CompletedAlgebra
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

instance instAlgebraPadicIntAdjoin {l : ℕ} [Fact l.Prime] (z : Kb l) : Algebra ℤ_[l] (PadicIntAdjoin₂ z) :=
  inferInstanceAs (Algebra ℤ_[l] (Algebra.adjoin ℤ_[l] ({z} : Set (Kb l))))

end OuterAction₂
end G
end PadicSections
