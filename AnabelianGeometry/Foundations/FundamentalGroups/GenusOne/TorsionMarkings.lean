import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LevelSubgroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open B

section Lay

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

abbrev kernelFixedField₂ {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) : Type :=
  IntermediateField.fixedField lam.ker

instance lyY_alg {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) :
    Algebra k (kernelFixedField₂ lam) :=
  ((algebraMap L (kernelFixedField₂ lam)).comp (algebraMap k L)).toAlgebra

end Lay

end GenusOneLevelSubgroup
end G
end PadicSections
