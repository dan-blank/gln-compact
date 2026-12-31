import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueFieldIsomorphism
import AnabelianGeometry.Foundations.Curves.CubicCover.GenusOne
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.Assembly.GoodReduction.Lift
import AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingExtension

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

theorem comap_valuation_lt_one_iff {F E : Type} [Field F] [Field E] (g : F →+* E) (W : ValuationSubring E) (x : F) :
    (W.comap g).valuation x < 1 ↔ W.valuation (g x) < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, Ne, Ne, GaussRingUniqueExtension₃.val_one_comap]

end AffineCurveCorrespondences
end G
end PadicSections
