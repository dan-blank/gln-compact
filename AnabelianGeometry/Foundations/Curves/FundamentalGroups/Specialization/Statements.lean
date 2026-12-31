import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S3SpecCut

def ExtensionExists : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (V : ValuationSubring K),
    ∃ U : ValuationSubring N, U.comap (algebraMap K N) = V

end S3SpecCut
end K
end PadicSections

end
