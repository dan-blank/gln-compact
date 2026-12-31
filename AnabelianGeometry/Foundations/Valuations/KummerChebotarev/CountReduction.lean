import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts

noncomputable section

namespace PadicSections
namespace G

def ValuationRingExtendsAlgebraic : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Algebra.IsAlgebraic K L →
    ∀ v : ValuationSubring K, ∃ V : ValuationSubring L, V.comap (algebraMap K L) = v

end G
end PadicSections
