import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.PlaceValues

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace BracketSumWeights

open SupportedGroupRingBracket BracketAtFixedPoints PointwiseUnitMultisets PointExtensionValues

variable (X : ExponentCalculusContext p l n π)

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)
  (rh : ι → KKs (l := l) X.b X.q' → ℕ)

def cl (is : List ι) {N : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) : UnitsGroupRing₂ :=
  ∑ k : KKs (l := l) X.b X.q', brB X (fun s x => be s x ^ (k : ℕ)) t *
    ofUnitsMultiset ((ResidueUnitProductMultiset X H rh (pre X t) k is).map fun e => X.te e)

end BracketSumWeights
end HR
end G
end PadicSections
