import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement

noncomputable section

namespace PadicSections
namespace G
namespace ModelTowerLift

open B HR TowerLiftExistence

def T0 {K L A L₁ : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] [Field L₁]
    {n l : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (jL : L₁ →+* L) : Set (twT (HE.Cl K) L A l (Set.range S)) :=
  {y | ∃ P : Polynomial L₁, P ≠ 0 ∧ P.eval₂ ((algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp jL) y = 0}

end ModelTowerLift
end G
end PadicSections
