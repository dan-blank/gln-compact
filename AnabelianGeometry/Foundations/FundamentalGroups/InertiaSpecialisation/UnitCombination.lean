import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterDecomposition

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR

variable {k : Type} [Field k]

theorem toAdd_eq_zero {N : ℕ} {u : Multiplicative (ZMod N)} (h : Multiplicative.toAdd u = 0) : u = 1 := by
  rw [← ofAdd_toAdd u, h, ofAdd_zero]

end KummerCharacterDecomposition
end G
end PadicSections
