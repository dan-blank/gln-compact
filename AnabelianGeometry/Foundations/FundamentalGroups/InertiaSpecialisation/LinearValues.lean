import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer
import AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorPlaceValue

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR

variable {k : Type} [Field k]

theorem cM_inj {l n : ℕ} {a : Fin n → Option k} {c c' : k} (h : cM l a c = cM l a c') : c = c' := by
  have := congrArg Subtype.val h
  rw [cM_coe, cM_coe] at this
  exact (algebraMap k (AlgebraicClosure (RatFunc k))).injective this

end LinearFactorPlaceValue
end G
end PadicSections
