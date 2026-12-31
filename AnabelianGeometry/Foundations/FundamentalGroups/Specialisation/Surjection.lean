import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace GaloisReductionSurjection

open GenusZeroSpecialisation HR Polynomial

theorem isGalois_ratFunc_ma {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'} : IsGalois (RatFunc k') (MarkedLineTower l a) :=
  twT_isGalois k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)

attribute [local instance] isGalois_ratFunc_ma

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

end GaloisReductionSurjection

open GaloisReductionSurjection

end G
end PadicSections
