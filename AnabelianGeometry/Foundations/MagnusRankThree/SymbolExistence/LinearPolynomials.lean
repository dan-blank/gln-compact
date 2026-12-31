import AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs
import ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration
namespace WordLiftLinearPart

open MvPolynomial

def Lin {E R : Type} [DecidableEq E] [CommRing R] (P : MvPolynomial E R) : Prop :=
  ∀ μ : Multiset E, Multiset.card μ ≠ 1 → coeff (Multiset.toFinsupp μ) P = 0

end WordLiftLinearPart
end MagnusRankThree
end PadicSections
