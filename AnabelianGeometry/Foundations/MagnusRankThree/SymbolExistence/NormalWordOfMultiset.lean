import AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs
import ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

namespace NormalWordMaps

variable {g : ℕ} (hg : 1 ≤ g)

noncomputable def nu (μ : Multiset (SL g)) : List (SL g) :=
  List.replicate (μ.count (⟨0, hg⟩, true)) (⟨0, hg⟩, true) ++
    (μ.filter (· ≠ (⟨0, hg⟩, true))).toList

end NormalWordMaps
end MagnusRankThree
end PadicSections
