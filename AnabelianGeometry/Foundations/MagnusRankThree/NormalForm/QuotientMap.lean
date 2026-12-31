import AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

noncomputable abbrev SymplecticQuotientMap (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) :=
  RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0)

end MagnusRankThree
end PadicSections
