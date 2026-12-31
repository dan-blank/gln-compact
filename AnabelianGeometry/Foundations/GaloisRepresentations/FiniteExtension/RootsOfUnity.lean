import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.PolynomialLemmas
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart

noncomputable section

namespace PadicSections
namespace G
namespace RootsOfUnityModPrimePower

open Polynomial Matrix CharpolyRootsOfUnityProduct HR

theorem nontriv (PP : ValuationSubring Qb) (p c : ℕ) (hp : PP.valuation (p : Qb) < 1) (hc : 1 ≤ c) :
    Nontrivial (PP ⧸ Ideal.span {((p : PP) ^ c)}) := by
  apply Ideal.Quotient.nontrivial_iff.2
  intro htop
  have hmem : ((p : PP) ^ c) ∈ IsLocalRing.maximalIdeal PP := by
    apply Ideal.pow_mem_of_mem _ _ _ (by omega)
    rw [ValuationSubring.valuation_lt_one_iff]
    simpa using hp
  rw [Ideal.span_singleton_eq_top] at htop
  exact (IsLocalRing.mem_maximalIdeal _).1 hmem htop

end RootsOfUnityModPrimePower
end G
end PadicSections
