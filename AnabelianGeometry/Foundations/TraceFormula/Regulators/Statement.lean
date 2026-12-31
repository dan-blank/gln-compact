import AnabelianGeometry.Foundations.Statements.FermatCovers.EmbeddingRing
import AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums Classical

def ex {R : Type} [CommRing R] (M : ℕ) (x : R) : AdjoinRoot ((Polynomial.X : Polynomial R) ^ M) :=
  ∑ j ∈ Finset.range M, ((M.factorial ^ j / j.factorial : ℕ) * x ^ j) • AdjoinRoot.root _ ^ j

end TowerRegulators
end G
end PadicSections
