import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Classical in
def reduceModPrimePow₃ (PP : ValuationSubring Qb) (p c : ℕ) (a : Qb) : PP ⧸ Ideal.span {((p : PP) ^ c)} :=
  if h : a ∈ PP then Ideal.Quotient.mk _ ⟨a, h⟩ else 0

def EigIs {N : Type} [Field N] {n : ℕ} (ι : Qb →+* AlgebraicClosure N)
    (M : Matrix (Fin n) (Fin n) N) (A : Multiset Qb) : Prop :=
  M.charpoly.map (algebraMap N (AlgebraicClosure N)) = (A.map fun a => Polynomial.X - Polynomial.C (ι a)).prod

end HR
end G
end PadicSections
