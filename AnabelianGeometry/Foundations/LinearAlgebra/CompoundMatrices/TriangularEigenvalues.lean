import Mathlib
import AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.TriangularCharpoly

namespace PadicSections
namespace G
namespace CompoundMatrixTriangularRoots

open Matrix Polynomial

variable {k : Type*} [Field k]

def wt {m i : ℕ} (b : Fin m → ℕ) (S : Set.powersetCard (Fin m) i) : ℕ :=
  ∑ a : Fin i, b (Set.powersetCard.ofFinEmbEquiv.symm S a)

noncomputable def key {m i : ℕ} (b : Fin m → ℕ) (S : Set.powersetCard (Fin m) i) :
    Lex (ℕ × Fin (Fintype.card (Set.powersetCard (Fin m) i))) :=
  toLex (wt b S, Fintype.equivFin _ S)

end CompoundMatrixTriangularRoots
end G
end PadicSections
