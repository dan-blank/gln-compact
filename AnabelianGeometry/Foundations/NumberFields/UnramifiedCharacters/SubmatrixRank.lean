import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def o {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι k) : ℕ :=
  ((univ : Finset (Finset ι × Finset ι)).filter fun IJ => Disjoint IJ.1 IJ.2).sup
    fun IJ => (A.submatrix (fun i : IJ.1 => i.1) (fun j : IJ.2 => j.1)).rank

end CharactersAndValuations
end G
end PadicSections
