import Mathlib

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set

scoped instance (priority := low) infinite_of_free (O : Type) [CommRing O] [IsDomain O] [Module.Free ℤ O] :
    Infinite O := Module.Free.infinite ℤ O

end CellEstimates.ExpPolynomialsAndLatticeHeights
