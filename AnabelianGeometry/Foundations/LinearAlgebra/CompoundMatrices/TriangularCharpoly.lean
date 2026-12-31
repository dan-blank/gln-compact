import Mathlib

namespace PadicSections
namespace G
namespace BlockTriangularCharpoly

open Matrix Polynomial

theorem roots_prod {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] (d : ι → R) :
    (∏ i, (X - C (d i))).roots = Finset.univ.val.map d := by
  rw [Finset.prod_eq_multiset_prod, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map d),
    Multiset.map_map]
  rfl

end BlockTriangularCharpoly
end G
end PadicSections
