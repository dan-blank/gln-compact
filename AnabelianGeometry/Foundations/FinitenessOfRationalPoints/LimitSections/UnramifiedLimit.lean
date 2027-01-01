import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

open Matrix

namespace PadicSections
namespace B

abbrev AbsGaloisGroup (k : Type) [Field k] : Type := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k

end B
end PadicSections
