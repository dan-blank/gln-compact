import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

open TensorProduct

set_option synthInstance.maxHeartbeats 200000

namespace PadicSections.G.TwoFoldTensorInjectivity

variable (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

abbrev A2 := F ⊗[k] F

instance instDomA2 : IsDomain (A2 k F) := PadicSections.G.isDomain_tensorProduct_of_isAlgClosed₂ k F F

abbrev K2 := FractionRing (A2 k F)

abbrev A3 := K2 k F ⊗[k] F

instance instDomA3 : IsDomain (A3 k F) := PadicSections.G.isDomain_tensorProduct_of_isAlgClosed₂ k (K2 k F) F

end PadicSections.G.TwoFoldTensorInjectivity
