import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.CodimensionOne

noncomputable section

namespace PadicSections
namespace K
namespace RiemannRochDimensionChain

open RiemannRochSubspace₂

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem deg_add (A B : PadicSections.B.HDiv K F) :
    PadicSections.B.HDiv.deg (A + B) = PadicSections.B.HDiv.deg A + PadicSections.B.HDiv.deg B :=
  (PadicSections.B.degHom K F).map_add A B

end RiemannRochDimensionChain
end K
end PadicSections

end
