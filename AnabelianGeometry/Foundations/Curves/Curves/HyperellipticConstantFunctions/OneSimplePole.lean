import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Involution
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.OddFunctions

noncomputable section

open Polynomial Classical

namespace PadicSections
namespace K

universe u

theorem divisor_push_single₃ {K F : Type u} [Field K] [Field F] [Algebra K F] (s : B.ConstantPreservingAut₃ K F)
    (P : B.HPlace K F) :
    B.HDiv.push s (Finsupp.single P (1 : ℤ)) = Finsupp.single (B.HPlace.push s P) 1 := by
  simp [B.HDiv.push, Finsupp.mapDomain_single]

end K
end PadicSections

end
