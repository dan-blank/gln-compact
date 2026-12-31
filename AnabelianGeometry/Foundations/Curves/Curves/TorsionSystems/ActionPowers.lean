import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

section Gen

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem div0_push (s : ConstantPreservingAut₃ k F) {x : HDiv k F} (hx : x ∈ DegreeZeroDivisors k F) :
    HDiv.push s x ∈ DegreeZeroDivisors k F := by
  have h := HDiv.deg_push placeDegreeAutInvariant_holds s x
  change degHom k F (HDiv.push s x) = 0
  change degHom k F x = 0 at hx
  change HDiv.deg (HDiv.push s x) = 0
  change HDiv.deg x = 0 at hx
  rw [h, hx]

end Gen

end K
end PadicSections
