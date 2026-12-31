import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.EulerProductOrbits
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Statements
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

noncomputable section

namespace PadicSections
namespace G
namespace EulerProductAdditivity

open PowerSeries PadicSections.G.EulerProductSignedSet PadicSections.G.VirtualEigenvalueFunctions₂

variable {k : Type} [Field k]

theorem euler_add (n n' : k →₀ ℤ) : euler (n + n') = euler n * euler n' := by
  classical
  unfold euler
  rw [Finsupp.prod_add_index (by simp) (by intro a _ m1 m2; rw [neg_add, zpow_add])]

theorem euler_zero : euler (0 : k →₀ ℤ) = 1 := by simp [euler]

theorem euler_single (b : k) (r : ℤ) : euler (Finsupp.single b r) = oneSubU b ^ (-r) := by
  unfold euler; rw [Finsupp.prod_single_index (by simp)]

end EulerProductAdditivity
end G
end PadicSections
