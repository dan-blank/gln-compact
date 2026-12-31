import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs

namespace PadicSections
namespace G

def FiniteModuleLimit.Good {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) : Prop :=
  (∀ a (h : a ≤ a) (x : L.X a), L.t a a h x = x) ∧
  (∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (x : L.X c),
    L.t a b hab (L.t b c hbc x) = L.t a c (hab.trans hbc) x)

end G
end PadicSections
