import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

class WRing (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] : Prop where
  free : Module.Free ℤ_[p] R
  fin : Module.Finite ℤ_[p] R
  top : IsModuleTopology ℤ_[p] R

end Hzk
end G
end PadicSections
