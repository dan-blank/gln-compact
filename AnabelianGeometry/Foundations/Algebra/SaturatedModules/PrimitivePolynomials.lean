import AnabelianGeometry.Foundations.Algebra.SaturatedModules.Basic

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem mem_pA_iff_red_eq_zero (hX : X.IsFrobeniusLevelData) (a : X.A) : a ∈ X.pA ↔ X.red a = 0 := by
  rw [← ker_reduction_of_isFrobeniusLevelData X hX, RingHom.mem_ker]

theorem isPrime_ideal_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : X.pA.IsPrime := by
  rw [← ker_reduction_of_isFrobeniusLevelData X hX]
  exact RingHom.ker_isPrime X.red

end FrobeniusLevelData
end Hzk
end G
end PadicSections
