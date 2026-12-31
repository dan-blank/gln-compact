import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace RootOfUnityValuation

open IntermediateField HE

theorem val_root {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) (hm : m ≠ 0)
    (h : a ^ m = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hm))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hm))

end RootOfUnityValuation
end G
end PadicSections
