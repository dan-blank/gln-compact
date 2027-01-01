import Mathlib
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements

namespace PadicSections
namespace G

open B

def KummerUnramified : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (n : ℕ) (f : F) (D : HDiv k F) (V : HPlace k F), (n : k) ≠ 0 → 1 ≤ n → IsDivOf k F f D →
      (n : ℤ) ∣ D V → ∀ C : KummerCover k F n f, ∀ W : HPlace k C.E, FunctionFieldPlaceLiesOver W V →
        ∀ t : F, IsUnif V t → IsUnif W (algebraMap F C.E t)

end G
end PadicSections
