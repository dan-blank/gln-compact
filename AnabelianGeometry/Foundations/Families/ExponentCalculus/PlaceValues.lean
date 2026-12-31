import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.Statements
import AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace PointExtensionValues

variable (X : ExponentCalculusContext p l n π)

theorem place_deg_eq_one_of_isAlgClosed {k F : Type} [Field k] [hk : IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (V : HPlace k F) : V.deg = 1 :=
  (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 V

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)

end PointExtensionValues
end HR
end G
end PadicSections
