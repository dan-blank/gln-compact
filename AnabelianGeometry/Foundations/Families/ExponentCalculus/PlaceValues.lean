import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.PointMultisets

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace PointExtensionValues

open SupportedGroupRingBracket BracketAtFixedPoints PointwiseUnitMultisets

theorem geo (x j : ℕ) (hx : 1 ≤ x) : (x - 1) * ∑ i ∈ Finset.range j, x ^ i = x ^ j - 1 := by
  have h := geom_sum_mul (x : ℤ) j
  have h1 : 1 ≤ x ^ j := Nat.one_le_pow _ _ hx
  zify [hx, h1]
  linear_combination h

variable (X : ExponentCalculusContext p l n π)

theorem typeFamilyOnPlaces_fHyp_of_HB (hB : ExponentCalculusHypotheses X) : GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces X.C X.PL X.ze X.m X.b) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h

theorem place_deg_eq_one_of_isAlgClosed {k F : Type} [Field k] [hk : IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (V : HPlace k F) : V.deg = 1 :=
  (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 V

theorem deg1 (hB : ExponentCalculusHypotheses X) (s : {s // s ∈ X.PL}) (V : HPlace (kF (K := K) p) (X.C.L s.1)) : V.deg = 1 := by
  have hF := typeFamilyOnPlaces_fHyp_of_HB X hB
  have hac : IsAlgClosed (kF (K := K) p) := hF.1.1
  have hfun : IsFunField (kF (K := K) p) (X.C.L s.1) := (hF.1.2.2.2.2.2 s).1
  exact place_deg_eq_one_of_isAlgClosed (hk := hac) hfun V

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)

end PointExtensionValues
end HR
end G
end PadicSections
