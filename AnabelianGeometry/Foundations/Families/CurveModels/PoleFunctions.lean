import Mathlib
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ValuesAtPlaces
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}
  (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ) (r₀ : ℕ)
  (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))))

def PoleEx {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (j : ℕ) (f : L) : Prop :=
  f ∈ LSp (K := k) (F := L) ((j : ℤ) • Finsupp.single c 1) ∧ f ∉ LSp (K := k) (F := L) (((j : ℤ) - 1) • Finsupp.single c 1)

end HR
end G
end PadicSections
