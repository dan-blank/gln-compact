import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

section Fam

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

structure MarkedFamilyData (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] (π : E →* HE.GK K) where
  Fm : PlaceCalculusFamily K
  aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p)
  al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker

end Fam

end HR
end G
end PadicSections
