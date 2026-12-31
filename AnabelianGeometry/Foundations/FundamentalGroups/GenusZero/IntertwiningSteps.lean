import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2

def IntertwinesConjugation₂ {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E] {E' : Type} [Group E']
    [TopologicalSpace E'] (π : E →* G) (π' : E' →* G) (be : π.ker ≃ₜ* π'.ker) (e : E) (e' : E') :
    Prop :=
  ∀ x y : π.ker, (y : E) = e * (x : E) * e⁻¹ → (be y : E') = e' * (be x : E') * e'⁻¹

def Iso : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' → ∀ be0 : π.ker ≃ₜ* π'.ker,
    (∀ e : E, ∃ e' : E', π' e' = π e ∧ IntertwinesConjugation₂ π π' be0 e e') →
    (∀ z : π'.ker, (∀ y : π'.ker, z * y = y * z) → z = 1) →
    ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧ ∀ x : π.ker, (Ps x : E') = be0 x

end Nf0SL2

end G
end PadicSections
