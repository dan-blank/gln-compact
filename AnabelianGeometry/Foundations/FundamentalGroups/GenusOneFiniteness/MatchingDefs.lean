import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR GenusOneLevelSubgroup MultiplicityOne₂ Fin1 FrattiniFrame
namespace Fin1
variable {l n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def W1 (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker) (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (e : E) : Prop :=
  IsGenus C.k C.L 1 ∧ FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e
def H1 (n : ℕ) (P : ∀ (l : ℕ) [Fact l.Prime] (G E : Type) [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* G), (Fin n → π.ker) → ∀ I : Type, (I → Cv l) → (π.ker →* Multiplicative (Fin 2 → ℤ_[l])) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G), Continuous π → Function.Surjective π → ∀ (c : Fin n → π.ker) (I : Type) (C : I → Cv l),
    Dense {g | ∃ i lab Q al ph e, π e = g ∧ W1 π c (C i) lab Q al ph e} → ∀ la, IsAdicLabelling l c la → P l G E π c I C la
end Fin1
end G
end PadicSections
