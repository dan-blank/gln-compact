import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GroupStatement

namespace PadicSections.G.GoodGraphLimit

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy

variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

def IsClosedLiftRelation (F U : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E)
    (Gr : Subgroup (E × G)) : Prop :=
  IsClosed (Gr : Set (E × G)) ∧ (∀ g : G, ∃ e : E, (e, g) ∈ Gr) ∧
    (∀ (e : E) (g : G), (e, g) ∈ Gr → QuotientGroup.mk' F e = d g) ∧
    (∀ e : E, (e, (1 : G)) ∈ Gr ↔ e ∈ U) ∧
    (∀ h : G, d h = 1 → c h ∈ U → ((1 : E), h) ∈ Gr)

def Good (F U : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E)
    (Gr : Subgroup (E × G)) : Prop :=
  IsClosedLiftRelation F U d c Gr ∧ ∀ (e : E) (g : G), (e, g) ∈ Gr → ∃ u ∈ U, IsConjBySubgroup F (c g) (u * e)

end PadicSections.G.GoodGraphLimit
