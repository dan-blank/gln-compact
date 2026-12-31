import ArtinConjecture.GaloisFields.Topology.InvariantFans.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFan
open Classical Pointwise

def BarySub : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)) (P : Set (Finset E)), OpenCone Ω → ProperOn act Ω → IsPolyhedralFan Ω P → IsInvariantPolyhedralFan act P →
    ∃ F : Set (List E), IsSimplicialFan Ω F ∧ Inv act F ∧
      ∀ g ∈ F, ∃ Q ∈ P, coneOf g \ {0} ⊆ {x | ∃ t : ℝ, 0 < t ∧ t • x ∈ convexHull ℝ (↑Q : Set E)}

def Refine : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)) (𝒱 : Set (Set E)), OpenCone Ω → ProperOn act Ω → IsSimplicialFan Ω F →
    Inv act F → AdmCover act Ω 𝒱 →
    ∃ F' : Set (List E), IsSimplicialFan Ω F' ∧ Inv act F' ∧ FanSubordinate F' 𝒱 ∧ ∀ g ∈ F', ∃ h ∈ F, coneOf g ⊆ coneOf h

end ArtinGalois.TFan
