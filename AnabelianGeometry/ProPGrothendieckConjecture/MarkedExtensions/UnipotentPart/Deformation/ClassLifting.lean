import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule
section
variable {O O' R A J : Type} [Group O] [TopologicalSpace O] [Group O'] [TopologicalSpace O'] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CommRing A] [Fintype J]
  {θ : O →* R} {a : R →+* A} {z : J → O} {d : J → R}
def cocyclesGivenByRelationValues (θ : O →* R) (z : J → O) (d : J → R) : Prop := (∀ v, ∑ i, d i * v i = 0 ↔ ∃ y, IsContinuousCocycle₃ θ y ∧ y ∘ z = v) ∧ ∃ T : O → J → R, ∀ y, IsContinuousCocycle₃ θ y → ∀ x, y x = ∑ i, T x i * y (z i)
omit [IsTopologicalRing R]
end
end ProPGrothendieck.MarkedExtensions₂.B
