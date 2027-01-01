import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Line
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Edge
open Chars Laurent
variable {p : ℕ} [hp : Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] {r M : ℝ} {c : ℕ}
  {E : Edge p G} {χ δ : Chars G C} {f g : Chars G C → C} {X : Set (Chars G C)} {a : ℤ → C}

variable (E) in
def lcoeff (f : Chars G C → C) (m : ℤ) (δ : Chars G C) : C :=
  Classical.epsilon (fun a : ℤ → C => ∀ᶠ χ in E.along δ, HasSum (fun m => a m * E.t χ ^ m) (f χ)) m

variable [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]

variable (E) in
theorem top_along (δ : Chars G C) : E.top.along δ = E.along δ := along_congr (E := E) (E' := E.top) (fun _ => Iff.rfl) le_top δ

variable [CompleteSpace C] [IsAlgClosed C]

end ArtinSoluble.L.Edge
