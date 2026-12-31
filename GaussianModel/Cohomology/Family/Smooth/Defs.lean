import GaussianModel.Cohomology.Classes.Sheaf.Defs

namespace RamanujanBound.Variety.Rep
open CategoryTheory
variable {k : Type} [Field k] {X : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ]

structure SheafExact {E F G : X.Rep Λ} (u : E ⟶ F) (v : F ⟶ G) : Prop where
  zero (m : E) : v (u m) = 0
  exact : X.ExactOn .univ u.hom v.hom

end RamanujanBound.Variety.Rep
