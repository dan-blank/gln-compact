import ArtinConjecture.AllFields.Lifts.LiftingRing.Defs
import ArtinConjecture.AllFields.Lifts.LiftingRing.LieAlgebra
import ArtinConjecture.AllFields.GaloisPoints.Restriction
import ArtinConjecture.AllFields.BaseChange.Main.Defs
import ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {O R R' k : Type} [CommRing O] [PComplete p O] [CommRing R] [CommRing R'] [Field k]
  {b : Base F} {S : F.Lev} (Γ : Subgroup (𝔾 p))

abbrev LieAlgebraIndex (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1) ⊕ Fin n
variable (n b R) in
structure Fam where
  t : Fin n → R
  φ : b.ram → F.G
  frob : ∀ v : b.ram, v.1.place.IsFrob F.G (φ v)
  (Φ T Z : b.ram → El n R)

namespace Fam
variable (X : Fam n R b)
@[simps] def map (f : R → R') : Fam n R' b := ⟨f ∘ X.t, X.φ, X.frob, fun v => (X.Φ v).map f, fun v => (X.T v).map f, fun v => (X.Z v).map f⟩
def Ok : Prop := ∀ v : b.ram, IsTame b X.t v (X.φ v) (X.Φ v) (X.T v) (X.Z v)
end Fam

end ArtinAllFields.GaloisLifts.LiftingRing
