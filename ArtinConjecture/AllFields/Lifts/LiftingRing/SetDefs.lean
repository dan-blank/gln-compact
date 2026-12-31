import ArtinConjecture.AllFields.Lifts.LiftingRing.Defs
import ArtinConjecture.AllFields.Lifts.LiftingRing.LieAlgebra
import ArtinConjecture.AllFields.GaloisPoints.Restriction
import ArtinConjecture.AllFields.BaseChange.Main.Defs
import ArtinConjecture.AllFields.Monodromy.AmpleLevels
import ArtinConjecture.AllFields.Lifts.Twists.Defs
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
structure Frames (P : GPt F n R) (u : b.ram → El n R) : Prop where
  t : P.t = X.t
  Φ : ∀ v, groupLaw₂ X.t (P.x (X.φ v)) (u v) = groupLaw₂ X.t (u v) (X.Φ v)
  T : ∀ v : b.ram, groupLaw₂ X.t (P.x (tau v.1)) (u v) = groupLaw₂ X.t (u v) (X.T v)
  Z : ∀ v : b.ram, groupLaw₂ X.t (P.x (sigma v.1)) (u v) = groupLaw₂ X.t (u v) (X.Z v)
structure Over (π : R →+* R') (z : 𝒴 n b S →+* R') (f : 𝒴 n b S →+* R) (u : b.ram → El n R) : Prop extends X.Frames (pt f) u where
  red : π.comp f = z
  one : ∀ v, (u v).map π = 1
end Fam

end ArtinAllFields.GaloisLifts.LiftingRing
