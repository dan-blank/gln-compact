import ArtinConjecture.AllFields.GaloisPoints.Restriction
import ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.Gal.FlagPaths
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {A R : Type} [CommRing A] [CommRing R] {q t : A} {x y z : Mat n A} {sd : Bool}

theorem uni_o (b : Frame F) (v) : IsUni (!up v) ((b.o n A).k v) :=
  ⟨fun i l o => by
    have : i ≠ l ∧ ¬ Out (up v) i l := by revert o; cases up v <;> simp [Out] <;> omega
    simp [Frame.o, this], by simp [Frame.o]⟩
end ArtinAllFields.Gal.FlagPaths
