import ArtinConjecture.AllFields.GaloisPoints.Restriction
import ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.Gal.FlagPaths
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {A R : Type} [CommRing A] [CommRing R] {q t : A} {x y z : Mat n A} {sd : Bool}

def MatrixCongruent₃ (q : A) (x y : Mat n A) : Prop := ∀ i l, q ∣ x i l - y i l
theorem MatrixCongruent₃.map (h : MatrixCongruent₃ q x y) (f : A →+* R) : MatrixCongruent₃ (f q) (f.mapMatrix x) (f.mapMatrix y) := fun i l => by simpa using map_dvd f (h i l)
theorem MatrixCongruent₃.eq (h : MatrixCongruent₃ q x y) {f : A →+* R} (e : f q = 0) : x.map f = y.map f := Matrix.ext fun i l => by simpa [e, sub_eq_zero] using h.map f i l

theorem uni_o (b : Frame F) (v) : IsUni (!up v) ((b.o n A).k v) :=
  ⟨fun i l o => by
    have : i ≠ l ∧ ¬ Out (up v) i l := by revert o; cases up v <;> simp [Out] <;> omega
    simp [Frame.o, this], by simp [Frame.o]⟩
end ArtinAllFields.Gal.FlagPaths
