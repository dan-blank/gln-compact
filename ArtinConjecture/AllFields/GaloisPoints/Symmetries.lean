import ArtinConjecture.AllFields.GaloisPoints.FreePoints
import ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Scaling
import ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Conjugation
import ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Duality
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A R : Type} [CommRing A] [IsCNL A] [CommRing R] [Algebra A R] {P : GPt F n R}

def GPt.scale (P : GPt F n R) (u : Fin n → Rˣ) : GPt F n R :=
  let s (y : Mat n R) : Mat n R := .of fun i l => wt (fun j => (u j).1) l i * y i l
  ⟨fun j => (u j)⁻¹.1 * P.t j, fun g => ⟨s (P.x g).y, fun j => u j * (P.x g).e j⟩, fun v => s (P.k v), P.η⟩

theorem IsFlagged.scale (h : IsFlagged S A P) (u) :
    IsFlagged S A (P.scale u) ∧ (P.scale u).δ = P.δ ∧ ∀ g, ((P.scale u).mat g).charpoly = (P.mat g).charpoly :=
  ArtinAllFieldsProofs.YSymm.isFlagged_scale h u
theorem IsPt.scale (h : IsPt b S A P) (u) : IsPt b S A (P.scale u) :=
  ArtinAllFieldsProofs.YSymm.pt_scale h u

structure GPt.ConjBy (P P' : GPt F n R) (u : Mat n R) : Prop where
  t : P'.t = P.t
  x : ∀ g, groupLaw₂ P.t (P'.x g) ⟨u, 0⟩ = groupLaw₂ P.t ⟨u, 0⟩ (P.x g)
  k : ∀ v, Wild v → ∃ β ∈ tri n R (up v), triangularAlgebraMul P.t u (P.k v) = triangularAlgebraMul P.t (P'.k v) β
  η : P'.η = P.η
  δ : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, P'.δ v i g = P.δ v i g

theorem IsLocPt.exists_conj [IsCNL R] (h : IsLocPt b S P) {u : Mat n R} (hu : ∀ i l, (u - 1) i l ∈ maximalIdeal R) :
    ∃ P', P.ConjBy P' u ∧ IsLocPt b S P' :=
  let ⟨P', e₁, e₂, e₃, e₄, e₅, h'⟩ := ArtinAllFieldsProofs.YSymm.exists_loc_conj h hu; ⟨P', ⟨e₁, e₂, e₃, e₄, e₅⟩, h'⟩

variable (b S)
def GPt.flagVec (P : GPt F n R) (α : Root F n) : GPt F n R :=
  ⟨0, fun _ => ⟨0, 0⟩, Pi.single α.v (triangularAlgebraMul P.t (P.k α.v) (Matrix.single α.k α.i 1)), 0⟩

theorem exists_flagVec (α : Root F n) (f : Y n b S →+* R) (hf : (upt n b S).rootIdeal α ≤ RingHom.ker f) :
    let P := upt n b S
    ∃ d ∈ Der f ∅, P.map d = (P.map f).flagVec α ∧
      ∀ g ∈ Dec α.v, ∀ i, d (P.δ α.v i g) = rootVec α.i α.k i • f (P.t α.j * (P.loc α.v g).y α.i α.k) :=
  ArtinAllFieldsProofs.YSymm.exists_flagVec α f hf

end ArtinAllFields.Gal
