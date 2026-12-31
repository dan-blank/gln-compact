import ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Basic
noncomputable section
namespace ArtinSoluble.L.Crys
open Lines Tate
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R ν σ ι : Type} [CommRing R] [Fintype ν] [DecidableEq ν]
  [Fintype ι] [DecidableEq ι]

def minors (Q : ι → Marked p) (ℓ : ι → ν → R) (h : ι → K.toSubgroup → ν → R) (J : Finset ι) : R :=
  (Matrix.of fun i j => sf K.toSubgroup Q ℓ (h j) (Charts.sel J i)).det

end ArtinSoluble.L.Crys
