import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open ArtinSoluble.D Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Fields p} (Y : Fam D) {A : Type} [CommRing A] [Algebra Y.𝕋 A]

variable {Y}

theorem rev_map {n R R' : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing R'] (M : Matrix n n R) (g : R →+* R') :
    (M.map g).charpolyRev = M.charpolyRev.map g := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext : 1; simp

end ArtinSoluble.T.KatzSeriesTwists
