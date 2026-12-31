import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.GroupRingTwist
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaHypotheses
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Nonvanishing
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.AnnihilatingRows
namespace ArtinSoluble.R.Divides
open Setting Iwasawa Charts
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] {S S' : Set (Place p)}
  [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {O O' : Type} [CommRing O] [CommRing O'] {L : D.Layer} {Q : Finset D.Probe}
  (t b : Bool) (U : OpenSubgroup (Cl D.K.toSubgroup S))

variable (O) in
noncomputable def eta : D.GK →* Level O U :=
  (Units.coeHom _).comp ((levelChar O U).comp (toCl _ S).toMonoidHom * D.branch _ b)

theorem eta_apply (g : D.GK) : eta O b U g = levelChar O U (toCl _ S g) * D.branch (Level O U) b g := rfl

theorem map_eta (f : O →+* O') (g : D.GK) : MonoidAlgebra.mapRingHom _ f (eta O b U g) = eta O' b U g := by
  rw [eta_apply, eta_apply, map_mul, map_branch, coe_levelChar, coe_levelChar]; simp

noncomputable def minor (Y : Matrix Q (L.Places Q ⊕ L.Places Q) O) (I : Finset Q) : Level O U :=
  complementaryMinor (rowBlock (algebraMap O _) (fun g => eta O b U (L.lift g)) Y) (sel I)

theorem map_minor (f : O →+* O') (Y : Matrix Q (L.Places Q ⊕ L.Places Q) O) (I : Finset Q) :
    MonoidAlgebra.mapRingHom _ f (minor b U Y I) = minor b U (Y.map f) I := by
  rw [minor, minor, map_complementaryMinor]
  congr 1
  funext i k
  simp only [rowBlock, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_eta]
  simp

variable {U} (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) (hL : L.Safe) (ha : L.Abelian) (hQ : L.Splits Q)
include hU hL ha hQ

end ArtinSoluble.R.Divides
