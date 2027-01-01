import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ} [Fact p.Prime]
structure New (K : LimitField p) (S : Set (Place p)) {ι : Type} (Q : ι → Marked p) : Prop where
  kind : ∀ i, Tame (Q i).w ∨ (Q i).w.IsDeep K
  tau : ∀ i, (Q i).w.IsTau K (Q i).τ
  frob : ∀ i, (Q i).w.IsFrob K (Q i).φ
  not_mem : ∀ i, (Q i).w ∉ S
  inj : ∀ i j, ∀ g ∈ K, g • (Q i).w = (Q j).w → i = j
end ArtinGalois.ReciprocityTheoremAssembly
