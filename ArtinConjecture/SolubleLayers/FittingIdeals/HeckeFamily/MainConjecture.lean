import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Hypotheses
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Polarisation
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.NoetherianDescent
import ArtinConjecture.SolubleLayers.FittingIdeals.Points
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors

noncomputable section

namespace ArtinSoluble.R.HeckeFamilyGluing

open IsLocalRing Iwasawa Polynomial TensorProduct

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Family D} {ρ : Det D.GK (ZMod p) Y.𝕋} {S T : Set (Place p)}

instance : PComplete p Y.𝕋W := .of_mem (maximalIdeal _) (by
  simpa only [map_natCast] using map_nonunit (algebraMap Y.𝕋 Y.𝕋W) _ (PComplete.mem_maximalIdeal p _))

end ArtinSoluble.R.HeckeFamilyGluing
