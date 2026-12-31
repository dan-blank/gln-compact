import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.SiegelSets
import ArtinConjecture.GaloisFields.AutomorphicForms.SiegelEisenstein.DegeneratePrincipalSeries
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.AdelicFramePairing
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Module IsDedekindDomain
open ArtinGalois.UGrp CyclicBaseChange.E.TorusFrameConstruction
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)

namespace ArtinGaloisProofs.QuadraticAdeleIso
variable (F : Type) [Field F] [NumberField F]

def psi : AdeleRing (𝓞 F) F ≃+* AdeleRingProduct F :=
  RingEquiv.prodCongr (InfiniteAdeleRing.ringEquiv_mixedSpace F) (RingEquiv.refl (AutomorphicRepresentationsGL.FiniteAdeles₄ F))

theorem psi_symm_cont : Continuous (psi F).symm := by
  have h : ⇑(psi F).symm = ⇑(GT.San.Xi (K := F)).symm := funext fun y =>
    (psi F).symm_apply_eq.2 ((GT.San.Xi (K := F)).apply_symm_apply y).symm
  rw [h]
  exact (GT.San.Xi (K := F)).symm.continuous

theorem psi_alg (x : F) : psi F (algebraMap F (AdeleRing (𝓞 F) F) x) = φK F x := by
  refine Prod.ext ?_ rfl
  refine ((InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp F).symm).trans ?_
  rfl

end ArtinGaloisProofs.QuadraticAdeleIso
