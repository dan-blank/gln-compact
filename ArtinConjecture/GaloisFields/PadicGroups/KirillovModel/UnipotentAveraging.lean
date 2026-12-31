import ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.AveragingOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology Filter
noncomputable section
namespace ArtinGaloisProofs.LocalAveragingAdjoint
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging

instance kProper (x : LocalCorrespondence.LF) : ProperSpace x.K := SymplecticTransfer.fvProper x.v
instance kBorel (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
instance kSC (x : LocalCorrespondence.LF) : SecondCountableTopology x.K := inferInstance
instance gBorel (x : LocalCorrespondence.LF) (n : ℕ) : BorelSpace (x.G n) := ⟨rfl⟩
instance gLC (x : LocalCorrespondence.LF) (n : ℕ) : LocallyCompactSpace (x.G n) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) x.K) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → x.K))
  infer_instance
instance gSC (x : LocalCorrespondence.LF) (n : ℕ) : SecondCountableTopology (x.G n) :=
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) x.K) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → x.K))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) x.K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

variable {x : LocalCorrespondence.LF}

end ArtinGaloisProofs.LocalAveragingAdjoint
