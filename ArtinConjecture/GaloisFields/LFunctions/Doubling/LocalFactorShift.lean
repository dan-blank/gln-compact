import ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedZeta
import ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DualTwistLFactor
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

theorem iso_of_dual (L : LL) {σ τ τ' : Irr x n} (h : σ.IsDual τ) (h' : σ.IsDual τ') : τ.Iso τ' :=
  (L.h.2.2.inj x n τ τ').2 (ArtinGaloisProofs.LocalParameterResInd.dual_uniq (L.h.2.2.dual x n σ τ h) (L.h.2.2.dual x n σ τ' h'))

def Bar (σ : Irr x n) : Type := σ.V

instance (σ : Irr x n) : AddCommGroup (Bar σ) := σ.addCommGroup₂

instance (σ : Irr x n) : Module ℂ (Bar σ) := Module.compHom σ.V (starRingEnd ℂ)

end ArtinGaloisProofs.DualTwistLFactor
