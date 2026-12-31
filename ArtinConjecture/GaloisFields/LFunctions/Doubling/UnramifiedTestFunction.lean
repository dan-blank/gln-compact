import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.LocalGodementJacquet
import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTwistZeta

open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

theorem norm_det_of_mem_maximalCompact₆ {k : x.G n} (hk : k ∈ RamanujanSelberg.KO x.v n) : ‖k.val.det‖ = 1 := by
  rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq] at hk
  exact SymplecticTransfer.norm_det_integralGLSubgroup hk

end ArtinGaloisProofs.UnramifiedTwistZeta
