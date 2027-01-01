import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IntegralMatrices
import Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IntegralEigenvalues
import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.CongruenceSubgroupIndex
import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.SemilinearRank
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

theorem mem_integers_of_le₂ {p : ℕ} [Fact p.Prime] {E E' : Cf p} (h : E ≤ E') {x : Ql p} (hx : x ∈ OE E) : x ∈ OE E' :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h (LocalLiftingRing.mem_coefficientRing_iff.1 hx).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hx).2⟩

end ArtinGaloisProofs.UnitaryCountDimensionReduction
