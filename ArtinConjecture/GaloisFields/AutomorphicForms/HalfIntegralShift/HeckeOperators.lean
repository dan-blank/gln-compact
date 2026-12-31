import ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
import Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank}

abbrev GL' (L : NumberFieldOddRank) (w : RamanujanSelberg.Pl L.K) : Type := GL (Fin L.N) (w.adicCompletion L.K)

variable {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}

end ArtinGaloisProofs.HalfIntegralShiftReduction
