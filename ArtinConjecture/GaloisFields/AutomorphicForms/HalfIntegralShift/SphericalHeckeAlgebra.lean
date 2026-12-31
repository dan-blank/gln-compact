import ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.HeckeOperators
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.SphericalUniqueness
import ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.LeviDoubleCosets
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}
  {w : RamanujanSelberg.Pl L.K}

abbrev K₀ (L : NumberFieldOddRank) (w : RamanujanSelberg.Pl L.K) : Subgroup (GL' L w) := SymplecticTransfer.IntegralGLSubgroup w (Fin L.N)

variable (hL : Lev L U Uw S) (hw : Uw w = K₀ L w)

end ArtinGaloisProofs.HalfIntegralShiftReduction
