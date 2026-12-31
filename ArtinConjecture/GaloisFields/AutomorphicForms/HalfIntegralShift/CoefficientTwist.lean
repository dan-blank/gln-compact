import ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.HeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}
  (η : (FiniteAdeleRing (𝓞 L.K) L.K)ˣ →* ℂˣ)

def ed : FiniteAdelicGL₁₂ L →* ℂˣ := η.comp GeneralLinearGroup.det

variable (hη : ∀ u ∈ U, ed η u = 1)

end ArtinGaloisProofs.HalfIntegralShiftReduction
