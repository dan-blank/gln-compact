import ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SmoothVectors
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St

namespace ArtinGaloisProofs.UnitaryDescentSetup

section pi
variable {k : Fld} [NumberField k]

theorem cuspidal_of_spherical (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) : ArtinGalois.Fam.IsAlmostSphericalCuspForm f.φ := ⟨f.cusp, hs⟩

theorem cuspidal_of_mem_span_of_ne_zero (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ :=
  fun ψ hψ h0 => (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k f.n f.φ f.pos (cuspidal_of_spherical f hs) ψ hψ h0).1

theorem pi_sat (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (P : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hL : RamanujanSelberg.Link f.φ P) (w : RamanujanSelberg.Pl k)
    (a : Multiset ℂ) (h : ArtinGalois.AutomorphyLiftingGlobalData.SatOf w f.φ a) : (P.loc w).Sph ∧ AutomorphicTensorProduct.sat (P.loc w) = a :=
  ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos (cuspidal_of_spherical f hs) (cuspidal_of_mem_span_of_ne_zero f hs) P hL w a h

end pi
end ArtinGaloisProofs.UnitaryDescentSetup
