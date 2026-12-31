import Functoriality.SmallRank.Statements.CuspForms.Statement
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedRankinSelbergLog
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

theorem sph_of_twAbs {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {z : ℂ} (h : ((π.twAbs z).loc v).Sph) : (π.loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds F n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds F n π v).2.2.2.2.1 z)
  let e' : (π.loc v).Y ≃ₗ[ℂ] ((π.twAbs z).loc v).Y := e
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨e'.symm y, fun w => y0 (e'.symm.injective (w.trans e'.symm.map_zero.symm)), fun k hk => e'.injective ?_⟩
  have h1 : e' (((‖k.val.det‖ : ℝ) : ℂ) ^ z • (π.loc v).π k (e'.symm y)) = ((π.twAbs z).loc v).π k (e' (e'.symm y)) :=
    he k _
  simpa [norm_det_integralGLSubgroup hk, hy k hk] using h1

end ArtinGaloisProofs.TwistedRankinSelbergLog
