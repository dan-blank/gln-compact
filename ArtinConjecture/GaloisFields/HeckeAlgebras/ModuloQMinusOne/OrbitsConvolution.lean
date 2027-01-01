import ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.MonomialMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.f44
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem isCompact_integralGL₅ : IsCompact (RamanujanSelberg.KO x.v n : Set (G x n)) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

variable {B : Type} [CommRing B]

end ArtinGaloisProofs.f44
