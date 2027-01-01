import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.F8B_loc
open DworkFamily.St (Fld Qb Zb)

abbrev alg {K K' : Fld} (h : K ≤ K') : Algebra K K' := (IntermediateField.inclusion h).toRingHom.toAlgebra

section
variable {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K')

instance intZb : Algebra.IsIntegral (𝓞 K') Zb := by
  constructor
  intro x
  have hx : IsIntegral ℤ x := RingOfIntegers.isIntegral x
  exact IsIntegral.tower_top hx

end

end ArtinGaloisProofs.F8B_loc
