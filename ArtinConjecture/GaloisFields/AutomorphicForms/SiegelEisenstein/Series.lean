import Mathlib
import ArtinConjecture.GaloisFields.AutomorphicForms.SiegelEisenstein.DegeneratePrincipalSeries
import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TEisG
open Matrix ArtinGalois.UnitaryWeilRepresentation ArtinGalois.TEis ArtinGalois.UGrp NumberField IsDedekindDomain
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp]

abbrev QuadraticExtensionField (d : Kp) : Type := Q Kp d

def cK (d : Kp) : QuadraticExtensionField d ≃+* QuadraticExtensionField d := starRingAut
def RationalSiegelParabolic₂ (d : Kp) (N : ℕ) : Subgroup (DoubledUnitaryGroup (cK d) N) :=
  Subgroup.closure {γ | InP (cK d) γ.1}

abbrev Cosets (d : Kp) (N : ℕ) : Type := Quotient (QuotientGroup.rightRel (RationalSiegelParabolic₂ d N))

end ArtinGalois.TEisG
