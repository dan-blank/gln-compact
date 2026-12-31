import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ModularitySatoTateStatement
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
noncomputable section
namespace EllipticConductorLevel
open GT TotallyRealEllipticStatement

variable {F : Type} [Field F] [NumberField F]

section torsion
variable (E : WeierstrassCurve F) (L : Type) [Field L] [Algebra F L]

abbrev points : Type := (WeierstrassCurve.Affine.baseChange E L).Point

def torsion (l : ℕ) : Set (points E L) := {P | l • P = 0}

end torsion

end EllipticConductorLevel
